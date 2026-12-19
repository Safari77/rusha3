#![cfg_attr(windows, feature(windows_by_handle))]

use std::{
    borrow::Cow,
    cell::Cell,
    collections::{HashMap, VecDeque, hash_map::Entry},
    error::Error,
    fs,
    io::{self, BufRead, IsTerminal, Read, Write},
    num::NonZeroUsize,
    path::Path,
    process::ExitCode,
    sync::{
        Arc, Condvar, Mutex, MutexGuard,
        atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering},
    },
    thread,
    time::{Duration, SystemTime},
};

use base32ct::{Base32Unpadded, Encoding};
use base64::prelude::*;
use clap::{ArgGroup, Parser, ValueEnum};
use cshake::{CShake128, CShake256, digest::CustomizedInit};
use indicatif::{ProgressBar, ProgressDrawTarget, ProgressStyle};
use k12::{CustomKt128, CustomKt256};
use rayon::prelude::*;
use sha3::{
    Digest, Sha3_256, Sha3_384, Sha3_512,
    digest::{ExtendableOutput, Update, XofReader},
};
use shake::{Shake128, Shake256};
#[cfg(not(target_os = "linux"))]
use sysinfo::System;

#[cfg(test)]
#[path = "tests.rs"]
mod tests;

macro_rules! safe_eprintln {
    ($($arg:tt)*) => {{
        let _ = writeln!(io::stderr(), $($arg)*);
    }};
}

// Define a thread-safe Error type for Rayon
type BoxResult<T> = Result<T, Box<dyn Error + Send + Sync>>;

/// Exit status: every input was processed without error.
const EXIT_OK: i32 = 0;
/// Exit status: at least one input could not be processed.
const EXIT_FAILED: i32 = 1;
/// Exit status: the same file (device + inode) was given more than once and its
/// size or modification time differed between visits, so the run is not
/// self-consistent. Takes precedence over EXIT_FAILED.
const EXIT_CHANGED: i32 = 2;

/// Digest length used by the XOFs when --size is not given.
const DEFAULT_XOF_SIZE: usize = 32;

/// Heap read buffer used by pump_reader for the non-mmap path.
const READ_BUFFER_SIZE: usize = 256 * 1024;

/// Slice size fed to the hasher at a time when progress reporting is enabled,
/// so a large memory mapped file advances the bar while it is hashed instead of
/// jumping from 0 to done in one step. Has no effect on the digest.
const PROGRESS_CHUNK: usize = 4 * 1024 * 1024;

/// Chunk size used when squeezing output bytes out of a XOF reader, so a very
/// large --size streams out instead of being built as one giant zeroed buffer.
/// Has no effect on the digest.
const SQUEEZE_CHUNK: usize = 64 * 1024;

/// How often the sizes of the still unfinished files are re-checked with stat().
const RESTAT_INTERVAL: Duration = Duration::from_secs(1);

/// Granularity of the monitor thread's sleep, so shutdown stays responsive.
const MONITOR_TICK: Duration = Duration::from_millis(100);

/// Whether this build can refuse to follow a symbolic link while opening a file.
/// Only Unix has O_NOFOLLOW; --ignore-symlinks is rejected everywhere else.
const SUPPORTS_NOFOLLOW: bool = cfg!(unix);

/// Whether this build supports O_DIRECT. macOS (Darwin) does not support O_DIRECT;
/// F_NOCACHE is not equivalent, so --directio is only supported on Linux/BSD targets.
const SUPPORTS_DIRECTIO: bool = cfg!(any(
    target_os = "linux",
    target_os = "android",
    target_os = "freebsd",
    target_os = "netbsd",
    target_os = "dragonfly"
));

/// Supported hash algorithms. Validated by clap at parse time, so the hashing
/// code never has to deal with an unknown name.
#[allow(non_camel_case_types)]
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Default, ValueEnum)]
enum Algorithm {
    #[default]
    #[value(name = "sha3-256")]
    Sha3_256,
    #[value(name = "sha3-384")]
    Sha3_384,
    #[value(name = "sha3-512")]
    Sha3_512,
    #[value(name = "shake128")]
    Shake128,
    #[value(name = "shake256")]
    Shake256,
    #[value(name = "cshake128")]
    CShake128,
    #[value(name = "cshake256")]
    CShake256,
    #[value(name = "kt128")]
    Kt128,
    #[value(name = "kt256")]
    Kt256,
}

impl Algorithm {
    /// True for the extendable output functions, whose digest length is chosen
    /// with --size.
    fn is_xof(self) -> bool {
        !matches!(self, Self::Sha3_256 | Self::Sha3_384 | Self::Sha3_512)
    }

    /// True for the cSHAKE variants, which take --seed* as the customization
    /// string S and --cshake-function as the function name N.
    fn is_cshake(self) -> bool {
        matches!(self, Self::CShake128 | Self::CShake256)
    }

    /// True for KangarooTwelve variants that accept --seed* as customization.
    fn is_k12(self) -> bool {
        matches!(self, Self::Kt128 | Self::Kt256)
    }

    /// Name as accepted on the command line, for error messages.
    fn name(self) -> &'static str {
        match self {
            Self::Sha3_256 => "sha3-256",
            Self::Sha3_384 => "sha3-384",
            Self::Sha3_512 => "sha3-512",
            Self::Shake128 => "shake128",
            Self::Shake256 => "shake256",
            Self::CShake128 => "cshake128",
            Self::CShake256 => "cshake256",
            Self::Kt128 => "kt128",
            Self::Kt256 => "kt256",
        }
    }

    /// Upper-case BSD-style algorithm name used by --tag. e.g. "SHA3-256",
    /// "SHAKE128", "CSHAKE256".
    fn tag_name(self) -> &'static str {
        match self {
            Self::Sha3_256 => "SHA3-256",
            Self::Sha3_384 => "SHA3-384",
            Self::Sha3_512 => "SHA3-512",
            Self::Shake128 => "SHAKE128",
            Self::Shake256 => "SHAKE256",
            Self::CShake128 => "CSHAKE128",
            Self::CShake256 => "CSHAKE256",
            Self::Kt128 => "KT128",
            Self::Kt256 => "KT256",
        }
    }
}

/// Parses an algorithm name as it might appear in a BSD-style checksum line or
/// in a re-check context. Accepts case-insensitively the names that are also
/// valid on the command line.
fn algo_from_name(name: &str) -> Option<Algorithm> {
    match name.to_ascii_lowercase().as_str() {
        "sha3-256" | "sha3_256" | "sha3256" => Some(Algorithm::Sha3_256),
        "sha3-384" | "sha3_384" | "sha3384" => Some(Algorithm::Sha3_384),
        "sha3-512" | "sha3_512" | "sha3512" => Some(Algorithm::Sha3_512),
        "shake128" | "shake-128" | "shake_128" => Some(Algorithm::Shake128),
        "shake256" | "shake-256" | "shake_256" => Some(Algorithm::Shake256),
        "cshake128" | "cshake-128" | "cshake_128" => Some(Algorithm::CShake128),
        "cshake256" | "cshake-256" | "cshake_256" => Some(Algorithm::CShake256),
        "kt128" | "kt-128" | "kt_128" => Some(Algorithm::Kt128),
        "kt256" | "kt-256" | "kt_256" => Some(Algorithm::Kt256),
        _ => None,
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Parser)]
#[command(author, version, about, long_about = None)]
#[command(group(
    ArgGroup::new("seeds")
        .required(false)
        .args(["seed", "seed_base64", "seed_base32", "seed_hex"])
))]
struct Args {
    /// The hash algorithm to use (case insensitive)
    #[arg(short = 'a', long, value_enum, ignore_case = true, default_value = "sha3-256")]
    algorithm: Algorithm,

    /// Output size in bytes for XOFs (SHAKE/cSHAKE/KT128/KT256) [default: 32].
    /// Rejected for the fixed size SHA3 variants.
    #[arg(long)]
    size: Option<usize>,

    /// Output the digest in base32 instead of hex
    #[arg(long)]
    base32: bool,

    /// Manually specify number of threads (0 or omitted defaults to logical core count)
    #[arg(short = 't', long)]
    threads: Option<usize>,

    /// Print results as soon as they are ready (unspecified order).
    /// If not set, results are printed in the same order as the input arguments,
    /// each one as soon as all of its predecessors are done.
    #[arg(long)]
    unordered: bool,

    /// Show a single-line aggregate progress indicator on stderr while hashing.
    /// File sizes are re-checked once a second, so files that grow while the run
    /// is in progress are reflected in the total.
    #[arg(long)]
    progress: bool,

    /// Show statistics after hashing (skipped, failed, hashed, and speed)
    #[arg(long)]
    stats: bool,

    /// Hash a file only once even if it is named several times on the command
    /// line. Identity is the device id + inode number (Windows: volume + file
    /// index) of the opened file, so hard links and different spellings of the
    /// same path are recognized. Each skipped duplicate is named on stderr,
    /// together with the path it was first hashed under. Without this flag
    /// every argument is hashed.
    #[arg(long)]
    avoid_duplicates: bool,

    /// Read files with ordinary read() calls instead of memory mapping them
    #[arg(long)]
    no_mmap: bool,

    /// Bypass the kernel page cache using O_DIRECT and aligned I/O.
    /// Prevents large sequential reads from evicting cached data,
    /// falls back to normal I/O if unavailable.
    /// Unsupported on macOS and non-Unix platforms, and incompatible with mmap.
    #[arg(long)]
    directio: bool,

    /// Open files with O_NOFOLLOW and skip the ones that turn out to be
    /// symbolic links, naming each on stderr. Skipped links are not errors.
    /// Only the last path component is protected: a symlinked parent directory
    /// is still traversed. Exits with status 1 on systems without O_NOFOLLOW.
    #[arg(long)]
    ignore_symlinks: bool,

    /// Print only the digests, without the file names after them
    #[arg(long)]
    no_names: bool,

    /// Personalization seed (UTF-8 string). Supports 'file:' (first line of the
    /// file) and 'binaryfile:' (whole file, verbatim) prefixes.
    /// Customization string S for cSHAKE128, cSHAKE256, KT128, and KT256.
    #[arg(long)]
    seed: Option<String>,

    /// Personalization seed (Base64 encoded). Supports 'file:' and 'binaryfile:' prefixes.
    #[arg(long)]
    seed_base64: Option<String>,

    /// Personalization seed (Base32 encoded). Supports 'file:' and 'binaryfile:' prefixes.
    #[arg(long)]
    seed_base32: Option<String>,

    /// Personalization seed (Hex encoded). Supports optional '0x' prefix and
    /// 'file:' and 'binaryfile:' prefixes.
    #[arg(long)]
    seed_hex: Option<String>,

    /// cSHAKE function-name bit string N (SP 800-185). Reserved for functions
    /// defined by NIST, leave empty unless you know you need it.
    /// cSHAKE(X, L, "", "") is identical to SHAKE(X, L).
    #[arg(long, default_value = "")]
    cshake_function: String,

    /// Read checksums from FILE (or stdin if "-" or no file is given) and
    /// verify them. Each line of the file is either the BSD form
    /// `ALGO (PATH) = HEXHASH` or the GNU form `HEXHASH  PATH`; --tag output
    /// uses the former. Files are hashed in parallel. --threads, --progress
    /// and --stats apply. --algorithm and --size are ignored when an algorithm
    /// is encoded in the line itself: for the GNU form the algorithm is taken
    /// from `--algorithm`, for the BSD form it is taken from the line.
    /// For SHAKE128/256, CSHAKE128/256, and KT128/256 the digest length is
    /// inferred from the recorded hash, allowing a full-length check.
    #[arg(short = 'c', long)]
    check: bool,

    /// Valid only with --check: do not fail or report status for files that
    /// do not exist (`NotFound`). Other open errors still fail.
    #[arg(long)]
    ignore_missing: bool,

    /// Emit a BSD-style checksum line: `ALGO (PATH) = HEXHASH`. Incompatible
    /// with --check, --no-names and --base32.
    #[arg(long)]
    tag: bool,

    /// Files to process (reads from stdin if no files given, or if '-' is specified).
    /// With --check, each argument is a checksum file (or '-' for stdin).
    files: Vec<String>,
}

/// Everything that determines the digest of a given input.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct HashSpec<'a> {
    algorithm: Algorithm,
    /// Output length in bytes, used by the XOFs only.
    size: usize,
    /// cSHAKE customization string S.
    seed: Option<&'a [u8]>,
    /// cSHAKE function-name string N.
    function_name: &'a [u8],
}

/// Rejects combinations of options that cannot be honoured, before any file is
/// touched. Kept separate from `Args` so it can be unit tested.
fn validate_options(
    algorithm: Algorithm,
    size: Option<usize>,
    has_seed: bool,
    function_name: &str,
    ignore_symlinks: bool,
) -> Result<(), String> {
    if ignore_symlinks && !SUPPORTS_NOFOLLOW {
        return Err(
            "--ignore-symlinks needs O_NOFOLLOW, which this platform does not provide".to_string()
        );
    }

    if !algorithm.is_xof() {
        if size.is_some() {
            return Err(format!(
                "--size is only valid for the extendable output functions, not for {}",
                algorithm.name()
            ));
        }
    } else if size.is_some_and(|s| NonZeroUsize::new(s).is_none()) {
        return Err("--size must be at least 1 byte".to_string());
    }

    if has_seed && !algorithm.is_cshake() && !algorithm.is_k12() {
        return Err(format!(
            "--seed/--seed-base64/--seed-base32/--seed-hex are not supported for {}; \
             use cshake128, cshake256, kt128, or kt256 for a keyed/customized digest",
            algorithm.name()
        ));
    }

    if !algorithm.is_cshake() && !function_name.is_empty() {
        return Err(format!(
            "--cshake-function requires cshake128 or cshake256, not {}",
            algorithm.name()
        ));
    }

    Ok(())
}

/// Validates the new --check / --ignore-missing / --tag flags against each
/// other and against arguments that don't combine with them.
fn validate_check_options(
    check: bool,
    ignore_missing: bool,
    has_seed: bool,
    function_name: &str,
) -> Result<(), String> {
    if ignore_missing && !check {
        return Err("--ignore-missing can only be used with --check".into());
    }
    if check {
        if has_seed {
            return Err(
                "--seed/--seed-base64/--seed-base32/--seed-hex cannot be used with --check".into(),
            );
        }
        if !function_name.is_empty() {
            return Err("--cshake-function cannot be used with --check".into());
        }
    }
    Ok(())
}

fn validate_tag_options(
    tag: bool,
    check: bool,
    no_names: bool,
    base32: bool,
) -> Result<(), String> {
    if tag {
        if check {
            return Err("--tag cannot be used with --check".into());
        }
        if no_names {
            return Err("--tag cannot be used with --no-names".into());
        }
        if base32 {
            return Err("--tag cannot be used with --base32".into());
        }
    }
    Ok(())
}

/// Strips ASCII whitespace from `raw`
fn strip_ascii_whitespace(raw: &[u8]) -> Vec<u8> {
    let mut cleaned = vec![0u8; raw.len()];
    let mut write_idx = 0usize;
    let slice = cleaned.as_mut_slice();
    for &b in raw {
        let keep = usize::from(!b.is_ascii_whitespace());
        if let Some(dst) = slice.get_mut(write_idx) {
            *dst = b;
        }
        write_idx += keep;
    }
    cleaned.truncate(write_idx);
    cleaned
}

/// Resolves a seed argument to raw bytes.
///
/// * `binaryfile:PATH` reads the whole file verbatim: no UTF-8 check, no trimming.
/// * `file:PATH` reads the first line and strips the line terminator (kept for
///   backwards compatibility, so the seed cannot contain a newline).
/// * anything else is used literally.
fn resolve_seed_arg(arg: &str) -> BoxResult<Vec<u8>> {
    if let Some(path) = arg.strip_prefix("binaryfile:") {
        let data = fs::read(path).map_err(|e| format!("seed file '{}': {}", path, e))?;
        if data.is_empty() {
            return Err(format!("Seed file '{}' is empty", path).into());
        }
        Ok(data)
    } else if let Some(path) = arg.strip_prefix("file:") {
        let file = fs::File::open(path).map_err(|e| format!("seed file '{}': {}", path, e))?;
        let mut reader = io::BufReader::new(file);
        let mut line = String::new();

        // Read up to the first line feed
        let bytes_read =
            reader.read_line(&mut line).map_err(|e| format!("seed file '{}': {}", path, e))?;

        if bytes_read == 0 {
            return Err(format!("Seed file '{}' is empty", path).into());
        }

        // Strip a single LF or CRLF line terminator without clobbering a bare '\r'
        let trimmed =
            line.strip_suffix("\r\n").or_else(|| line.strip_suffix('\n')).unwrap_or(&line);
        if trimmed.is_empty() {
            return Err(format!("Seed file '{}' contains no seed data", path).into());
        }

        Ok(trimmed.as_bytes().to_vec())
    } else {
        Ok(arg.as_bytes().to_vec())
    }
}

/// Turns the four mutually exclusive --seed* options into raw seed bytes.
fn seed_bytes(args: &Args) -> BoxResult<Option<Vec<u8>>> {
    let raw = if let Some(s) = &args.seed {
        resolve_seed_arg(s)?
    } else if let Some(s) = &args.seed_base64 {
        let raw = resolve_seed_arg(s)?;
        let cleaned = strip_ascii_whitespace(&raw);
        BASE64_STANDARD.decode(cleaned).map_err(|e| format!("--seed-base64: {}", e))?
    } else if let Some(s) = &args.seed_base32 {
        let raw = resolve_seed_arg(s)?;
        let cleaned = strip_ascii_whitespace(&raw);
        let unpadded = cleaned.as_slice();
        let mut text = unpadded;
        while let Some(stripped) = text.strip_suffix(b"=") {
            text = stripped;
        }
        let pad_len = unpadded.len().saturating_sub(text.len());
        if pad_len > 0
            && (text.is_empty()
                || !unpadded.len().is_multiple_of(8)
                || !matches!(pad_len, 1 | 3 | 4 | 6))
        {
            return Err("--seed-base32: invalid padding".into());
        }
        let text_str = std::str::from_utf8(text)
            .map_err(|e| format!("--seed-base32: invalid UTF-8: {}", e))?;
        Base32Unpadded::decode_vec(text_str)
            .or_else(|_| Base32Unpadded::decode_vec(&text_str.to_ascii_lowercase()))
            .map_err(|e| format!("--seed-base32: {}", e))?
    } else if let Some(s) = &args.seed_hex {
        let raw = resolve_seed_arg(s)?;
        let cleaned = strip_ascii_whitespace(&raw);
        let (text, had_prefix) =
            match cleaned.strip_prefix(b"0x").or_else(|| cleaned.strip_prefix(b"0X")) {
                Some(rest) => (rest, true),
                None => (cleaned.as_slice(), false),
            };
        if had_prefix && text.is_empty() {
            return Err("--seed-hex: missing hex digits after 0x prefix".into());
        }
        base16ct::lower::decode_vec(text.to_ascii_lowercase())
            .map_err(|e| format!("--seed-hex: {}", e))?
    } else {
        return Ok(None);
    };
    // An explicitly empty customization is the same as none at all; cSHAKE
    // maps S = "" to plain SHAKE by design, so SHAKE must agree.
    Ok(if raw.is_empty() { None } else { Some(raw) })
}

/// Opens an input file, optionally refusing to follow a symbolic link in the
/// final path component, and optionally opening with O_DIRECT on Unix.
/// Returns a tuple of the file handle and whether direct I/O was successfully enabled.
#[cfg(any(
    target_os = "linux",
    target_os = "android",
    target_os = "freebsd",
    target_os = "netbsd",
    target_os = "dragonfly"
))]
fn open_input<P: AsRef<Path>>(
    path: P,
    ignore_symlinks: bool,
    directio: bool,
) -> io::Result<(fs::File, bool)> {
    use std::os::unix::fs::OpenOptionsExt;

    let path = path.as_ref();
    let mut flags = 0;
    if ignore_symlinks {
        flags |= libc::O_NOFOLLOW;
    }
    if directio {
        let mut direct_options = fs::OpenOptions::new();
        direct_options.read(true);
        direct_options.custom_flags(flags | libc::O_DIRECT);
        match direct_options.open(path) {
            Ok(f) => return Ok((f, true)),
            Err(e)
                if matches!(
                    e.raw_os_error(),
                    Some(libc::EINVAL | libc::EOPNOTSUPP | libc::ENOSYS | libc::EISDIR)
                ) =>
            {
                // Fallback to normal I/O if O_DIRECT is unsupported by the filesystem
            }
            Err(e) => return Err(e),
        }
    }
    let mut options = fs::OpenOptions::new();
    options.read(true);
    if flags != 0 {
        options.custom_flags(flags);
    }
    options.open(path).map(|f| (f, false))
}

/// Opens an input file on Unix platforms without O_DIRECT support (e.g. macOS).
#[cfg(all(
    unix,
    not(any(
        target_os = "linux",
        target_os = "android",
        target_os = "freebsd",
        target_os = "netbsd",
        target_os = "dragonfly"
    ))
))]
fn open_input<P: AsRef<Path>>(
    path: P,
    ignore_symlinks: bool,
    _directio: bool,
) -> io::Result<(fs::File, bool)> {
    use std::os::unix::fs::OpenOptionsExt;
    let mut options = fs::OpenOptions::new();
    options.read(true);
    if ignore_symlinks {
        options.custom_flags(libc::O_NOFOLLOW);
    }
    options.open(path.as_ref()).map(|f| (f, false))
}

/// Opens an input file on non-Unix platforms. `--ignore-symlinks` is rejected
/// during argument validation on platforms without O_NOFOLLOW.
#[cfg(not(unix))]
fn open_input<P: AsRef<Path>>(
    path: P,
    _ignore_symlinks: bool,
    _directio: bool,
) -> io::Result<(fs::File, bool)> {
    fs::File::open(path.as_ref()).map(|f| (f, false))
}

/// True if `path` itself is a symbolic link, whatever it points at.
fn is_symlink<P: AsRef<Path>>(path: P) -> bool {
    fs::symlink_metadata(path).is_ok_and(|meta| meta.is_symlink())
}

/// Queries the size of a path, respecting --ignore-symlinks by using symlink_metadata
/// so that symlinks do not inflate progress calculations.
fn get_path_size(path: &str, ignore_symlinks: bool) -> u64 {
    if path == "-" {
        return 0;
    }
    let meta = if ignore_symlinks { fs::symlink_metadata(path) } else { fs::metadata(path) };
    meta.map(|m| if m.is_file() { m.len() } else { 0 }).unwrap_or(0)
}

/// Writes one output line in the default (GNU two-space) format, or the
/// BSD-style tag format if `tag` is requested.
fn write_formatted_line(
    mut writer: impl Write,
    digest: &str,
    path: &str,
    show_names: bool,
    tag: Option<&str>,
) -> io::Result<()> {
    if !show_names {
        return writeln!(writer, "{}", digest);
    }
    let (escaped_any, escaped) = escape_path(path);
    let prefix = if escaped_any { "\\" } else { "" };
    if let Some(algo_tag) = tag {
        // NB: a path containing ") = " is inherently ambiguous in BSD form;
        // coreutils has the same limitation.
        writeln!(writer, "{}{} ({}) = {}", prefix, algo_tag, escaped, digest)
    } else {
        writeln!(writer, "{}{}  {}", prefix, digest, escaped)
    }
}

/// Builds one output line in the default (GNU two-space) format, or the
/// BSD-style tag format if `tag` is requested.
#[cfg(test)]
fn format_line(digest: &str, path: &str, show_names: bool, tag: Option<&str>) -> String {
    let mut out = Vec::new();
    let _ = write_formatted_line(&mut out, digest, path, show_names, tag);
    if out.last() == Some(&b'\n') {
        out.pop();
    }
    String::from_utf8(out).unwrap_or_default()
}

/// Encodes a byte slice into either lowercase hex or lowercase base32 using
/// fallible allocation so very large XOF outputs fail cleanly instead of aborting.
fn encode_digest(digest: &[u8], use_base32: bool) -> io::Result<String> {
    let enc_len = if use_base32 {
        Base32Unpadded::encoded_len(digest)
    } else {
        digest.len().checked_mul(2).ok_or_else(|| {
            io::Error::new(io::ErrorKind::OutOfMemory, "encoded digest length overflows usize")
        })?
    };

    let mut buf = Vec::new();
    buf.try_reserve_exact(enc_len).map_err(|e| io::Error::new(io::ErrorKind::OutOfMemory, e))?;
    buf.resize(enc_len, 0);

    let encoded_len = if use_base32 {
        // base32ct's unpadded alphabet is already lowercase RFC 4648
        Base32Unpadded::encode(digest, &mut buf).map_err(|e| io::Error::other(e.to_string()))?.len()
    } else {
        base16ct::lower::encode(digest, &mut buf)
            .map_err(|e| io::Error::other(e.to_string()))?
            .len()
    };
    buf.truncate(encoded_len);
    String::from_utf8(buf).map_err(|e| io::Error::other(e.to_string()))
}

thread_local! {
    static READ_BUFFER: std::cell::RefCell<Vec<u8>> = std::cell::RefCell::new(vec![0u8; READ_BUFFER_SIZE]);
}

/// Reads from `reader` into a heap buffer of READ_BUFFER_SIZE bytes and updates
/// `hasher`, reporting consumed byte counts to `report` when progress is on.
fn pump_reader(
    mut reader: impl Read,
    hasher: &mut impl Update,
    report: Option<&dyn Fn(u64)>,
) -> io::Result<()> {
    READ_BUFFER.with(|buf| {
        let mut buf = buf.borrow_mut();
        loop {
            match reader.read(&mut buf) {
                Ok(0) => break,
                Ok(count) => {
                    if let Some(slice) = buf.get(..count) {
                        hasher.update(slice);
                    }
                    if let Some(report) = report {
                        report(count as u64);
                    }
                }
                Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                Err(e) => return Err(e),
            }
        }
        Ok(())
    })
}

enum DataSource<'a> {
    Slice(&'a [u8]),
    Reader(&'a mut dyn Read),
    #[cfg(any(
        target_os = "linux",
        target_os = "android",
        target_os = "freebsd",
        target_os = "netbsd",
        target_os = "dragonfly"
    ))]
    DirectIo(&'a mut DirectIoReader),
}

/// Feeds a data source into `hasher`, reporting progress as it goes.
fn feed(
    source: DataSource<'_>,
    hasher: &mut impl Update,
    report: Option<&dyn Fn(u64)>,
) -> io::Result<()> {
    match source {
        DataSource::Slice(slice) => {
            if slice.is_empty() {
                // Signal completion even for 0-byte files so the progress bar
                // advances and the file is not invisible to monitoring.
                if let Some(report) = report {
                    report(0);
                }
                return Ok(());
            }

            match report {
                // Walk the mapping in chunks so the bar moves during a big file
                Some(report) => {
                    for chunk in slice.chunks(PROGRESS_CHUNK) {
                        hasher.update(chunk);
                        report(chunk.len() as u64);
                    }
                }
                None => hasher.update(slice),
            }
            Ok(())
        }
        DataSource::Reader(reader) => pump_reader(reader, hasher, report),
        #[cfg(any(
            target_os = "linux",
            target_os = "android",
            target_os = "freebsd",
            target_os = "netbsd",
            target_os = "dragonfly"
        ))]
        DataSource::DirectIo(reader) => reader.pump(hasher, report),
    }
}

/// Absorbs `source` into an extendable output hasher and squeezes `size` bytes.
/// Shared by SHAKE and cSHAKE, which differ only in how the hasher is built.
fn xof_digest<H: ExtendableOutput>(
    mut hasher: H,
    source: DataSource<'_>,
    size: usize,
    report: Option<&dyn Fn(u64)>,
) -> io::Result<Vec<u8>> {
    feed(source, &mut hasher, report)?;

    // Reserve up front, but with try_reserve: a giant --size must fail with a
    // normal "cannot process" error instead of aborting the whole run
    let mut buf = Vec::new();
    buf.try_reserve(size).map_err(|e| io::Error::new(io::ErrorKind::OutOfMemory, e))?;

    // Squeeze through the XofReader in chunks so the output streams into the
    // buffer instead of being requested in a single enormous call
    let mut chunk = [0u8; SQUEEZE_CHUNK];
    let mut reader = hasher.finalize_xof();
    let mut left = size;
    while left > 0 {
        let n = left.min(SQUEEZE_CHUNK);
        if let Some(slice) = chunk.get_mut(..n) {
            reader.read(slice);
            buf.extend_from_slice(slice);
        }
        left -= n;
    }
    Ok(buf)
}

/// Hashes an input source using the selected algorithm.
fn hash_input(
    source: DataSource<'_>,
    spec: &HashSpec<'_>,
    report: Option<&dyn Fn(u64)>,
) -> io::Result<Vec<u8>> {
    macro_rules! process_fixed {
        ($hasher_type:ty) => {{
            let mut hasher = <$hasher_type>::new();
            feed(source, &mut hasher, report)?;
            Ok(hasher.finalize().to_vec())
        }};
    }

    macro_rules! process_shake {
        ($hasher_type:ty) => {{
            let hasher = <$hasher_type>::default();
            xof_digest(hasher, source, spec.size, report)
        }};
    }

    macro_rules! process_cshake {
        ($hasher_type:ty) => {{
            // N and S both empty makes cSHAKE identical to SHAKE, by design
            let hasher = <$hasher_type>::new_with_function_name(
                spec.function_name,
                spec.seed.unwrap_or(&[]),
            );
            xof_digest(hasher, source, spec.size, report)
        }};
    }

    macro_rules! process_k12 {
        ($hasher_type:ty) => {{
            // Use CustomKt (owned) so the hasher is Send-safe for Rayon.
            // When no seed is provided, pass an empty slice (K12 with empty
            // customization is the standard K12).
            let hasher = <$hasher_type>::new_customized(spec.seed.unwrap_or(&[]));
            xof_digest(hasher, source, spec.size, report)
        }};
    }

    match spec.algorithm {
        Algorithm::Sha3_256 => process_fixed!(Sha3_256),
        Algorithm::Sha3_384 => process_fixed!(Sha3_384),
        Algorithm::Sha3_512 => process_fixed!(Sha3_512),
        Algorithm::Shake128 => process_shake!(Shake128),
        Algorithm::Shake256 => process_shake!(Shake256),
        Algorithm::CShake128 => process_cshake!(CShake128),
        Algorithm::CShake256 => process_cshake!(CShake256),
        Algorithm::Kt128 => process_k12!(CustomKt128),
        Algorithm::Kt256 => process_k12!(CustomKt256),
    }
}

fn clamp_u64(v: u128) -> u64 {
    u64::try_from(v).unwrap_or(u64::MAX)
}

/// Active entry in Progress tracking expected file size and bytes read so far.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct ActiveFile {
    path: Arc<str>,
    stat_size: u128,
    read_bytes: u128,
    /// Position in `ProgressState::restat_ids`, or `None` for unsized stdin ("-").
    restat_pos: Option<usize>,
}

impl ActiveFile {
    fn contribution(&self) -> u128 {
        self.stat_size.max(self.read_bytes)
    }
}

/// Guarded mutable state for `Progress`, maintaining exact `u128` running totals
/// and an O(1) sparse set for round-robin re-statting.
struct ProgressState {
    /// Inputs not finished yet - whether started or not - indexed directly by
    /// argument position. `None` once settled by `finish_file`.
    slots: Vec<Option<ActiveFile>>,
    /// Compact list of active non-stdin indices for O(1) swap-remove and
    /// O(MAX_RESTATS_PER_TICK) round-robin re-stat.
    restat_ids: Vec<usize>,
    /// Cursor for round-robin re-stat inside `restat_ids`.
    restat_cursor: usize,
    /// Exact running sum of `contribution()` across all active slots.
    pending: u128,
    /// Bytes belonging to inputs whose size is final: files already hashed,
    /// plus whatever has been read from stdin (and other unsized sources) so far.
    settled: u128,
    /// Total bytes advanced on the bar so far, clamped to `u64::MAX` at the UI.
    position: u128,
    /// Last length sent to `ProgressBar`, avoiding redundant `set_length` calls.
    last_bar_len: u64,
    /// Inputs still outstanding, only used for the trailing message.
    remaining: usize,
}

impl ProgressState {
    fn total(&self) -> u128 {
        self.settled.saturating_add(self.pending)
    }

    fn detach_restat(&mut self, pos: usize) {
        if pos >= self.restat_ids.len() {
            return;
        }
        self.restat_ids.swap_remove(pos);
        if let Some(&moved_idx) = self.restat_ids.get(pos)
            && let Some(Some(moved_file)) = self.slots.get_mut(moved_idx)
        {
            moved_file.restat_pos = Some(pos);
        }
    }
}

/// Shared state behind --progress.
///
/// Only one aggregate line is drawn for the whole run, because files are hashed
/// on several threads at once and per-file bars would fight over the terminal.
///
/// The total is not fixed: a background monitor re-stats unfinished files
/// once a second, so appending to a file while the run is in progress keeps the
/// denominator honest.
struct Progress {
    bar: ProgressBar,
    state: Mutex<ProgressState>,
    /// Whether symlinks should be ignored during stat.
    ignore_symlinks: bool,
}

impl Progress {
    const MAX_RESTATS_PER_TICK: usize = 128;

    /// Stats named files up front to get the initial total. Paths that
    /// cannot be stat()ed, stdin (which has no size) and non-regular files
    /// (FIFOs, devices, whose stat() size is not a readable byte count)
    /// contribute nothing.
    ///
    /// Every input is inserted into `slots`, including the ones not started
    /// yet, so the total covers the whole run from the start.
    fn new<S: AsRef<str>>(files: &[S], ignore_symlinks: bool) -> Self {
        let mut slots = Vec::with_capacity(files.len());
        let mut restat_ids = Vec::with_capacity(files.len());
        let mut pending: u128 = 0;

        for (index, path) in files.iter().enumerate() {
            let path_str = path.as_ref();
            let size = u128::from(get_path_size(path_str, ignore_symlinks));
            let restat_pos = if path_str == "-" {
                None
            } else {
                let pos = restat_ids.len();
                restat_ids.push(index);
                Some(pos)
            };
            slots.push(Some(ActiveFile {
                path: Arc::from(path_str),
                stat_size: size,
                read_bytes: 0,
                restat_pos,
            }));
            pending = pending.saturating_add(size);
        }

        let initial_len = clamp_u64(pending);
        let bar = ProgressBar::new(initial_len);
        if !io::stderr().is_terminal() {
            // Never scribble escape sequences into a redirected stderr
            bar.set_draw_target(ProgressDrawTarget::hidden());
        }
        let style = ProgressStyle::default_spinner()
            .template(
                "{spinner:.green} {percent:>3}% {bytes}/{total_bytes} [{bytes_per_sec}] {elapsed_precise} {msg}",
            )
            .unwrap_or_else(|_| ProgressStyle::default_spinner());
        bar.set_style(style);
        bar.set_message(format!("{} left", files.len()));
        bar.enable_steady_tick(MONITOR_TICK);

        Progress {
            bar,
            state: Mutex::new(ProgressState {
                slots,
                restat_ids,
                restat_cursor: 0,
                pending,
                settled: 0,
                position: 0,
                last_bar_len: initial_len,
                remaining: files.len(),
            }),
            ignore_symlinks,
        }
    }

    /// A panicking worker must not take the progress display down with it.
    fn lock_state(&self) -> MutexGuard<'_, ProgressState> {
        self.state.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// Pushes the clamped total to the progress bar only when it changed.
    /// Must be called while holding `state` so bar length updates remain serialized.
    fn sync_total(&self, state: &mut ProgressState) {
        let clamped = clamp_u64(state.total());
        if clamped != state.last_bar_len {
            state.last_bar_len = clamped;
            self.bar.set_length(clamped);
        }
    }

    /// Records `bytes` more bytes fed to a hasher.
    ///
    /// `size_unknown` is set for stdin and other unsized sources (FIFOs,
    /// sockets, devices): their length cannot be stat()ed, so the total is
    /// grown alongside the position to keep the percentage meaningful.
    fn advance(&self, index: usize, bytes: u64, size_unknown: bool) {
        let delta = u128::from(bytes);
        let bar_delta = {
            let mut state = self.lock_state();
            if size_unknown {
                state.settled = state.settled.saturating_add(delta);
                self.sync_total(&mut state);
            } else if let Some(Some(file)) = state.slots.get_mut(index) {
                let old = file.contribution();
                file.read_bytes = file.read_bytes.saturating_add(delta);
                // Avoid stale stat diverging >100% if file grows during hashing
                if file.read_bytes > file.stat_size {
                    file.stat_size = file.read_bytes;
                }
                let new = file.contribution();
                if new != old {
                    state.pending = state.pending.saturating_sub(old).saturating_add(new);
                    self.sync_total(&mut state);
                }
            }

            let prev_pos = clamp_u64(state.position);
            state.position = state.position.saturating_add(delta);
            clamp_u64(state.position).saturating_sub(prev_pos)
        };

        if bar_delta > 0 {
            self.bar.inc(bar_delta);
        }
    }

    /// Registers the size a started file is expected to contribute; 0 for
    /// inputs whose readable length stat() cannot tell.
    fn start_file(&self, index: usize, path: &str, size: u64) {
        let mut state = self.lock_state();
        let new_stat = u128::from(size);

        if index >= state.slots.len() {
            state.slots.resize_with(index + 1, || None);
        }

        let existing = state.slots.get_mut(index).and_then(Option::as_mut).is_some();
        if existing {
            let mut detach_pos = None;
            let mut attach_restat = false;
            let mut delta_pair = None;

            if let Some(Some(file)) = state.slots.get_mut(index) {
                let old = file.contribution();
                if file.path.as_ref() != path {
                    file.path = Arc::from(path);
                    if path == "-" {
                        detach_pos = file.restat_pos.take();
                    } else if file.restat_pos.is_none() {
                        attach_restat = true;
                    }
                }
                file.stat_size = new_stat.max(file.read_bytes);
                let new = file.contribution();
                if new != old {
                    delta_pair = Some((old, new));
                }
            }

            if let Some(pos) = detach_pos {
                state.detach_restat(pos);
            } else if attach_restat {
                let pos = state.restat_ids.len();
                state.restat_ids.push(index);
                if let Some(Some(file)) = state.slots.get_mut(index) {
                    file.restat_pos = Some(pos);
                }
            }

            if let Some((old, new)) = delta_pair {
                state.pending = state.pending.saturating_sub(old).saturating_add(new);
                self.sync_total(&mut state);
            }
        } else {
            let restat_pos = if path == "-" {
                None
            } else {
                let pos = state.restat_ids.len();
                state.restat_ids.push(index);
                Some(pos)
            };
            if let Some(slot) = state.slots.get_mut(index) {
                *slot = Some(ActiveFile {
                    path: Arc::from(path),
                    stat_size: new_stat,
                    read_bytes: 0,
                    restat_pos,
                });
            }
            state.pending = state.pending.saturating_add(new_stat);
            self.sync_total(&mut state);
        }
    }

    /// Marks one input as done. `hashed` is how many bytes were really read,
    /// which is what this input finally contributes to the total.
    ///
    /// Idempotent per index: the normal path and the panic-catching fallback
    /// may both call it for the same input, and only the first call counts.
    fn finish_file(&self, index: usize, hashed: u64) {
        let mut state = self.lock_state();
        let removed = match state.slots.get_mut(index).and_then(Option::take) {
            Some(f) => f,
            None => return, // Already settled
        };
        if let Some(pos) = removed.restat_pos {
            state.detach_restat(pos);
        }

        let old = removed.contribution();
        state.pending = state.pending.saturating_sub(old);
        // Use the actual hashed bytes, or if 0 (e.g. worker panic or failed),
        // settle whatever read_bytes were already reported to the bar so
        // bar position and total never diverge.
        let bytes_to_settle = if hashed > 0 { u128::from(hashed) } else { removed.read_bytes };
        state.settled = state.settled.saturating_add(bytes_to_settle);
        self.sync_total(&mut state);

        state.remaining = state.remaining.saturating_sub(1);
        self.bar.set_message(format!("{} left", state.remaining));
    }

    /// Re-stats unfinished files, picking up growth (or truncation).
    /// Performs metadata queries outside the mutex and caps the batch size.
    fn restat(&self) {
        let batch: Vec<(usize, Arc<str>)> = {
            let mut state = self.lock_state();
            let len = state.restat_ids.len();
            if len == 0 {
                return;
            }
            let count = len.min(Self::MAX_RESTATS_PER_TICK);
            let start = state.restat_cursor % len;
            let mut entries = Vec::with_capacity(count);
            for offset in 0..count {
                if let Some(&idx) = state.restat_ids.get((start + offset) % len)
                    && let Some(Some(file)) = state.slots.get(idx)
                {
                    entries.push((idx, Arc::clone(&file.path)));
                }
            }
            state.restat_cursor = start.saturating_add(count) % len;
            entries
        };

        let mut new_sizes = Vec::with_capacity(batch.len());
        for (index, path) in batch {
            let size = get_path_size(&path, self.ignore_symlinks);
            new_sizes.push((index, size));
        }

        let mut state = self.lock_state();
        let mut changed = false;
        for (index, size) in new_sizes {
            if let Some(Some(file)) = state.slots.get_mut(index) {
                let old = file.contribution();
                file.stat_size = u128::from(size).max(file.read_bytes);
                let new = file.contribution();
                if new != old {
                    state.pending = state.pending.saturating_sub(old).saturating_add(new);
                    changed = true;
                }
            }
        }
        if changed {
            self.sync_total(&mut state);
        }
    }
}

/// Runs `f` with the progress line temporarily hidden, so stdout output does
/// not collide with it. A no-op when there is no progress display.
fn suspend_progress<F: FnOnce() -> R, R>(progress: Option<&Progress>, f: F) -> R {
    match progress {
        Some(p) => p.bar.suspend(f),
        None => f(),
    }
}

/// Stops the background size monitor and clears the progress line.
/// Safe to call more than once.
fn shutdown_progress(
    stop: &Mutex<bool>,
    condvar: &Condvar,
    monitor: &mut Option<thread::JoinHandle<()>>,
    progress: Option<&Progress>,
) {
    {
        let mut guard = stop.lock().unwrap_or_else(|e| e.into_inner());
        *guard = true;
        condvar.notify_all();
    }
    if let Some(handle) = monitor.take() {
        let _ = handle.join();
    }
    if let Some(p) = progress {
        p.bar.finish_and_clear();
    }
}

/// Result of processing one command line argument.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum Outcome {
    Digest(Vec<u8>, u64),
    /// Input that was deliberately not hashed: a duplicate suppressed by
    /// --avoid-duplicates, or a symbolic link skipped by --ignore-symlinks.
    /// Carries the note printed on stderr, so the reason and the path the user
    /// wrote are not lost. Not an error, so it does not affect the exit status.
    Skipped(String),
    Failed(String),
}

/// Set once writing a result to stdout has failed. The write error is printed
/// only for the first failure; every later result fails the same way (broken
/// pipe) but hashing and counting continue regardless. The buffered data is
/// still there afterwards, so the final flush in main() fails for the same
/// reason; this flag keeps that second, less informative message from being
/// printed.
static STDOUT_BROKEN: AtomicBool = AtomicBool::new(false);

/// Scales a byte-per-second rate into a human-readable binary unit
fn scale_speed_unit(bps: f64) -> (f64, &'static str) {
    const UNITS: [&str; 6] = ["B", "KiB", "MiB", "GiB", "TiB", "PiB"];
    let mut speed = bps;
    let mut unit = 0usize;
    for _ in 0..5 {
        let step = speed >= 1024.0;
        let factor = if step { 1.0 / 1024.0 } else { 1.0 };
        speed *= factor;
        unit += usize::from(step);
    }
    (speed, UNITS.get(unit).copied().unwrap_or("B"))
}

/// Writes results out, either immediately or in command line order.
///
/// In ordered mode a result is printed as soon as every earlier argument has
/// been printed, so output starts flowing long before the slowest file is done.
struct Emitter {
    ordered: bool,
    base32: bool,
    /// False when --no-names asked for bare digests.
    show_names: bool,
    /// Upper-case algorithm tag for BSD-style --tag output. None disables tag
    /// formatting.
    tag: Option<&'static str>,
    state: Mutex<EmitterState>,
    failed: AtomicBool,
    stats_skipped: AtomicUsize,
    stats_failed: AtomicUsize,
    stats_hashed: AtomicUsize,
    stats_bytes: AtomicU64,
}

#[derive(Debug, Default)]
struct EmitterState {
    /// Index of the next argument to print, in ordered mode.
    next: usize,
    /// Results that finished ahead of their turn.
    waiting: VecDeque<Option<(String, Outcome)>>,
}

impl Emitter {
    fn new(ordered: bool, base32: bool, show_names: bool, tag: Option<&'static str>) -> Self {
        Emitter {
            ordered,
            base32,
            show_names,
            tag,
            state: Mutex::new(EmitterState { next: 0, waiting: VecDeque::new() }),
            failed: AtomicBool::new(false),
            stats_skipped: AtomicUsize::new(0),
            stats_failed: AtomicUsize::new(0),
            stats_hashed: AtomicUsize::new(0),
            stats_bytes: AtomicU64::new(0),
        }
    }

    fn failed(&self) -> bool {
        self.failed.load(Ordering::SeqCst)
    }

    fn submit(&self, index: usize, path: &str, outcome: Outcome, progress: Option<&Progress>) {
        if !self.ordered {
            self.write_one(path, outcome, progress);
            return;
        }

        let mut state = self.state.lock().unwrap_or_else(|e| e.into_inner());
        let offset = match index.checked_sub(state.next) {
            Some(o) => o,
            None => return, // stale/duplicate submission; nothing to do
        };
        if state.waiting.len() <= offset {
            state.waiting.resize(offset + 1, None);
        }
        if let Some(slot) = state.waiting.get_mut(offset) {
            *slot = Some((path.to_string(), outcome));
        }

        // The lock stays held across write_one: ordered output is serialized
        // anyway, and dropping the lock between popping a result and printing
        // it would let the next file's thread overtake this one
        while state.waiting.front().is_some_and(Option::is_some) {
            if let Some(Some((p, o))) = state.waiting.pop_front() {
                state.next += 1;
                self.write_one(&p, o, progress);
            }
        }
    }

    /// Emits a single result. A write failure (broken pipe or otherwise) is
    /// reported once only; the remaining files are still processed.
    fn write_one(&self, path: &str, outcome: Outcome, progress: Option<&Progress>) {
        match outcome {
            Outcome::Skipped(note) => {
                self.stats_skipped.fetch_add(1, Ordering::Relaxed);
                suspend_progress(progress, || safe_eprintln!("rusha3: {}", note));
            }
            Outcome::Failed(msg) => {
                self.stats_failed.fetch_add(1, Ordering::Relaxed);
                self.failed.store(true, Ordering::SeqCst);
                suspend_progress(progress, || safe_eprintln!("rusha3: {}: {}", path, msg));
            }
            Outcome::Digest(digest, bytes) => {
                self.stats_hashed.fetch_add(1, Ordering::Relaxed);
                // `bytes` is the authoritative count from the reporter callback
                // (hashed.get()), not from hash_input's return value. The second
                // field of Outcome::Digest carries it for future per-file reporting;
                // stats_bytes accumulates it here.
                let _ = self.stats_bytes.try_update(Ordering::Relaxed, Ordering::Relaxed, |v| {
                    Some(v.saturating_add(bytes))
                });
                let encoded = match encode_digest(&digest, self.base32) {
                    Ok(s) => s,
                    Err(e) => {
                        self.stats_failed.fetch_add(1, Ordering::Relaxed);
                        self.failed.store(true, Ordering::SeqCst);
                        suspend_progress(progress, || {
                            safe_eprintln!("rusha3: {}: cannot encode result: {}", path, e);
                        });
                        return;
                    }
                };
                let written = suspend_progress(progress, || {
                    let stdout = io::stdout();
                    let mut handle = stdout.lock();
                    write_formatted_line(&mut handle, &encoded, path, self.show_names, self.tag)
                });
                if let Err(e) = written {
                    self.failed.store(true, Ordering::SeqCst);
                    // Only the first write failure is worth a message; after a
                    // broken pipe every later result fails identically, and the
                    // run still keeps hashing and counting the remaining files
                    if !STDOUT_BROKEN.swap(true, Ordering::SeqCst) {
                        suspend_progress(progress, || {
                            safe_eprintln!("rusha3: {}: cannot write result: {}", path, e);
                        });
                    }
                }
            }
        }
    }

    fn print_stats(&self, start: std::time::Instant) {
        let elapsed = start.elapsed().as_secs_f64();
        let bytes = self.stats_bytes.load(Ordering::Relaxed);
        let bps = if elapsed > 0.0 { bytes as f64 / elapsed } else { 0.0 };
        let (speed, unit_str) = scale_speed_unit(bps);

        safe_eprintln!(
            "{} hashed ({}), {} skipped, {} failed, speed: {:.1} {}/s",
            self.stats_hashed.load(Ordering::Relaxed),
            indicatif::HumanBytes(bytes),
            self.stats_skipped.load(Ordering::Relaxed),
            self.stats_failed.load(Ordering::Relaxed),
            speed,
            unit_str
        );
    }
}

/// Size and modification time of an opened file, used to notice that a file
/// named twice on the command line changed in between.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
struct FileStamp {
    size: u64,
    mtime: Option<SystemTime>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum Seen {
    First,
    Again {
        changed: bool,
        /// Path this file was named with the first time it was visited, so a
        /// later duplicate can say what it is a duplicate of.
        first_path: String,
    },
}

/// What was recorded the first time a file was visited.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct Visit {
    /// The path as it was given on the command line. Kept only when
    /// --avoid-duplicates needs it for the skip message.
    path: Option<String>,
    stamp: FileStamp,
}

/// Remembers which files have already been visited, keyed by their unique id.
#[derive(Debug, Default)]
struct DupRegistry {
    seen: Mutex<HashMap<u128, Visit>>,
    changed: AtomicBool,
}

impl DupRegistry {
    fn check(
        &self,
        key: u128,
        path: &str,
        stamp: FileStamp,
        keep_path: bool,
        track_change: bool,
    ) -> Seen {
        let mut seen = self.seen.lock().unwrap_or_else(|e| e.into_inner());
        match seen.entry(key) {
            Entry::Vacant(slot) => {
                slot.insert(Visit { path: keep_path.then(|| path.to_string()), stamp });
                Seen::First
            }
            Entry::Occupied(mut slot) => {
                let previous = slot.get_mut();
                let changed = track_change && previous.stamp != stamp;
                let first_path = previous.path.clone().unwrap_or_else(|| path.to_string());
                // Compare against the most recent visit, keeping the first
                // path for the duplicate message.
                if track_change {
                    previous.stamp = stamp;
                }
                if changed {
                    self.changed.store(true, Ordering::SeqCst);
                }
                Seen::Again { changed, first_path }
            }
        }
    }

    fn changed(&self) -> bool {
        self.changed.load(Ordering::SeqCst)
    }
}

/// Unique identity of a file: device id + inode number on Unix, volume serial
/// number + file index on Windows.
///
/// On both Unix and Windows the values come from the stat() behind `Metadata`
/// of the already opened handle, so they cannot race with the path being
/// replaced between open() and stat().
#[cfg(unix)]
fn file_key(file: &fs::File, _path: &Path) -> Option<u128> {
    use std::os::unix::fs::MetadataExt;
    let meta = file.metadata().ok()?;
    Some((u128::from(meta.dev()) << 64) | u128::from(meta.ino()))
}

/// Unique identity of a file: volume serial number + file index on Windows.
///
/// Both come from GetFileInformationByHandle behind `Metadata` of the already
/// opened handle (`std::os::windows::fs::MetadataExt`, enabled on Windows via
/// the nightly `windows_by_handle` feature), so they cannot race with the path
/// being replaced between open() and stat().
#[cfg(windows)]
fn file_key(file: &fs::File, _path: &Path) -> Option<u128> {
    use std::os::windows::fs::MetadataExt;
    let meta = file.metadata().ok()?;
    let volume = meta.volume_serial_number()?;
    let index = meta.file_index()?;
    Some((u128::from(volume) << 64) | u128::from(index))
}

#[cfg(not(any(unix, windows)))]
fn file_key(_file: &fs::File, _path: &Path) -> Option<u128> {
    None
}

/// Budget limiting how many bytes may be memory mapped at the same time.
///
/// Hashing N large files in parallel used to mean N simultaneous mappings, which
/// is a good way to thrash the page cache (and to run out of address space on
/// 32 bit). Files that do not fit in the remaining budget are streamed instead.
#[derive(Debug)]
struct MmapBudget {
    remaining: AtomicU64,
    enabled: bool,
}

/// Reservation held for as long as a mapping is alive.
#[derive(Debug)]
struct MmapReservation<'a> {
    budget: &'a MmapBudget,
    size: u64,
}

impl Drop for MmapReservation<'_> {
    fn drop(&mut self) {
        self.budget.remaining.fetch_add(self.size, Ordering::Relaxed);
    }
}

impl MmapBudget {
    fn new(enabled: bool) -> Self {
        let initial = if enabled { mmap_budget_bytes() } else { 0 };
        MmapBudget { remaining: AtomicU64::new(initial), enabled }
    }

    /// Reserves `want` bytes of mapping budget, or returns None if mapping this
    /// file would be unreasonable right now.
    fn reserve(&self, want: u64) -> Option<MmapReservation<'_>> {
        if !self.enabled || want == 0 {
            return None;
        }
        self.remaining
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |current| {
                if want > current { None } else { Some(current - want) }
            })
            .ok()?;
        Some(MmapReservation { budget: self, size: want })
    }
}

/// Total number of bytes we are willing to have mapped at once.
///
/// On 32-bit targets the address space cap (512 MiB) dominates and a RAM
/// floor prevents tiny systems from using mmap at all.  On 64-bit targets
/// the budget is a fixed fraction of MemAvailable, clamped to [MIN, MAX].
#[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]
fn mmap_budget_bytes() -> u64 {
    const MIN_BUDGET: u64 = 64 << 20; // 64 MiB
    const MAX_BUDGET: u64 = 8 << 30; // 8 GiB
    const ADDR32_CAP: u64 = 512 << 20; // 512 MiB
    const MIN_RAM_FOR_MMAP: u64 = 2 * 1024 * 1024 * 1024; // 2 GiB
    const SAFETY_FACTOR: f64 = 0.70;

    // 32-bit: address space is the hard limit.
    if cfg!(target_pointer_width = "32") {
        let ram = available_memory().unwrap_or(0);
        if ram < MIN_RAM_FOR_MMAP {
            return MIN_BUDGET;
        }
        return ADDR32_CAP.min(ram / 2).max(MIN_BUDGET);
    }

    // 64-bit
    let available = match available_memory() {
        Some(v) => v,
        None => return 1 << 30,
    };

    if available < MIN_RAM_FOR_MMAP {
        return MIN_BUDGET;
    }

    let budget = (available as f64 * SAFETY_FACTOR) as u64;
    budget.clamp(MIN_BUDGET, MAX_BUDGET)
}

/// Best-effort "how much memory can still be used" in bytes.
fn available_memory() -> Option<u64> {
    available_memory_platform()
}

#[cfg(target_os = "linux")]
fn available_memory_platform() -> Option<u64> {
    use std::fs;

    let contents = fs::read_to_string("/proc/meminfo").ok()?;
    for line in contents.lines() {
        if let Some(rest) = line.strip_prefix("MemAvailable:")
            && let Some(kb) =
                rest.trim().strip_suffix("kB").and_then(|s| s.trim().parse::<u64>().ok())
        {
            return Some(kb.saturating_mul(1024));
        }
    }
    // Kernel < 3.14 or unparseable MemAvailable: MemFree is a conservative
    // underestimate (ignores reclaimable caches) but safe for budgeting.
    for line in contents.lines() {
        if let Some(rest) = line.strip_prefix("MemFree:")
            && let Some(kb) =
                rest.trim().strip_suffix("kB").and_then(|s| s.trim().parse::<u64>().ok())
        {
            return Some(kb.saturating_mul(1024));
        }
    }
    None
}

#[cfg(not(target_os = "linux"))]
fn available_memory_platform() -> Option<u64> {
    let mut sys = System::new();
    sys.refresh_memory();
    match sys.available_memory() {
        0 => None,
        bytes => Some(bytes),
    }
}

/// Everything one worker needs to turn a path into an Outcome.
struct Runner<'a> {
    spec: HashSpec<'a>,
    progress: Option<&'a Progress>,
    registry: &'a DupRegistry,
    budget: &'a MmapBudget,
    avoid_duplicates: bool,
    ignore_symlinks: bool,
    directio: bool,
    stats: bool,
}

impl Runner<'_> {
    fn run_one(&self, index: usize, path: &str) -> Outcome {
        // Bytes actually fed to the hasher for this path, used to settle its
        // share of the progress total once it is done.
        let hashed = Cell::new(0u64);
        let is_stdin = path == "-";
        // True when stat() cannot tell how many bytes will be read: stdin, but
        // also FIFOs, sockets and device files (hash_file sets it for those).
        // For such inputs the total is grown alongside the position and they
        // settle as 0, so their bytes are never counted twice.
        let size_unknown = Cell::new(is_stdin);

        let reporter = |n: u64| {
            hashed.set(hashed.get().saturating_add(n));
            if let Some(p) = self.progress {
                p.advance(index, n, size_unknown.get());
            }
        };
        let report: Option<&dyn Fn(u64)> =
            if self.progress.is_some() || self.stats { Some(&reporter) } else { None };

        let outcome = if is_stdin {
            let stdin = io::stdin();
            let mut handle = stdin.lock();
            if let Some(p) = self.progress {
                p.start_file(index, path, 0);
            }
            match hash_input(DataSource::Reader(&mut handle), &self.spec, report) {
                Ok(digest) => Outcome::Digest(digest, hashed.get()),
                Err(e) => Outcome::Failed(e.to_string()),
            }
        } else {
            match self.hash_file(index, path, report, &size_unknown) {
                Outcome::Digest(digest, _) => Outcome::Digest(digest, hashed.get()),
                other => other,
            }
        };

        // Settle the progress accounting even when the file failed or was
        // skipped, so a bad path stops inflating the total. Inputs with an
        // unknown size already fed every byte into `settled` via advance(),
        // so they settle as 0 to avoid counting their bytes a second time.
        if let Some(p) = self.progress {
            p.finish_file(index, if size_unknown.get() { 0 } else { hashed.get() });
        }

        outcome
    }

    fn hash_file(
        &self,
        index: usize,
        path: &str,
        report: Option<&dyn Fn(u64)>,
        size_unknown: &Cell<bool>,
    ) -> Outcome {
        let (file, is_direct) = match open_input(path, self.ignore_symlinks, self.directio) {
            Ok(f) => f,
            Err(e) => {
                // O_NOFOLLOW reports a symlink with a different errno depending
                // on the system (ELOOP, EMLINK, EFTYPE), so ask the filesystem
                // what it is instead of guessing from the error code.
                if self.ignore_symlinks && is_symlink(path) {
                    return Outcome::Skipped(format!("skipped symlink: {}", path));
                }
                return Outcome::Failed(e.to_string());
            }
        };
        let meta = match file.metadata() {
            Ok(m) => m,
            Err(e) => return Outcome::Failed(format!("cannot stat: {}", e)),
        };

        // Only regular files have a stat() size that matches the number of
        // readable bytes; everything else (FIFO, socket, device) is treated
        // like stdin: the total grows as bytes are consumed.
        if !meta.is_file() {
            size_unknown.set(true);
        }

        // Opening a directory succeeds on Unix, so reject it explicitly instead
        // of failing later with a confusing read error
        if meta.is_dir() {
            return Outcome::Failed("is a directory".to_string());
        }

        if let Some(p) = self.progress {
            p.start_file(index, path, if size_unknown.get() { 0 } else { meta.len() });
        }

        // Identity and change detection, both derived from the open handle.
        // Only regular files participate in change detection; non-regular files
        // are tracked solely when --avoid-duplicates is requested.
        let is_regular = meta.is_file();
        let file_len = meta.len();
        if (self.avoid_duplicates || is_regular)
            && let Some(key) = file_key(&file, Path::new(path))
        {
            let stamp = FileStamp { size: file_len, mtime: meta.modified().ok() };
            if let Seen::Again { changed, first_path } =
                self.registry.check(key, path, stamp, self.avoid_duplicates, is_regular)
            {
                if changed {
                    suspend_progress(self.progress, || {
                        safe_eprintln!(
                            "rusha3: {}: file changed since it was first read in this run",
                            path
                        );
                    });
                }
                if self.avoid_duplicates {
                    // Naming both paths is what makes the message useful, since
                    // hard links and different spellings do not look alike
                    return Outcome::Skipped(if first_path == path {
                        format!("skipped duplicate: {}", path)
                    } else {
                        format!("skipped duplicate: {} (already hashed as {})", path, first_path)
                    });
                }
            }
        }

        // Only regular files are worth mapping, and only within the budget.
        let use_direct = is_direct && is_regular && file_len > 0;
        let reservation = if is_regular { self.budget.reserve(file_len) } else { None };

        let result = match reservation {
            Some(reservation) => {
                let mut opts = memmap2::MmapOptions::new();
                if let Ok(len) = usize::try_from(file_len) {
                    opts.len(len);
                }
                // SAFETY: `file` is an open regular file handle mapped read-only
                // up to the reserved `file_len` snapshot. Concurrent truncation
                // by another process can raise SIGBUS; `--no-mmap` avoids that.
                #[allow(unsafe_code)]
                match unsafe { opts.map(&file) } {
                    Ok(mmap) => {
                        let _res = reservation; // Keep reservation alive alongside mmap
                        #[cfg(unix)]
                        let _ = mmap.advise(memmap2::Advice::Sequential);
                        hash_input(DataSource::Slice(&mmap), &self.spec, report)
                    }
                    // Fallback for mmap failures (e.g., 0-byte files, special filesystems)
                    Err(_) => {
                        drop(reservation); // Drop reservation on failure
                        hash_file_reader(file, &self.spec, report, use_direct, file_len)
                    }
                }
            }
            None => hash_file_reader(file, &self.spec, report, use_direct, file_len),
        };

        match result {
            Ok(digest) => Outcome::Digest(digest, 0),
            Err(e) => Outcome::Failed(e.to_string()),
        }
    }
}

// ---------------------------------------------------------------------------
// --check mode: parsing checksum files and verifying them in parallel
// ---------------------------------------------------------------------------

/// One parsed line of a checksum file.
///
/// The path is decoded from the file's escape style, so callers can simply
/// `fs::open` it. The hash is kept verbatim (hex) for the comparison.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Default)]
struct ParsedChecksum {
    /// Algorithm name as written in the file (e.g. "SHA3-256", "shake128").
    /// For GNU-format lines this carries the user's --algorithm choice.
    algo_name: String,
    /// Filesystem path the hash refers to.
    path: String,
    /// Hex digest exactly as recorded. Lower-case on the GNU side, but
    /// the comparison is case-insensitive so any case is accepted.
    hash: String,
}

/// Escapes `\`, `\n`, and `\r`. The bool is true when anything was escaped,
/// meaning the checksum line (GNU or BSD `--tag`) must carry a leading `\`.
fn escape_path(s: &str) -> (bool, Cow<'_, str>) {
    let special_count = s.bytes().filter(|b| matches!(b, b'\\' | b'\n' | b'\r')).count();
    if special_count == 0 {
        return (false, Cow::Borrowed(s));
    }

    let mut out = String::with_capacity(s.len() + special_count);
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            _ => out.push(ch),
        }
    }
    (true, Cow::Owned(out))
}

/// Reverses GNU coreutils backslash escaping (`\\`, `\n`, `\r`).
/// Returns `None` on unknown escape sequences, trailing `\`, or raw NUL/CR/LF.
fn unescape_path(s: &str) -> Option<Cow<'_, str>> {
    if s.bytes().any(|b| matches!(b, b'\0' | b'\n' | b'\r')) {
        return None;
    }
    if !s.contains('\\') {
        return Some(Cow::Borrowed(s));
    }

    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            match chars.next()? {
                '\\' => out.push('\\'),
                'n' => out.push('\n'),
                'r' => out.push('\r'),
                _ => return None,
            }
        } else {
            out.push(ch);
        }
    }
    Some(Cow::Owned(out))
}

fn is_valid_hex_hash(h: &str) -> bool {
    !h.is_empty() && h.len() % 2 == 0 && h.bytes().all(|b| b.is_ascii_hexdigit())
}

fn is_valid_algo_name(name: &str) -> bool {
    let mut chars = name.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    first.is_ascii_alphabetic()
        && chars.all(|c| c.is_ascii_alphanumeric() || matches!(c, '-' | '_' | '/'))
}

fn decode_path(raw: &str, unescape: bool) -> Option<String> {
    if raw.is_empty() {
        return None;
    }
    if unescape {
        Some(unescape_path(raw)?.into_owned())
    } else if raw.bytes().any(|b| matches!(b, b'\0' | b'\n' | b'\r')) {
        None
    } else {
        Some(raw.to_string())
    }
}

/// Tries to parse a `ALGO (PATH) = HEXHASH` (or OpenSSL-style `ALGO(PATH)= HEXHASH`)
/// line. Assumes any leading `\` escape marker has already been stripped by the
/// caller (passing `unescape = true`). Returns `None` if the shape is wrong, so the
/// caller can fall back to the GNU parser.
fn parse_bsd_line(line: &str, unescape: bool) -> Option<ParsedChecksum> {
    let open_paren = line.find('(')?;
    let before_paren = line.get(..open_paren)?;
    let algo_name = before_paren.strip_suffix(' ').unwrap_or(before_paren);

    if !is_valid_algo_name(algo_name) {
        return None;
    }

    let after_open = line.get(open_paren + 1..)?;

    // Match the delimiter from the right: `) = HEXHASH` or `)= HEXHASH`
    // (and `) =HEXHASH` / `)=HEXHASH` as accepted by GNU coreutils `bsd_split_3`).
    let eq_pos = after_open.rfind('=')?;
    let before_eq = after_open.get(..eq_pos)?;
    let after_eq = after_open.get(eq_pos + 1..)?;

    let hash = after_eq.strip_prefix(' ').unwrap_or(after_eq);
    if !is_valid_hex_hash(hash) {
        return None;
    }

    let escaped_path = before_eq.strip_suffix(") ").or_else(|| before_eq.strip_suffix(')'))?;

    let path = decode_path(escaped_path, unescape)?;

    Some(ParsedChecksum { algo_name: algo_name.to_string(), path, hash: hash.to_string() })
}

/// Tries to parse a `HEXHASH  PATH` or `HEXHASH *PATH` line.
/// Delimiter is matched strictly from the first ASCII whitespace character.
/// Assumes any leading `\` escape marker has already been stripped by the caller
/// (passing `unescape = true`).
fn parse_gnu_line(line: &str, default_algo: Algorithm, unescape: bool) -> Option<ParsedChecksum> {
    let first_ws = line.find(|c: char| c.is_ascii_whitespace())?;
    let hash_part = line.get(..first_ws)?;
    if !is_valid_hex_hash(hash_part) {
        return None;
    }

    let rest = line.get(first_ws..)?;
    let path_part = rest.strip_prefix("  ").or_else(|| rest.strip_prefix(" *"))?;

    let path = decode_path(path_part, unescape)?;

    Some(ParsedChecksum {
        algo_name: default_algo.name().to_string(),
        path,
        hash: hash_part.to_string(),
    })
}

/// Parses one line of a checksum file. Returns None for lines that should be
/// skipped silently (comments, blank lines) and Some(Err) for malformed lines
/// that warrant a warning.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum ParseResult {
    Skip,
    Ok(ParsedChecksum),
    Malformed,
}

/// Validates algorithm name and hash length during parsing so malformed
/// BSD/GNU lines count towards improperly formatted lines matching coreutils.
fn validate_checksum_spec(cm: &ParsedChecksum) -> bool {
    let algo = match algo_from_name(&cm.algo_name) {
        Some(a) => a,
        None => return false,
    };
    if !is_valid_hex_hash(&cm.hash) {
        return false;
    }
    let byte_len = cm.hash.len() / 2;
    if algo.is_xof() {
        if byte_len == 0 {
            return false;
        }
    } else {
        let expected = match algo {
            Algorithm::Sha3_256 => 32,
            Algorithm::Sha3_384 => 48,
            Algorithm::Sha3_512 => 64,
            _ => return false,
        };
        if byte_len != expected {
            return false;
        }
    }
    true
}

/// Parses one line of a checksum file. `ParseResult::Skip` for lines that should
/// be skipped silently (comments, blank lines), `ParseResult::Malformed` for
/// anything that warrants a warning.
fn parse_checksum_line(raw: &str, default_algo: Algorithm) -> ParseResult {
    // Strip a single LF or CRLF line terminator without clobbering a bare '\r'.
    let line = raw.strip_suffix("\r\n").or_else(|| raw.strip_suffix('\n')).unwrap_or(raw);

    let trimmed = line.trim_ascii_start();
    if trimmed.is_empty() || trimmed.starts_with('#') {
        return ParseResult::Skip;
    }

    // GNU coreutils marks lines whose path needed escaping with a leading
    // backslash for both GNU and BSD styles; only those lines get unescaped.
    let (stripped_line, unescape) = match line.strip_prefix('\\') {
        Some(rest) => (rest, true),
        None => (line, false),
    };

    if let Some(cm) = parse_bsd_line(stripped_line, unescape) {
        return if validate_checksum_spec(&cm) {
            ParseResult::Ok(cm)
        } else {
            ParseResult::Malformed
        };
    }
    if let Some(cm) = parse_gnu_line(stripped_line, default_algo, unescape) {
        return if validate_checksum_spec(&cm) {
            ParseResult::Ok(cm)
        } else {
            ParseResult::Malformed
        };
    }
    ParseResult::Malformed
}

/// Formats a raw malformed line safely for terminal output (escaping control
/// characters and capping length so binary/huge lines cannot spoof or flood stderr).
fn format_malformed_preview(raw: &[u8]) -> String {
    const MAX_PREVIEW_CHARS: usize = 120;
    let stripped = raw.strip_suffix(b"\r\n").or_else(|| raw.strip_suffix(b"\n")).unwrap_or(raw);
    let lossy = String::from_utf8_lossy(stripped);

    let mut out = String::new();
    for (idx, ch) in lossy.chars().enumerate() {
        if idx >= MAX_PREVIEW_CHARS {
            out.push_str("...");
            break;
        }
        if ch.is_control() {
            out.extend(ch.escape_default());
        } else {
            out.push(ch);
        }
    }
    out
}

/// A reader that uses O_DIRECT with aligned buffers to bypass the page cache.
/// Reads directly into an aligned buffer and pumps bytes to the hasher with
/// zero intermediate copies.
#[cfg(any(
    target_os = "linux",
    target_os = "android",
    target_os = "freebsd",
    target_os = "netbsd",
    target_os = "dragonfly"
))]
struct DirectIoReader {
    file: fs::File,
    buf: aligned_vec::AVec<u8, aligned_vec::ConstAlign<4096>>,
}

#[cfg(any(
    target_os = "linux",
    target_os = "android",
    target_os = "freebsd",
    target_os = "netbsd",
    target_os = "dragonfly"
))]
impl DirectIoReader {
    const ALIGN: usize = 4096;
    const BUF_SIZE: usize = 1024 * 1024;

    fn new(file: fs::File, file_len: u64) -> Self {
        let wanted = usize::try_from(file_len).unwrap_or(Self::BUF_SIZE).min(Self::BUF_SIZE);
        let buf_len = wanted.next_multiple_of(Self::ALIGN).max(Self::ALIGN);
        // Zero-initialize via aligned-vec so uninitialized memory is never read on partial fills.
        let buf = aligned_vec::avec![[{ Self::ALIGN }] | 0u8; buf_len];
        Self { file, buf }
    }

    fn disable_direct_io(file: &fs::File) -> bool {
        use rustix::fs::{OFlags, fcntl_getfl, fcntl_setfl};
        if let Ok(flags) = fcntl_getfl(file)
            && flags.contains(OFlags::DIRECT)
        {
            return fcntl_setfl(file, flags - OFlags::DIRECT).is_ok();
        }
        false
    }

    fn pump(&mut self, hasher: &mut impl Update, report: Option<&dyn Fn(u64)>) -> io::Result<()> {
        use std::os::unix::fs::FileExt;

        let buf_slice = self.buf.as_mut_slice();
        let mut file_offset: u64 = 0;
        let mut direct_active = true;
        loop {
            match self.file.read_at(buf_slice, file_offset) {
                Ok(0) => break,
                Ok(count) => {
                    if let Some(slice) = buf_slice.get(..count) {
                        hasher.update(slice);
                    }
                    if let Some(report) = report {
                        report(count as u64);
                    }
                    file_offset += count as u64;
                    if direct_active
                        && !count.is_multiple_of(Self::ALIGN)
                        && Self::disable_direct_io(&self.file)
                    {
                        direct_active = false;
                    }
                }
                Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                Err(e) if file_offset == 0 && e.raw_os_error() == Some(libc::ESPIPE) => {
                    return pump_reader(&mut self.file, hasher, report);
                }
                Err(e)
                    if direct_active
                        && matches!(
                            e.raw_os_error(),
                            Some(libc::EINVAL | libc::EOPNOTSUPP | libc::ENOSYS)
                        ) =>
                {
                    if Self::disable_direct_io(&self.file) {
                        direct_active = false;
                        continue;
                    }
                    return Err(e);
                }
                Err(e) => return Err(e),
            }
        }
        Ok(())
    }
}

/// Verifies one path against its expected hash. Mirrors `Runner::hash_file`,
/// including the shared mmap budget, so verifying many files in parallel
/// cannot pin an unbounded number of mappings.
struct CheckRunner<'a> {
    ignore_symlinks: bool,
    progress: Option<&'a Progress>,
    budget: &'a MmapBudget,
    directio: bool,
    stats: bool,
}

impl CheckRunner<'_> {
    fn run(&self, index: usize, cm: &ParsedChecksum) -> CheckOutcome {
        let hashed = Cell::new(0u64);
        let size_unknown = Cell::new(false);

        let reporter = |n: u64| {
            hashed.set(hashed.get().saturating_add(n));
            if let Some(p) = self.progress {
                p.advance(index, n, size_unknown.get());
            }
        };
        let report: Option<&dyn Fn(u64)> =
            if self.progress.is_some() || self.stats { Some(&reporter) } else { None };

        let outcome = self.check_one(index, cm, report, &size_unknown, &hashed);

        let bytes_count = hashed.get();
        if let Some(p) = self.progress {
            p.finish_file(index, if size_unknown.get() { 0 } else { bytes_count });
        }

        outcome
    }

    fn check_one(
        &self,
        index: usize,
        cm: &ParsedChecksum,
        report: Option<&dyn Fn(u64)>,
        size_unknown: &Cell<bool>,
        hashed: &Cell<u64>,
    ) -> CheckOutcome {
        // Resolve the algorithm and (for XOFs) the expected digest length from
        // the recorded hash.
        let spec = match build_check_spec(cm) {
            Ok(s) => s,
            Err(reason) => return CheckOutcome::OtherError(reason),
        };

        // "-" as a path would clash with stdin being used for the checksum file
        // itself in --check mode. Reject it explicitly.
        if cm.path == "-" {
            return CheckOutcome::OtherError(
                "stdin (-) is not supported as a path in --check files".to_string(),
            );
        }

        let (file, is_direct) = match open_input(&cm.path, self.ignore_symlinks, self.directio) {
            Ok(f) => f,
            Err(e) => {
                if self.ignore_symlinks && is_symlink(&cm.path) {
                    return CheckOutcome::Skipped(format!(
                        "skipped symlink: {}",
                        escape_control_chars(&cm.path)
                    ));
                }
                return if e.kind() == io::ErrorKind::NotFound {
                    CheckOutcome::Missing(e.to_string())
                } else {
                    CheckOutcome::OtherError(e.to_string())
                };
            }
        };

        let meta = match file.metadata() {
            Ok(m) => m,
            Err(e) => return CheckOutcome::OtherError(format!("cannot stat: {}", e)),
        };
        if !meta.is_file() {
            size_unknown.set(true);
        }
        if meta.is_dir() {
            return CheckOutcome::OtherError("is a directory".to_string());
        }

        if let Some(p) = self.progress {
            p.start_file(index, &cm.path, if size_unknown.get() { 0 } else { meta.len() });
        }

        // Same policy as Runner::hash_file: only regular files are worth
        // mapping, and only within the shared budget.
        let is_regular = meta.is_file();
        let file_len = meta.len();
        let use_direct = is_direct && is_regular && file_len > 0;
        let reservation = if is_regular { self.budget.reserve(file_len) } else { None };

        let result = match reservation {
            Some(res) => {
                let mut opts = memmap2::MmapOptions::new();
                if let Ok(len) = usize::try_from(file_len) {
                    opts.len(len);
                }
                // SAFETY: `file` is an open regular file handle mapped read-only
                // up to the reserved `file_len` snapshot. Concurrent truncation
                // by another process can raise SIGBUS; `--no-mmap` avoids that.
                #[allow(unsafe_code)]
                match unsafe { opts.map(&file) } {
                    Ok(mmap) => {
                        let _keep = res; // hold the reservation alongside the mapping
                        #[cfg(unix)]
                        let _ = mmap.advise(memmap2::Advice::Sequential);
                        hash_input(DataSource::Slice(&mmap), &spec, report)
                    }
                    Err(_) => {
                        drop(res);
                        hash_file_reader(file, &spec, report, use_direct, file_len)
                    }
                }
            }
            None => hash_file_reader(file, &spec, report, use_direct, file_len),
        };

        match result {
            Ok(actual) => {
                let actual_hex = match encode_digest(&actual, false) {
                    Ok(h) => h,
                    Err(e) => return CheckOutcome::OtherError(e.to_string()),
                };
                if actual_hex.eq_ignore_ascii_case(&cm.hash) {
                    CheckOutcome::Matched(hashed.get())
                } else {
                    CheckOutcome::Mismatched(hashed.get())
                }
            }
            Err(e) => CheckOutcome::OtherError(e.to_string()),
        }
    }
}

/// Spawns the background size monitor for --progress. Sleeps in MONITOR_TICK
/// steps so a shutdown signal is honoured within 100 ms; the sizes of all
/// unfinished files are re-stat()ed once the ticks add up to RESTAT_INTERVAL.
/// Stopped by shutdown_progress().
fn spawn_restat_monitor(
    progress: &Arc<Progress>,
    stop: &Arc<Mutex<bool>>,
    condvar: &Arc<Condvar>,
) -> thread::JoinHandle<()> {
    let progress = Arc::clone(progress);
    let stop = Arc::clone(stop);
    let condvar = Arc::clone(condvar);
    thread::spawn(move || {
        let mut since_restat = Duration::ZERO;
        loop {
            let guard = stop.lock().unwrap_or_else(|e| e.into_inner());
            let (guard, timeout) = condvar
                .wait_timeout_while(guard, MONITOR_TICK, |stopped| !*stopped)
                .unwrap_or_else(|e| e.into_inner());
            if *guard {
                return;
            }
            drop(guard);

            if timeout.timed_out() {
                since_restat += MONITOR_TICK;
                if since_restat >= RESTAT_INTERVAL {
                    since_restat = Duration::ZERO;
                    progress.restat();
                }
            }
        }
    })
}

/// Hashes a file using Direct I/O if requested and available, avoiding
/// intermediate memory copies, otherwise falls back to normal buffered read().
fn hash_file_reader(
    mut file: fs::File,
    spec: &HashSpec<'_>,
    report: Option<&dyn Fn(u64)>,
    directio: bool,
    file_len: u64,
) -> io::Result<Vec<u8>> {
    #[cfg(any(
        target_os = "linux",
        target_os = "android",
        target_os = "freebsd",
        target_os = "netbsd",
        target_os = "dragonfly"
    ))]
    if directio {
        let mut reader = DirectIoReader::new(file, file_len);
        return hash_input(DataSource::DirectIo(&mut reader), spec, report);
    }

    #[cfg(not(any(
        target_os = "linux",
        target_os = "android",
        target_os = "freebsd",
        target_os = "netbsd",
        target_os = "dragonfly"
    )))]
    let _ = (directio, file_len);

    hash_input(DataSource::Reader(&mut file), spec, report)
}

/// Builds the HashSpec described by a parsed checksum line, inferring the
/// SHAKE/cSHAKE output length from the recorded hash.
fn build_check_spec(cm: &ParsedChecksum) -> Result<HashSpec<'static>, String> {
    let algo = algo_from_name(&cm.algo_name)
        .ok_or_else(|| format!("unknown algorithm '{}' in checksum line", cm.algo_name))?;

    let byte_len = cm.hash.len() / 2;
    let size = if algo.is_xof() { byte_len } else { 0 };

    // Check mode does not use seeds/function names; cSHAKE without a custom
    // string falls back to plain SHAKE per SP 800-185, which is what we want
    // when re-checking a file produced by `cshake128` with no --seed.
    Ok(HashSpec { algorithm: algo, size, seed: None, function_name: b"" })
}

/// Result of checking one file.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum CheckOutcome {
    Matched(u64),
    Mismatched(u64),
    /// Input that was deliberately not hashed (e.g. skipped symlink).
    Skipped(String),
    /// File does not exist (`NotFound`). With --ignore-missing this becomes
    /// silent, without it the file is reported and counts toward failure.
    Missing(String),
    /// File could not be opened for a reason other than `NotFound`, was rejected
    /// as invalid in --check mode, or failed mid-way.
    OtherError(String),
}

/// Formats one `--check` stdout line, applying GNU backslash escaping and a
/// leading `\` when `path` contains `\`, `\n`, or `\r`.
fn format_check_line(path: &str, status: &str) -> String {
    let (escaped_any, escaped) = escape_path(path);
    format!("{}{}: {}", if escaped_any { "\\" } else { "" }, escaped, status)
}

/// Escapes control characters so paths from checksum files cannot inject
/// newlines or terminal escape sequences into stderr diagnostics.
fn escape_control_chars(s: &str) -> Cow<'_, str> {
    if !s.chars().any(char::is_control) {
        return Cow::Borrowed(s);
    }
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        if ch.is_control() {
            out.extend(ch.escape_default());
        } else {
            out.push(ch);
        }
    }
    Cow::Owned(out)
}

/// Writes check results out, either immediately or in command line order.
/// Modelled after `Emitter` but emits `path: OK` / `path: FAILED` style lines.
struct CheckEmitter {
    ordered: bool,
    ignore_missing: bool,
    state: Mutex<CheckState>,
    failed: AtomicBool,
    stats_ok: AtomicUsize,
    stats_mismatched: AtomicUsize,
    stats_skipped: AtomicUsize,
    stats_missing_ignored: AtomicUsize,
    stats_missing_failed: AtomicUsize,
    stats_other_error: AtomicUsize,
    stats_bytes: AtomicU64,
}

#[derive(Debug, Default)]
struct CheckState {
    next: usize,
    waiting: VecDeque<Option<(String, CheckOutcome)>>,
}

impl CheckEmitter {
    fn new(ordered: bool, ignore_missing: bool) -> Self {
        CheckEmitter {
            ordered,
            ignore_missing,
            state: Mutex::new(CheckState { next: 0, waiting: VecDeque::new() }),
            failed: AtomicBool::new(false),
            stats_ok: AtomicUsize::new(0),
            stats_mismatched: AtomicUsize::new(0),
            stats_skipped: AtomicUsize::new(0),
            stats_missing_ignored: AtomicUsize::new(0),
            stats_missing_failed: AtomicUsize::new(0),
            stats_other_error: AtomicUsize::new(0),
            stats_bytes: AtomicU64::new(0),
        }
    }

    fn failed(&self) -> bool {
        self.failed.load(Ordering::SeqCst)
    }

    /// Writes one line to stdout for a check result. A write failure is
    /// reported at most once per run (STDOUT_BROKEN is shared with hash mode,
    /// so a broken pipe is signalled a single time), marks the run failed, and
    /// hashing of the remaining files continues.
    fn write_stdout_line(&self, path: &str, line: &str, progress: Option<&Progress>) {
        let written = suspend_progress(progress, || {
            let stdout = io::stdout();
            let mut handle = stdout.lock();
            writeln!(handle, "{}", line)
        });
        if let Err(e) = written {
            self.failed.store(true, Ordering::SeqCst);
            if !STDOUT_BROKEN.swap(true, Ordering::SeqCst) {
                suspend_progress(progress, || {
                    safe_eprintln!(
                        "rusha3: {}: cannot write result: {}",
                        escape_control_chars(path),
                        e
                    );
                });
            }
        }
    }

    fn submit(&self, index: usize, path: &str, outcome: CheckOutcome, progress: Option<&Progress>) {
        if !self.ordered {
            self.write_one(path, outcome, progress);
            return;
        }

        let mut state = self.state.lock().unwrap_or_else(|e| e.into_inner());
        let offset = match index.checked_sub(state.next) {
            Some(o) => o,
            None => return, // stale/duplicate submission; nothing to do
        };
        if state.waiting.len() <= offset {
            state.waiting.resize(offset + 1, None);
        }
        if let Some(slot) = state.waiting.get_mut(offset) {
            *slot = Some((path.to_owned(), outcome));
        }

        while state.waiting.front().is_some_and(Option::is_some) {
            if let Some(Some((p, o))) = state.waiting.pop_front() {
                state.next += 1;
                self.write_one(&p, o, progress);
            }
        }
    }

    fn write_one(&self, path: &str, outcome: CheckOutcome, progress: Option<&Progress>) {
        match outcome {
            CheckOutcome::Matched(bytes) => {
                self.stats_ok.fetch_add(1, Ordering::Relaxed);
                let _ = self.stats_bytes.try_update(Ordering::Relaxed, Ordering::Relaxed, |v| {
                    Some(v.saturating_add(bytes))
                });
                self.write_stdout_line(path, &format_check_line(path, "OK"), progress);
            }
            CheckOutcome::Mismatched(bytes) => {
                self.stats_mismatched.fetch_add(1, Ordering::Relaxed);
                let _ = self.stats_bytes.try_update(Ordering::Relaxed, Ordering::Relaxed, |v| {
                    Some(v.saturating_add(bytes))
                });
                self.failed.store(true, Ordering::SeqCst);
                suspend_progress(progress, || {
                    safe_eprintln!(
                        "rusha3: WARNING: {}: computed checksum did NOT match",
                        escape_control_chars(path)
                    );
                });
                self.write_stdout_line(path, &format_check_line(path, "FAILED"), progress);
            }
            CheckOutcome::Skipped(note) => {
                self.stats_skipped.fetch_add(1, Ordering::Relaxed);
                suspend_progress(progress, || safe_eprintln!("rusha3: {}", note));
            }
            CheckOutcome::Missing(reason) => {
                if self.ignore_missing {
                    self.stats_missing_ignored.fetch_add(1, Ordering::Relaxed);
                } else {
                    self.stats_missing_failed.fetch_add(1, Ordering::Relaxed);
                    self.failed.store(true, Ordering::SeqCst);
                    suspend_progress(progress, || {
                        safe_eprintln!("rusha3: {}: {}", escape_control_chars(path), reason);
                    });
                    self.write_stdout_line(
                        path,
                        &format_check_line(path, "FAILED open or no such file"),
                        progress,
                    );
                }
            }
            CheckOutcome::OtherError(reason) => {
                self.stats_other_error.fetch_add(1, Ordering::Relaxed);
                self.failed.store(true, Ordering::SeqCst);
                suspend_progress(progress, || {
                    safe_eprintln!("rusha3: {}: {}", escape_control_chars(path), reason);
                });
                self.write_stdout_line(path, &format_check_line(path, "FAILED"), progress);
            }
        }
    }

    fn print_stats(&self, start: std::time::Instant, malformed_lines: usize) {
        let elapsed = start.elapsed().as_secs_f64();
        let bytes = self.stats_bytes.load(Ordering::Relaxed);
        let bps = if elapsed > 0.0 { bytes as f64 / elapsed } else { 0.0 };
        let (speed, unit_str) = scale_speed_unit(bps);

        let failures = self.stats_mismatched.load(Ordering::Relaxed)
            + self.stats_missing_failed.load(Ordering::Relaxed)
            + self.stats_other_error.load(Ordering::Relaxed);

        safe_eprintln!(
            "{} OK, {} failed ({} mismatched, {} missing, {} other), {} skipped, {} ignored missing, \
             {} malformed lines, {} checked ({}), speed: {:.1} {}/s",
            self.stats_ok.load(Ordering::Relaxed),
            failures,
            self.stats_mismatched.load(Ordering::Relaxed),
            self.stats_missing_failed.load(Ordering::Relaxed),
            self.stats_other_error.load(Ordering::Relaxed),
            self.stats_skipped.load(Ordering::Relaxed),
            self.stats_missing_ignored.load(Ordering::Relaxed),
            malformed_lines,
            self.stats_ok.load(Ordering::Relaxed) + self.stats_mismatched.load(Ordering::Relaxed),
            indicatif::HumanBytes(bytes),
            speed,
            unit_str
        );
    }
}

fn main() -> ExitCode {
    let args = match Args::try_parse() {
        Ok(args) => args,
        Err(e) => {
            // clap exits with 2 by default, which would collide with our
            // "input changed" status, so translate it here
            let _ = e.print();
            let code = if e.use_stderr() { EXIT_FAILED } else { EXIT_OK };
            return ExitCode::from(u8::try_from(code).unwrap_or(1));
        }
    };

    let code = match run(args) {
        Ok(code) => code,
        Err(e) => {
            safe_eprintln!("rusha3: {}", e);
            EXIT_FAILED
        }
    };

    if let Err(e) = io::stdout().flush() {
        // Unless a write already reported this very failure, in which case one
        // message is enough
        if !STDOUT_BROKEN.load(Ordering::Relaxed) {
            safe_eprintln!("rusha3: cannot flush stdout: {}", e);
        }
        // Preserve EXIT_CHANGED precedence over EXIT_FAILED.
        let exit_code = if code == EXIT_CHANGED { EXIT_CHANGED } else { EXIT_FAILED };
        return ExitCode::from(u8::try_from(exit_code).unwrap_or(1));
    }
    ExitCode::from(u8::try_from(code).unwrap_or(1))
}

fn run(mut args: Args) -> BoxResult<i32> {
    STDOUT_BROKEN.store(false, Ordering::SeqCst);

    // If no files specified, default to reading from stdin ("-").
    // Duplicates are kept: use --avoid-duplicates to collapse them.
    if args.files.is_empty() {
        args.files.push("-".to_string());
    }

    // 1. Scan arguments and enforce single stdin
    let stdin_count = args.files.iter().filter(|p| *p == "-").count();
    if stdin_count > 1 {
        return Err("stdin (-) can only be specified once".into());
    }

    // 2. Configure Thread Pool
    if let Some(t) = args.threads.and_then(NonZeroUsize::new)
        && let Err(e) = rayon::ThreadPoolBuilder::new().num_threads(t.get()).build_global()
    {
        safe_eprintln!("rusha3: warning: could not configure {} threads: {}", t, e);
    }

    if args.ignore_symlinks && !SUPPORTS_NOFOLLOW {
        return Err(
            "--ignore-symlinks needs O_NOFOLLOW, which this platform does not provide".into()
        );
    }

    if args.directio && !SUPPORTS_DIRECTIO {
        safe_eprintln!(
            "rusha3: warning: --directio is not supported on this platform; using standard I/O"
        );
        args.directio = false;
    }

    let any_seed_arg = args.seed.is_some()
        || args.seed_base64.is_some()
        || args.seed_base32.is_some()
        || args.seed_hex.is_some();
    validate_check_options(args.check, args.ignore_missing, any_seed_arg, &args.cshake_function)?;
    validate_tag_options(args.tag, args.check, args.no_names, args.base32)?;

    if args.check {
        if args.size.is_some() {
            safe_eprintln!(
                "rusha3: warning: --size is ignored in --check mode (length comes from each recorded hash)"
            );
        }
        if args.base32 || args.no_names {
            safe_eprintln!("rusha3: warning: --base32/--no-names are ignored in --check mode");
        }
        if args.avoid_duplicates {
            safe_eprintln!("rusha3: warning: --avoid-duplicates is ignored in --check mode");
        }
        return run_check(args);
    }

    // O_DIRECT and mmap on the same fd produce undefined cache coherence
    // on Linux. Silently disable mmap when --directio is requested rather
    // than forcing the user to pass --no-mmap explicitly.
    let no_mmap = args.no_mmap || args.directio;

    // 4. Validate options before reading any seed file so unsupported
    // algorithms never touch the filesystem. An explicitly empty literal seed
    // is treated the same as no seed.
    let has_nonempty_seed_arg = [&args.seed, &args.seed_base64, &args.seed_base32, &args.seed_hex]
        .into_iter()
        .flatten()
        .any(|s| !s.is_empty());

    validate_options(
        args.algorithm,
        args.size,
        has_nonempty_seed_arg,
        &args.cshake_function,
        args.ignore_symlinks,
    )?;

    let seed = seed_bytes(&args)?;

    let spec = HashSpec {
        algorithm: args.algorithm,
        size: args.size.unwrap_or(DEFAULT_XOF_SIZE),
        seed: seed.as_deref(),
        function_name: args.cshake_function.as_bytes(),
    };

    // 5. Set up the optional progress display plus its size monitor thread
    let show_progress = args.progress && io::stderr().is_terminal();
    let progress = if show_progress {
        Some(Arc::new(Progress::new(&args.files, args.ignore_symlinks)))
    } else {
        None
    };
    let progress_ref = progress.as_deref();

    let stop_monitor = Arc::new(Mutex::new(false));
    let stop_condvar = Arc::new(Condvar::new());
    let mut monitor =
        progress.as_ref().map(|p| spawn_restat_monitor(p, &stop_monitor, &stop_condvar));

    // 6. Hash everything, printing each result as early as the ordering allows
    let registry = DupRegistry::default();
    let budget = MmapBudget::new(!no_mmap);
    let tag = if args.tag { Some(args.algorithm.tag_name()) } else { None };
    let emitter = Emitter::new(!args.unordered, args.base32, !args.no_names, tag);
    let runner = Runner {
        spec,
        progress: progress_ref,
        registry: &registry,
        budget: &budget,
        avoid_duplicates: args.avoid_duplicates,
        ignore_symlinks: args.ignore_symlinks,
        directio: args.directio,
        stats: args.stats,
    };

    let start_time = std::time::Instant::now();
    args.files.par_iter().enumerate().for_each(|(index, path)| {
        let outcome =
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| runner.run_one(index, path)))
                .unwrap_or_else(|e| {
                    let msg = if let Some(s) = e.downcast_ref::<&str>() {
                        (*s).to_string()
                    } else if let Some(s) = e.downcast_ref::<String>() {
                        s.clone()
                    } else {
                        "unknown panic".to_string()
                    };
                    // run_one died before it could settle this input's progress
                    // share; settle it here (finish_file is idempotent) so the
                    // total and the "left" counter stay honest
                    if let Some(p) = progress_ref {
                        p.finish_file(index, 0);
                    }
                    Outcome::Failed(format!("worker panicked: {}", msg))
                });
        emitter.submit(index, path, outcome, progress_ref);
    });

    shutdown_progress(&stop_monitor, &stop_condvar, &mut monitor, progress_ref);

    if args.stats {
        emitter.print_stats(start_time);
    }

    // A file that changed between two visits outranks a plain failure
    Ok(if registry.changed() {
        EXIT_CHANGED
    } else if emitter.failed() {
        EXIT_FAILED
    } else {
        EXIT_OK
    })
}

/// Implements `--check`: reads the named checksum file(s) (or stdin), parses
/// each line, then re-hashes every referenced file in parallel and compares
/// the digest to the recorded one.
fn run_check(args: Args) -> BoxResult<i32> {
    // Default algorithm used for GNU-format lines that lack an explicit
    // algorithm tag (i.e. all of them -- the BSD/`--tag` form is the only way
    // to carry the algorithm in the line itself).
    let default_algo = args.algorithm;

    // Read all checksum lines into memory first. Memory use is at most the
    // size of the checksum file(s), so there is no need for a streaming
    // pipeline: we need to know every referenced path up front anyway to
    // build the progress bar's total.
    let mut items: Vec<ParsedChecksum> = Vec::new();
    let mut malformed_lines: usize = 0;
    let mut had_empty_checkfile = false;
    let mut raw_line: Vec<u8> = Vec::new();

    for arg in &args.files {
        let mut reader: Box<dyn io::BufRead> = if arg == "-" {
            Box::new(io::stdin().lock())
        } else {
            let f = fs::File::open(arg)
                .map_err(|e| format!("cannot open checksum file '{}': {}", arg, e))?;
            Box::new(io::BufReader::new(f))
        };

        let mut line_num: usize = 0;
        let mut file_valid_lines: usize = 0;

        loop {
            raw_line.clear();
            let bytes_read = reader
                .read_until(b'\n', &mut raw_line)
                .map_err(|e| format!("error reading checksum file '{}': {}", arg, e))?;
            if bytes_read == 0 {
                break;
            }
            line_num += 1;

            let parsed = match std::str::from_utf8(&raw_line) {
                Ok(s) => parse_checksum_line(s, default_algo),
                Err(_) => {
                    let trimmed = raw_line
                        .strip_suffix(b"\r\n")
                        .or_else(|| raw_line.strip_suffix(b"\n"))
                        .unwrap_or(&raw_line)
                        .trim_ascii_start();
                    if trimmed.is_empty() || trimmed.starts_with(b"#") {
                        ParseResult::Skip
                    } else {
                        ParseResult::Malformed
                    }
                }
            };

            match parsed {
                ParseResult::Ok(cm) => {
                    file_valid_lines += 1;
                    items.push(cm);
                }
                ParseResult::Skip => {}
                ParseResult::Malformed => {
                    malformed_lines += 1;
                    safe_eprintln!(
                        "rusha3: {}: malformed checksum line (line {}): {}",
                        arg,
                        line_num,
                        format_malformed_preview(&raw_line)
                    );
                }
            }
        }

        if file_valid_lines == 0 {
            had_empty_checkfile = true;
            safe_eprintln!("rusha3: {}: no properly formatted checksum lines found", arg);
        }
    }

    if malformed_lines > 0 {
        safe_eprintln!("rusha3: WARNING: {} line(s) are improperly formatted", malformed_lines);
    }

    // Progress bar: only paths from parsed lines contribute.
    let show_progress = args.progress && !items.is_empty() && io::stderr().is_terminal();
    let progress = if show_progress {
        let progress_paths: Vec<&str> = items.iter().map(|i| i.path.as_str()).collect();
        Some(Arc::new(Progress::new(&progress_paths, args.ignore_symlinks)))
    } else {
        None
    };
    let progress_ref = progress.as_deref();

    let stop_monitor = Arc::new(Mutex::new(false));
    let stop_condvar = Arc::new(Condvar::new());
    let mut monitor =
        progress.as_ref().map(|p| spawn_restat_monitor(p, &stop_monitor, &stop_condvar));

    let no_mmap = args.no_mmap || args.directio;
    let budget = MmapBudget::new(!no_mmap);
    let runner = CheckRunner {
        ignore_symlinks: args.ignore_symlinks,
        progress: progress_ref,
        budget: &budget,
        directio: args.directio,
        stats: args.stats,
    };

    let emitter = CheckEmitter::new(!args.unordered, args.ignore_missing);

    let start_time = std::time::Instant::now();
    items.par_iter().enumerate().for_each(|(index, cm)| {
        let outcome =
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| runner.run(index, cm)))
                .unwrap_or_else(|e| {
                    let msg = if let Some(s) = e.downcast_ref::<&str>() {
                        (*s).to_string()
                    } else if let Some(s) = e.downcast_ref::<String>() {
                        s.clone()
                    } else {
                        "unknown panic".to_string()
                    };
                    if let Some(p) = progress_ref {
                        p.finish_file(index, 0);
                    }
                    CheckOutcome::OtherError(format!("worker panicked: {}", msg))
                });
        emitter.submit(index, &cm.path, outcome, progress_ref);
    });

    shutdown_progress(&stop_monitor, &stop_condvar, &mut monitor, progress_ref);

    if args.stats {
        emitter.print_stats(start_time, malformed_lines);
    }

    // Print a final summary warning if any failed, mirroring coreutils.
    let failures = emitter.stats_mismatched.load(Ordering::Relaxed)
        + emitter.stats_missing_failed.load(Ordering::Relaxed)
        + emitter.stats_other_error.load(Ordering::Relaxed);
    if failures > 0 {
        safe_eprintln!(
            "rusha3: WARNING: {} computed checksum(s) did NOT match or could not be read",
            failures
        );
    }

    Ok(if emitter.failed() || malformed_lines > 0 || had_empty_checkfile {
        EXIT_FAILED
    } else {
        EXIT_OK
    })
}
