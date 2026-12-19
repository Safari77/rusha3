//! Unit tests for the hashing core.
//!
//! The SHA3 and SHAKE expectations are the NIST FIPS 202 values (identical to
//! what Python's hashlib produces). The cSHAKE expectations are the four samples
//! from NIST SP 800-185 appendix A, plus a couple of vectors generated from an
//! independent Keccak reference implementation for the cases SP 800-185 does not
//! cover (non-empty function name).

#![allow(clippy::expect_used, clippy::unwrap_used, clippy::indexing_slicing, clippy::panic)]
use std::io::Cursor;

use super::*;

/// 200 bytes 0x00..=0xC7, the input used by SP 800-185 samples 2 and 4.
fn x200() -> Vec<u8> {
    (0u8..=0xC7).collect()
}

/// Convenience wrapper: hash a slice with the given settings and return hex.
fn hex_of(
    algorithm: Algorithm,
    size: usize,
    seed: Option<&[u8]>,
    function_name: &[u8],
    data: &[u8],
) -> String {
    let spec = HashSpec { algorithm, size, seed, function_name };
    let digest =
        hash_input(DataSource::Slice(data), &spec, None).expect("hashing a slice cannot fail");
    base16ct::lower::encode_string(&digest)
}

/// Same, but pushed through the streaming path instead of the slice path.
fn hex_of_streamed(
    algorithm: Algorithm,
    size: usize,
    seed: Option<&[u8]>,
    function_name: &[u8],
    data: &[u8],
) -> String {
    let spec = HashSpec { algorithm, size, seed, function_name };
    let mut reader = Cursor::new(data);
    let digest = hash_input(DataSource::Reader(&mut reader), &spec, None)
        .expect("hashing a cursor cannot fail");
    base16ct::lower::encode_string(&digest)
}

fn fixed(algorithm: Algorithm, data: &[u8]) -> String {
    hex_of(algorithm, 0, None, b"", data)
}

fn xof(algorithm: Algorithm, size: usize, data: &[u8]) -> String {
    hex_of(algorithm, size, None, b"", data)
}

// ---------------------------------------------------------------- SHA3 (FIPS 202)

#[test]
fn sha3_256_vectors() {
    assert_eq!(
        fixed(Algorithm::Sha3_256, b""),
        "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a"
    );
    assert_eq!(
        fixed(Algorithm::Sha3_256, b"abc"),
        "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532"
    );
    assert_eq!(
        fixed(Algorithm::Sha3_256, &x200()),
        "5f728f63bf5ee48c77f453c0490398fa645b8d4c4e56be9a41cfec344d6ca899"
    );
}

#[test]
fn sha3_384_vectors() {
    assert_eq!(
        fixed(Algorithm::Sha3_384, b""),
        "0c63a75b845e4f7d01107d852e4c2485c51a50aaaa94fc61995e71bbee983a2ac3713831264adb47fb6bd1e058d5f004"
    );
    assert_eq!(
        fixed(Algorithm::Sha3_384, b"abc"),
        "ec01498288516fc926459f58e2c6ad8df9b473cb0fc08c2596da7cf0e49be4b298d88cea927ac7f539f1edf228376d25"
    );
    assert_eq!(
        fixed(Algorithm::Sha3_384, &x200()),
        "b13febb1b3c54a7c6b69367f693a1d1f3145709b6ddef23ff15874133ea1fb9cfa48ee7ff4ec9aa987dea641e33ccdf7"
    );
}

#[test]
fn sha3_512_vectors() {
    assert_eq!(
        fixed(Algorithm::Sha3_512, b""),
        "a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a615b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26"
    );
    assert_eq!(
        fixed(Algorithm::Sha3_512, b"abc"),
        "b751850b1a57168a5693cd924b6b096e08f621827444f70d884f5d0240d2712e10e116e9192af3c91a7ec57647e3934057340b4cf408d5a56592f8274eec53f0"
    );
    assert_eq!(
        fixed(Algorithm::Sha3_512, &x200()),
        "ea5d05f19348dd589793354793a15f37a73b4c0bb4e750b9a00757dfce2f8b65a64191bb9b137de00feef6474cfd47abf7880efbc51614a5715df12cfe0caee3"
    );
}

// ---------------------------------------------------------------- SHAKE (FIPS 202)

#[test]
fn shake128_vectors() {
    assert_eq!(
        xof(Algorithm::Shake128, 32, b""),
        "7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef26"
    );
    assert_eq!(
        xof(Algorithm::Shake128, 32, b"abc"),
        "5881092dd818bf5cf8a3ddb793fbcba74097d5c526a6d35f97b83351940f2cc8"
    );
    assert_eq!(xof(Algorithm::Shake128, 16, &x200()), "0c4234ca1e31801ae606f8b8d8e0665c");
}

#[test]
fn shake256_vectors() {
    assert_eq!(
        xof(Algorithm::Shake256, 32, b""),
        "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f"
    );
    assert_eq!(
        xof(Algorithm::Shake256, 64, b"abc"),
        "483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739d5a15bef186a5386c75744c0527e1faa9f8726e462a12a4feb06bd8801e751e4"
    );
    assert_eq!(xof(Algorithm::Shake256, 16, &x200()), "4ee1ca03272b05d3bfb1e1c79a967f82");
}

/// A longer squeeze must be a prefix-extension of a shorter one.
#[test]
fn shake_output_is_prefix_stable() {
    let short = xof(Algorithm::Shake128, 32, b"abc");
    let long = xof(Algorithm::Shake128, 64, b"abc");
    assert!(long.starts_with(&short));
}

// ---------------------------------------------------------------- cSHAKE (SP 800-185)

#[test]
fn cshake128_nist_samples() {
    let sig: &[u8] = b"Email Signature";
    // Sample #1: X = 00 01 02 03, L = 256, N = "", S = "Email Signature"
    assert_eq!(
        hex_of(Algorithm::CShake128, 32, Some(sig), b"", &[0, 1, 2, 3]),
        "c1c36925b6409a04f1b504fcbca9d82b4017277cb5ed2b2065fc1d3814d5aaf5"
    );
    // Sample #2: X = 200 bytes, L = 256, N = "", S = "Email Signature"
    assert_eq!(
        hex_of(Algorithm::CShake128, 32, Some(sig), b"", &x200()),
        "c5221d50e4f822d96a2e8881a961420f294b7b24fe3d2094baed2c6524cc166b"
    );
}

#[test]
fn cshake256_nist_samples() {
    let sig: &[u8] = b"Email Signature";
    // Sample #3: X = 00 01 02 03, L = 512, N = "", S = "Email Signature"
    assert_eq!(
        hex_of(Algorithm::CShake256, 64, Some(sig), b"", &[0, 1, 2, 3]),
        "d008828e2b80ac9d2218ffee1d070c48b8e4c87bff32c9699d5b6896eee0edd164020e2be0560858d9c00c037e34a96937c561a74c412bb4c746469527281c8c"
    );
    // Sample #4: X = 200 bytes, L = 512, N = "", S = "Email Signature"
    assert_eq!(
        hex_of(Algorithm::CShake256, 64, Some(sig), b"", &x200()),
        "07dc27b11e51fbac75bc7b3c1d983e8b4b85fb1defaf218912ac86430273091727f42b17ed1df63e8ec118f04b23633c1dfb1574c8fb55cb45da8e25afb092bb"
    );
}

/// SP 800-185 2.3.3: cSHAKE(X, L, "", "") is exactly SHAKE(X, L).
#[test]
fn cshake_without_customization_equals_shake() {
    let long = x200();
    for input in [b"".as_slice(), b"abc".as_slice(), long.as_slice()] {
        assert_eq!(
            hex_of(Algorithm::CShake128, 32, None, b"", input),
            xof(Algorithm::Shake128, 32, input),
        );
        assert_eq!(
            // An explicitly empty seed must behave like no seed at all
            hex_of(Algorithm::CShake256, 32, Some(b""), b"", input),
            xof(Algorithm::Shake256, 32, input),
        );
    }
}

/// Non-empty function name N, generated from an independent Keccak reference.
#[test]
fn cshake_with_function_name() {
    assert_eq!(
        hex_of(Algorithm::CShake128, 32, Some(b"Custom"), b"Function", b"abc"),
        "a02cf9ec4a5aed48184229ef8591f39b58175ff6779cf6de0348a27dfe9c5786"
    );
    assert_eq!(
        hex_of(Algorithm::CShake256, 32, Some(b"Custom"), b"Function", b"abc"),
        "c8b27795b0c75d088e219c736b8d0883c4964aedca547f3f794573f4528fc33e"
    );
}

/// Any difference in N or S must produce an unrelated output.
#[test]
fn cshake_is_domain_separated() {
    let plain = xof(Algorithm::CShake128, 32, b"abc");
    let with_s = hex_of(Algorithm::CShake128, 32, Some(b"x"), b"", b"abc");
    let with_n = hex_of(Algorithm::CShake128, 32, None, b"x", b"abc");
    let swapped = hex_of(Algorithm::CShake128, 32, Some(b"a"), b"b", b"abc");
    let other = hex_of(Algorithm::CShake128, 32, Some(b"b"), b"a", b"abc");

    assert_ne!(plain, with_s);
    assert_ne!(plain, with_n);
    assert_ne!(with_s, with_n);
    assert_ne!(swapped, other);
}

// ---------------------------------------------------------------- KangarooTwelve

/// RFC 9861 test vectors for KT128 and KT256, plus prefix-stability and
/// customization separation checks.
#[test]
fn k12_vectors_and_properties() {
    let empty_kt128 = xof(Algorithm::Kt128, 32, b"");
    assert_eq!(empty_kt128, "1ac2d450fc3b4205d19da7bfca1b37513c0803577ac7167f06fe2ce1f0ef39e5");
    let abc_kt128 = xof(Algorithm::Kt128, 32, b"abc");
    assert_ne!(empty_kt128, abc_kt128);

    // KangarooTwelve output must be prefix-stable across lengths
    let long_kt128 = xof(Algorithm::Kt128, 64, b"abc");
    assert!(long_kt128.starts_with(&abc_kt128));

    let empty_kt256 = xof(Algorithm::Kt256, 32, b"");
    assert_eq!(empty_kt256, "b23d2e9cea9f4904e02bec06817fc10ce38ce8e93ef4c89e6537076af8646404");
    let abc_kt256 = xof(Algorithm::Kt256, 32, b"abc");
    assert_ne!(empty_kt256, abc_kt256);
    assert_ne!(abc_kt128, abc_kt256);

    // Customization separates digests in K12
    let keyed_kt128 = hex_of(Algorithm::Kt128, 32, Some(b"custom_seed"), b"", b"abc");
    assert_ne!(abc_kt128, keyed_kt128);
    let keyed_kt256 = hex_of(Algorithm::Kt256, 32, Some(b"custom_seed"), b"", b"abc");
    assert_ne!(abc_kt256, keyed_kt256);
}

/// SHAKE ignores customization seeds at the hasher layer and rejects them in
/// option validation; domain separation belongs to cSHAKE.
#[test]
fn shake_ignores_seed_in_hash_input() {
    assert_eq!(
        hex_of(Algorithm::Shake128, 32, Some(b"salt"), b"", b"abc"),
        xof(Algorithm::Shake128, 32, b"abc")
    );
    assert_eq!(
        hex_of(Algorithm::Shake256, 32, Some(b"salt"), b"", b"abc"),
        xof(Algorithm::Shake256, 32, b"abc")
    );
    assert_ne!(
        hex_of(Algorithm::Shake128, 32, Some(b"salt"), b"", b"abc"),
        hex_of(Algorithm::CShake128, 32, Some(b"salt"), b"", b"abc")
    );
    assert!(validate_options(Algorithm::Shake128, None, true, "", false).is_err());
    assert!(validate_options(Algorithm::Shake256, None, true, "", false).is_err());
}

// ---------------------------------------------------------------- plumbing

/// Streaming a file must produce the same digest as hashing a mapping of it.
#[test]
fn streaming_matches_slice() {
    let data = x200();
    for algorithm in [
        Algorithm::Sha3_256,
        Algorithm::Sha3_384,
        Algorithm::Sha3_512,
        Algorithm::Shake128,
        Algorithm::Shake256,
        Algorithm::CShake128,
        Algorithm::CShake256,
        Algorithm::Kt128,
        Algorithm::Kt256,
    ] {
        let seed: Option<&[u8]> = if algorithm.is_xof() { Some(b"seed") } else { None };
        assert_eq!(
            hex_of(algorithm, 32, seed, b"", &data),
            hex_of_streamed(algorithm, 32, seed, b"", &data),
            "{} disagrees between slice and reader",
            algorithm.name()
        );
    }
}

/// Progress reporting splits a mapping into PROGRESS_CHUNK sized pieces; that
/// must not be observable in the digest. The input deliberately crosses the
/// chunk boundary.
#[allow(clippy::cast_possible_truncation)]
#[test]
fn progress_chunking_does_not_change_digest() {
    // Deterministic pseudo random filler, no dev-dependency needed
    let mut data = vec![0u8; PROGRESS_CHUNK + 4321];
    let mut state: u64 = 0x2545_F491_4F6C_DD1D;
    for byte in data.iter_mut() {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        *byte = (state >> 33) as u8;
    }

    let spec =
        HashSpec { algorithm: Algorithm::Shake128, size: 32, seed: None, function_name: b"" };

    let plain = hash_input(DataSource::Slice(&data), &spec, None).unwrap();

    let counted = Cell::new(0u64);
    let reporter = |n: u64| counted.set(counted.get() + n);
    let chunked =
        hash_input(DataSource::Slice(&data), &spec, Some(&reporter as &dyn Fn(u64))).unwrap();

    assert_eq!(plain, chunked);
    assert_eq!(counted.get(), data.len() as u64, "progress must count every byte");
}

/// A reader that dribbles one byte at a time and raises EINTR once, to prove
/// pump_reader retries instead of giving up.
struct StutteringReader<'a> {
    data: &'a [u8],
    pos: usize,
    interrupt_at: usize,
    interrupted: bool,
}

impl Read for StutteringReader<'_> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        if self.pos == self.interrupt_at && !self.interrupted {
            self.interrupted = true;
            return Err(io::Error::from(io::ErrorKind::Interrupted));
        }
        if self.pos >= self.data.len() || buf.is_empty() {
            return Ok(0);
        }
        buf[0] = self.data[self.pos];
        self.pos += 1;
        Ok(1)
    }
}

#[test]
fn pump_reader_survives_interrupts_and_short_reads() {
    let data = x200();
    let mut reader = StutteringReader { data: &data, pos: 0, interrupt_at: 7, interrupted: false };
    let spec = HashSpec { algorithm: Algorithm::Sha3_256, size: 0, seed: None, function_name: b"" };
    let digest = hash_input(DataSource::Reader(&mut reader), &spec, None).unwrap();
    assert_eq!(
        base16ct::lower::encode_string(&digest),
        "5f728f63bf5ee48c77f453c0490398fa645b8d4c4e56be9a41cfec344d6ca899"
    );
    assert!(reader.interrupted, "the test reader never raised EINTR");
}

#[test]
fn a_real_read_error_still_fails() {
    struct Broken;
    impl Read for Broken {
        fn read(&mut self, _buf: &mut [u8]) -> io::Result<usize> {
            Err(io::Error::from(io::ErrorKind::PermissionDenied))
        }
    }
    let spec = HashSpec { algorithm: Algorithm::Sha3_256, size: 0, seed: None, function_name: b"" };
    let mut reader = Broken;
    assert!(hash_input(DataSource::Reader(&mut reader), &spec, None).is_err());
}

// ---------------------------------------------------------------- encoding

#[test]
fn digest_encoding() {
    let digest = [0xde, 0xad, 0xbe, 0xefu8];
    assert_eq!(encode_digest(&digest, false).unwrap(), "deadbeef");
    // base32ct's unpadded RFC 4648 alphabet is lower case already
    assert_eq!(encode_digest(&digest, true).unwrap(), "32w353y");

    let spec = HashSpec { algorithm: Algorithm::Sha3_256, size: 0, seed: None, function_name: b"" };
    let abc = hash_input(DataSource::Slice(b"abc"), &spec, None).unwrap();
    assert_eq!(
        encode_digest(&abc, true).unwrap(),
        "hkmf3j2p4is3ebc4c4wwxu4qxwcv6cdoh2ovew2gx7rekekdcuza"
    );
}

// ---------------------------------------------------------------- options

#[test]
fn option_validation() {
    // --size is meaningless for the fixed size hashes
    assert!(validate_options(Algorithm::Sha3_256, None, false, "", false).is_ok());
    assert!(validate_options(Algorithm::Sha3_256, Some(32), false, "", false).is_err());
    // seeds are rejected for the fixed size hashes
    assert!(validate_options(Algorithm::Sha3_512, None, true, "", false).is_err());
    assert!(validate_options(Algorithm::Shake128, Some(64), true, "", false).is_err());
    assert!(validate_options(Algorithm::Shake128, Some(0), false, "", false).is_err());
    assert!(validate_options(Algorithm::CShake256, Some(0), false, "", false).is_err());
    // seeds are accepted for cSHAKE and KangarooTwelve
    assert!(validate_options(Algorithm::CShake128, None, true, "", false).is_ok());
    assert!(validate_options(Algorithm::CShake256, None, true, "", false).is_ok());
    assert!(validate_options(Algorithm::Kt128, None, true, "", false).is_ok());
    assert!(validate_options(Algorithm::Kt256, None, true, "", false).is_ok());
    // the function name belongs to cSHAKE only
    assert!(validate_options(Algorithm::CShake128, None, true, "Fn", false).is_ok());
    assert!(validate_options(Algorithm::Shake128, None, true, "Fn", false).is_err());
    assert!(validate_options(Algorithm::Sha3_256, None, false, "Fn", false).is_err());
    assert!(validate_options(Algorithm::Kt128, None, true, "Fn", false).is_err());
}

/// --ignore-symlinks must be accepted exactly where O_NOFOLLOW exists, and
/// rejected (so the program can exit 1) everywhere else.
#[test]
fn ignore_symlinks_matches_platform_support() {
    let accepted = validate_options(Algorithm::Sha3_256, None, false, "", true).is_ok();
    assert_eq!(accepted, SUPPORTS_NOFOLLOW);
    assert_eq!(SUPPORTS_NOFOLLOW, cfg!(unix));
}

#[test]
fn output_line_formatting() {
    assert_eq!(format_line("abc123", "file.bin", true, None), "abc123  file.bin");
    assert_eq!(format_line("abc123", "file.bin", false, None), "abc123");
    // A name with spaces is still a single trailing field
    assert_eq!(format_line("abc123", "two words.bin", true, None), "abc123  two words.bin");
}

#[test]
fn tag_line_formatting() {
    assert_eq!(
        format_line("a7ffc6", "file.bin", true, Some("SHA3-256")),
        "SHA3-256 (file.bin) = a7ffc6"
    );
    assert_eq!(
        format_line("a7ffc6", "file\nname.bin", true, Some("SHA3-256")),
        "\\SHA3-256 (file\\nname.bin) = a7ffc6"
    );
    assert_eq!(format_line("a7ffc6", "file.bin", false, Some("SHA3-256")), "a7ffc6");
}

#[test]
fn algorithm_classification() {
    assert!(!Algorithm::Sha3_256.is_xof());
    assert!(Algorithm::Shake256.is_xof());
    assert!(Algorithm::CShake128.is_xof());
    assert!(Algorithm::CShake128.is_cshake());
    assert!(!Algorithm::Shake128.is_cshake());
    assert!(Algorithm::Kt128.is_xof());
    assert!(Algorithm::Kt256.is_xof());
    assert!(Algorithm::Kt128.is_k12());
    assert!(Algorithm::Kt256.is_k12());
    assert!(!Algorithm::Kt128.is_cshake());
}

#[test]
fn algo_from_name_parsing() {
    assert_eq!(algo_from_name("sha3-256"), Some(Algorithm::Sha3_256));
    assert_eq!(algo_from_name("SHA3_256"), Some(Algorithm::Sha3_256));
    assert_eq!(algo_from_name("sha3256"), Some(Algorithm::Sha3_256));
    assert_eq!(algo_from_name("sha3-384"), Some(Algorithm::Sha3_384));
    assert_eq!(algo_from_name("sha3-512"), Some(Algorithm::Sha3_512));
    assert_eq!(algo_from_name("shake128"), Some(Algorithm::Shake128));
    assert_eq!(algo_from_name("shake-128"), Some(Algorithm::Shake128));
    assert_eq!(algo_from_name("shake_128"), Some(Algorithm::Shake128));
    assert_eq!(algo_from_name("SHAKE256"), Some(Algorithm::Shake256));
    assert_eq!(algo_from_name("shake_256"), Some(Algorithm::Shake256));
    assert_eq!(algo_from_name("cshake128"), Some(Algorithm::CShake128));
    assert_eq!(algo_from_name("cshake_128"), Some(Algorithm::CShake128));
    assert_eq!(algo_from_name("cshake256"), Some(Algorithm::CShake256));
    assert_eq!(algo_from_name("cshake_256"), Some(Algorithm::CShake256));
    assert_eq!(algo_from_name("kt128"), Some(Algorithm::Kt128));
    assert_eq!(algo_from_name("kt-128"), Some(Algorithm::Kt128));
    assert_eq!(algo_from_name("kt_128"), Some(Algorithm::Kt128));
    assert_eq!(algo_from_name("KT256"), Some(Algorithm::Kt256));
    assert_eq!(algo_from_name("kt-256"), Some(Algorithm::Kt256));
    assert_eq!(algo_from_name("kt_256"), Some(Algorithm::Kt256));
    assert_eq!(algo_from_name("unknown-algo"), None);
    assert_eq!(algo_from_name("md5"), None);
}

// ---------------------------------------------------------------- seed sources

/// Private per-test directory removed on drop, even when an assertion panics.
struct ScratchDir {
    path: std::path::PathBuf,
}

impl ScratchDir {
    fn new(tag: &str) -> Self {
        static NEXT_ID: AtomicUsize = AtomicUsize::new(0);
        let base = std::env::temp_dir();
        let pid = std::process::id();
        loop {
            let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
            let path = base.join(format!("rusha3-test-{}-{}-{}", pid, tag, seq));
            match fs::create_dir(&path) {
                Ok(()) => return Self { path },
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => panic!("cannot create scratch directory {}: {}", path.display(), e),
            }
        }
    }

    fn write(&self, name: &str, contents: &[u8]) -> std::path::PathBuf {
        let path = self.path.join(name);
        fs::write(&path, contents).expect("cannot write scratch file");
        path
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

#[test]
fn seed_from_literal() {
    assert_eq!(resolve_seed_arg("hunter2").unwrap(), b"hunter2");
    assert_eq!(resolve_seed_arg("").unwrap(), b"");
}

#[test]
fn seed_from_first_line_of_file() {
    let dir = ScratchDir::new("firstline");
    let path = dir.write("seed.txt", b"secret\nsecond line\n");
    let seed = resolve_seed_arg(&format!("file:{}", path.display())).unwrap();
    assert_eq!(seed, b"secret", "file: must stop at the first line feed");

    // Strip only a single CRLF/LF terminator so a literal trailing '\r' survives.
    let cr_path = dir.write("seed-cr.txt", b"secret\r\r\n");
    let cr_seed = resolve_seed_arg(&format!("file:{}", cr_path.display())).unwrap();
    assert_eq!(cr_seed, b"secret\r");
}

#[test]
fn seed_from_whole_binary_file() {
    // Deliberately not valid UTF-8, and full of line feeds
    let contents = [0x00u8, 0xff, b'\n', 0x80, b'\r', b'\n', 0xfe];
    let dir = ScratchDir::new("binary");
    let path = dir.write("seed.bin", &contents);
    let seed = resolve_seed_arg(&format!("binaryfile:{}", path.display())).unwrap();
    assert_eq!(seed, contents, "binaryfile: must read the file verbatim");
}

#[test]
fn empty_and_invalid_utf8_seed_files_are_rejected() {
    let dir = ScratchDir::new("empty");
    let path = dir.write("empty.bin", b"");
    let via_line = resolve_seed_arg(&format!("file:{}", path.display()));
    let via_binary = resolve_seed_arg(&format!("binaryfile:{}", path.display()));
    assert!(via_line.is_err());
    assert!(via_binary.is_err());

    let bad_utf8 = dir.write("bad.txt", &[0xff, 0xfe, b'\n']);
    let err = resolve_seed_arg(&format!("file:{}", bad_utf8.display())).unwrap_err().to_string();
    assert!(err.contains("seed file"), "read_line errors must keep file context: {}", err);
}

// ---------------------------------------------------------------- --seed-base32 and formats

#[test]
fn seed_base32_decoding() {
    // RFC 4648 test vector: "foobar" in Base32 unpadded is "mzxw6ytboi"
    let args = Args::try_parse_from(["rusha3", "--seed-base32", "mzxw6ytboi"]).unwrap();
    assert_eq!(seed_bytes(&args).unwrap(), Some(b"foobar".to_vec()));

    // Uppercase is supported
    let args_upper = Args::try_parse_from(["rusha3", "--seed-base32", "MZXW6YTBOI"]).unwrap();
    assert_eq!(seed_bytes(&args_upper).unwrap(), Some(b"foobar".to_vec()));

    // Trailing padding '=' is tolerated
    let args_padded =
        Args::try_parse_from(["rusha3", "--seed-base32", "MZXW6YTBOI======"]).unwrap();
    assert_eq!(seed_bytes(&args_padded).unwrap(), Some(b"foobar".to_vec()));

    // ASCII whitespace is stripped
    let args_ws = Args::try_parse_from(["rusha3", "--seed-base32", "  mzxw6ytboi \n\t "]).unwrap();
    assert_eq!(seed_bytes(&args_ws).unwrap(), Some(b"foobar".to_vec()));

    // Empty string maps to None (equivalent to no customization)
    let args_empty = Args::try_parse_from(["rusha3", "--seed-base32", ""]).unwrap();
    assert_eq!(seed_bytes(&args_empty).unwrap(), None);

    // Invalid base32 characters fail with an informative error
    let args_invalid = Args::try_parse_from(["rusha3", "--seed-base32", "not-base32-99!"]).unwrap();
    assert!(seed_bytes(&args_invalid).is_err());
}

#[test]
fn seed_base32_file_sources() {
    let encoded = Base32Unpadded::encode_string(b"confidential-seed");
    let dir = ScratchDir::new("b32");

    // 'file:' prefix
    let file_path = dir.write("seed.txt", format!("{}\nsecond line", encoded).as_bytes());
    let args_file =
        Args::try_parse_from(["rusha3", "--seed-base32", &format!("file:{}", file_path.display())])
            .unwrap();
    assert_eq!(seed_bytes(&args_file).unwrap(), Some(b"confidential-seed".to_vec()));

    // 'binaryfile:' prefix
    let bin_path = dir.write("seed.bin", encoded.as_bytes());
    let args_bin = Args::try_parse_from([
        "rusha3",
        "--seed-base32",
        &format!("binaryfile:{}", bin_path.display()),
    ])
    .unwrap();
    assert_eq!(seed_bytes(&args_bin).unwrap(), Some(b"confidential-seed".to_vec()));
}

#[test]
fn seed_hex_and_base32_edge_cases() {
    // Internal ASCII whitespace is ignored in --seed-hex.
    let args_hex_ws = Args::try_parse_from(["rusha3", "--seed-hex", "0x de ad\nbe ef"]).unwrap();
    assert_eq!(seed_bytes(&args_hex_ws).unwrap(), Some(vec![0xde, 0xad, 0xbe, 0xef]));

    // Bare 0x / 0X prefixes are rejected.
    for bare in ["0x", "0X", "  0x \n"] {
        let args = Args::try_parse_from(["rusha3", "--seed-hex", bare]).unwrap();
        assert!(seed_bytes(&args).is_err(), "expected error for --seed-hex {:?}", bare);
    }

    // Invalid RFC 4648 base32 padding is rejected.
    for bad in ["MZXW6YTBOI=", "MZXW6YTBOI=========", "===", "========"] {
        let args = Args::try_parse_from(["rusha3", "--seed-base32", bad]).unwrap();
        assert!(seed_bytes(&args).is_err(), "expected error for --seed-base32 {:?}", bad);
    }

    // Unsupported algorithms reject non-empty seed file args before touching disk.
    let args_sha3_file =
        Args::try_parse_from(["rusha3", "-a", "sha3-256", "--seed", "file:/nonexistent_seed_xyz"])
            .unwrap();
    let err = run(args_sha3_file).unwrap_err().to_string();
    assert!(err.contains("not supported for sha3-256"), "unexpected error: {}", err);
}

#[test]
fn seed_encodings_equivalence() {
    let raw = b"interchangeable-custom-seed";

    let raw_utf8 = std::str::from_utf8(raw).unwrap();
    let hex_val = base16ct::lower::encode_string(raw);
    let hex_with_prefix = format!("0x{}", hex_val);
    let b64_val = BASE64_STANDARD.encode(raw);
    let b32_val = Base32Unpadded::encode_string(raw);

    let args_raw = Args::try_parse_from(["rusha3", "--seed", raw_utf8]).unwrap();
    let args_hex = Args::try_parse_from(["rusha3", "--seed-hex", &hex_with_prefix]).unwrap();
    let args_b64 = Args::try_parse_from(["rusha3", "--seed-base64", &b64_val]).unwrap();
    let args_b32 = Args::try_parse_from(["rusha3", "--seed-base32", &b32_val]).unwrap();

    let bytes_raw = seed_bytes(&args_raw).unwrap();
    let bytes_hex = seed_bytes(&args_hex).unwrap();
    let bytes_b64 = seed_bytes(&args_b64).unwrap();
    let bytes_b32 = seed_bytes(&args_b32).unwrap();

    assert_eq!(bytes_raw, Some(raw.to_vec()));
    assert_eq!(bytes_raw, bytes_hex);
    assert_eq!(bytes_raw, bytes_b64);
    assert_eq!(bytes_raw, bytes_b32);

    // Hashing with any of these seed sources must produce the exact same cSHAKE / KT digest
    let message = b"sample payload to customize";
    let hash_via_raw = hex_of(Algorithm::CShake128, 32, bytes_raw.as_deref(), b"", message);
    let hash_via_b32 = hex_of(Algorithm::CShake128, 32, bytes_b32.as_deref(), b"", message);
    let kt_via_raw = hex_of(Algorithm::Kt128, 32, bytes_raw.as_deref(), b"", message);
    let kt_via_b32 = hex_of(Algorithm::Kt128, 32, bytes_b32.as_deref(), b"", message);

    assert_eq!(hash_via_raw, hash_via_b32);
    assert_eq!(kt_via_raw, kt_via_b32);
}

#[test]
fn seed_cli_group_mutual_exclusion() {
    // --seed-base32 cannot be combined with any other --seed* option
    assert!(
        Args::try_parse_from(["rusha3", "--seed", "plain", "--seed-base32", "mzxw6ytboi"]).is_err()
    );
    assert!(
        Args::try_parse_from(["rusha3", "--seed-hex", "666f", "--seed-base32", "mzxw6ytboi"])
            .is_err()
    );
    assert!(
        Args::try_parse_from(["rusha3", "--seed-base64", "Zm8=", "--seed-base32", "mzxw6ytboi"])
            .is_err()
    );
}

#[test]
fn seed_base32_option_validation_and_errors() {
    let err = validate_options(Algorithm::Sha3_256, None, true, "", false).unwrap_err();
    assert!(err.contains("--seed-base32"), "error message should list --seed-base32: {}", err);

    let check_err = validate_check_options(true, false, true, "").unwrap_err();
    assert!(
        check_err.contains("--seed-base32"),
        "--check error message should list --seed-base32: {}",
        check_err
    );
}

// ---------------------------------------------------------------- checksum files & verification
#[test]
fn path_escaping_roundtrip() {
    let plain = "ordinary/path/name.bin";
    let (escaped, text) = escape_path(plain);
    assert!(!escaped);
    assert_eq!(text, plain);
    assert_eq!(unescape_path(&text).as_deref(), Some(plain));

    let tricky = "spaced name\\with\\backslash\nand\nnewline\rand\rcr.dat";
    let (escaped, text) = escape_path(tricky);
    assert!(escaped);
    assert_eq!(text, "spaced name\\\\with\\\\backslash\\nand\\nnewline\\rand\\rcr.dat");
    assert_eq!(unescape_path(&text).as_deref(), Some(tricky));

    // Invalid escapes and trailing backslashes should now be rejected
    assert_eq!(unescape_path("trailing\\"), None);
    assert_eq!(unescape_path("bad\\xescape"), None);
    assert_eq!(unescape_path("nul\0byte"), None);
}

#[test]
fn checksum_line_parsing() {
    // BSD style
    let bsd =
        "SHA3-256 (test.txt) = a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a";
    match parse_checksum_line(bsd, Algorithm::Sha3_256) {
        ParseResult::Ok(cm) => {
            assert_eq!(cm.algo_name, "SHA3-256");
            assert_eq!(cm.path, "test.txt");
            assert_eq!(cm.hash, "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a");
        }
        _ => panic!("failed to parse valid BSD checksum line"),
    }

    // GNU style (two spaces)
    let gnu = "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a  test.txt";
    match parse_checksum_line(gnu, Algorithm::Sha3_256) {
        ParseResult::Ok(cm) => {
            assert_eq!(cm.algo_name, "sha3-256");
            assert_eq!(cm.path, "test.txt");
            assert_eq!(cm.hash, "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a");
        }
        _ => panic!("failed to parse valid GNU checksum line"),
    }

    // GNU style with binary marker (* )
    let gnu_bin = "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a *test.txt";
    assert!(matches!(parse_checksum_line(gnu_bin, Algorithm::Sha3_256), ParseResult::Ok(_)));

    // Escaped GNU line
    let gnu_esc =
        "\\a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a  file\\nname.txt";
    match parse_checksum_line(gnu_esc, Algorithm::Sha3_256) {
        ParseResult::Ok(cm) => assert_eq!(cm.path, "file\nname.txt"),
        _ => panic!("failed to parse escaped GNU line"),
    }

    // Comments and empty lines
    assert!(matches!(
        parse_checksum_line("# comments are ignored", Algorithm::Sha3_256),
        ParseResult::Skip
    ));
    assert!(matches!(parse_checksum_line("   \r\n", Algorithm::Sha3_256), ParseResult::Skip));

    // Malformed lines: invalid structure or incorrect digest lengths
    assert!(matches!(
        parse_checksum_line("malformed line", Algorithm::Sha3_256),
        ParseResult::Malformed
    ));
    assert!(matches!(
        parse_checksum_line("deadbeef  short.txt", Algorithm::Sha3_256),
        ParseResult::Malformed
    ));
}

#[test]
fn build_check_spec_resolution() {
    let cm_fixed = ParsedChecksum {
        algo_name: "sha3-256".to_string(),
        path: "test.txt".to_string(),
        hash: "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a".to_string(),
    };
    let spec = build_check_spec(&cm_fixed).unwrap();
    assert_eq!(spec.algorithm, Algorithm::Sha3_256);
    assert_eq!(spec.size, 0);

    // XOF digest size inferred from hash length (16 bytes = 32 hex digits)
    let cm_xof = ParsedChecksum {
        algo_name: "shake128".to_string(),
        path: "test.txt".to_string(),
        hash: "7f9c2ba4e88f827d616045507605853e".to_string(),
    };
    let spec_xof = build_check_spec(&cm_xof).unwrap();
    assert_eq!(spec_xof.algorithm, Algorithm::Shake128);
    assert_eq!(spec_xof.size, 16);

    let cm_unknown = ParsedChecksum {
        algo_name: "nonexistent".to_string(),
        path: "test.txt".to_string(),
        hash: "00".to_string(),
    };
    assert!(build_check_spec(&cm_unknown).is_err());
}

#[test]
fn check_and_tag_option_validation() {
    assert!(validate_check_options(true, true, false, "").is_ok());
    assert!(validate_check_options(false, true, false, "").is_err());
    assert!(validate_check_options(true, false, true, "").is_err());
    assert!(validate_check_options(true, false, false, "function").is_err());

    assert!(validate_tag_options(true, false, false, false).is_ok());
    assert!(validate_tag_options(true, true, false, false).is_err());
    assert!(validate_tag_options(true, false, true, false).is_err());
    assert!(validate_tag_options(true, false, false, true).is_err());
    assert!(validate_tag_options(false, false, true, true).is_ok());
}

// ---------------------------------------------------------------- file identity

#[test]
fn same_file_has_the_same_key() {
    let dir = ScratchDir::new("ident");
    let path_a = dir.write("a", b"contents");
    let path_b = dir.write("b", b"contents");

    let key = |p: &std::path::Path| {
        let file = fs::File::open(p).unwrap();
        file_key(&file, p)
    };

    let a1 = key(&path_a);
    let a2 = key(&path_a);
    let b1 = key(&path_b);

    assert!(a1.is_some(), "no file identity available on this platform");
    assert_eq!(a1, a2, "the same file must hash to the same key");
    assert_ne!(a1, b1, "different files must not collide");
}

#[test]
fn duplicate_registry_notices_changes() {
    let registry = DupRegistry::default();
    let first = FileStamp { size: 10, mtime: Some(SystemTime::UNIX_EPOCH) };
    let grown = FileStamp { size: 11, mtime: Some(SystemTime::UNIX_EPOCH) };

    assert!(matches!(registry.check(1, "file", first, true, true), Seen::First));
    assert!(matches!(
        registry.check(1, "file", first, true, true),
        Seen::Again { changed: false, .. }
    ));
    assert!(!registry.changed());

    assert!(matches!(
        registry.check(1, "file", grown, true, true),
        Seen::Again { changed: true, .. }
    ));
    assert!(registry.changed(), "a changed duplicate must be recorded");

    // Non-regular tracking (`track_change = false`) ignores size/mtime shifts
    // and omits storing the first path when `keep_path = false`.
    let non_regular = DupRegistry::default();
    assert!(matches!(non_regular.check(2, "first", first, false, false), Seen::First));
    assert!(matches!(
        non_regular.check(2, "second", grown, false, false),
        Seen::Again { changed: false, first_path } if first_path == "second"
    ));
    assert!(!non_regular.changed());
}

// ---------------------------------------------------------------- symlinks

#[cfg(unix)]
#[test]
fn nofollow_refuses_symlinks_only() {
    let dir = ScratchDir::new("symlink");
    let target = dir.write("target", b"contents");
    let link = dir.path.join("link");
    std::os::unix::fs::symlink(&target, &link).expect("cannot create symlink");

    let target_str = target.to_str().unwrap().to_string();
    let link_str = link.to_str().unwrap().to_string();

    let plain_target = open_input(&target_str, false, false).is_ok();
    let plain_link = open_input(&link_str, false, false).is_ok();
    let nofollow_target = open_input(&target_str, true, false).is_ok();
    let nofollow_link = open_input(&link_str, true, false).is_ok();
    let link_detected = is_symlink(&link_str);
    let target_detected = is_symlink(&target_str);

    assert!(plain_target, "the regular file must open normally");
    assert!(plain_link, "without the flag the link must be followed");
    assert!(nofollow_target, "O_NOFOLLOW must not affect regular files");
    assert!(!nofollow_link, "O_NOFOLLOW must refuse to open a symlink");
    assert!(link_detected, "the link must be recognized as a link");
    assert!(!target_detected, "the target is not a link");
}

// ---------------------------------------------------------------- mmap budget

#[test]
fn mmap_budget_accounts_and_releases() {
    let budget = MmapBudget { remaining: AtomicU64::new(1000), enabled: true };

    let big = budget.reserve(1001);
    assert!(big.is_none(), "over budget must fall back to streaming");

    {
        let _held = budget.reserve(600).expect("600 fits");
        assert!(budget.reserve(600).is_none(), "budget must not go negative");
        assert!(budget.reserve(400).is_some(), "the rest is still available");
    }
    // Dropping the reservations gives the budget back
    assert!(budget.reserve(1000).is_some());

    let disabled = MmapBudget::new(false);
    assert_eq!(disabled.remaining.load(Ordering::Relaxed), 0);
    assert!(disabled.reserve(1).is_none(), "--no-mmap must never map");
    assert!(budget.reserve(0).is_none(), "empty files are not worth mapping");
}

// ---------------------------------------------------------------- check escaping & classification

#[test]
fn check_output_and_stderr_escaping() {
    assert_eq!(format_check_line("plain.txt", "OK"), "plain.txt: OK");
    assert_eq!(
        format_check_line("a\nb: OK\nc", "OK"),
        "\\a\\nb: OK\\nc: OK",
        "embedded newlines must be escaped with a leading backslash"
    );
    assert_eq!(format_check_line("dir\\file\rname", "FAILED"), "\\dir\\\\file\\rname: FAILED");
    assert_eq!(escape_control_chars("plain"), "plain");
    assert_eq!(escape_control_chars("a\x1b[31mb\nc"), "a\\u{1b}[31mb\\nc");
}

#[test]
fn check_runner_error_classification() {
    let dir = ScratchDir::new("check-err");
    let budget = MmapBudget::new(false);
    let runner = CheckRunner {
        ignore_symlinks: false,
        progress: None,
        budget: &budget,
        directio: false,
        stats: false,
    };
    let empty_hash = "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a";

    let dash = ParsedChecksum {
        algo_name: "sha3-256".to_string(),
        path: "-".to_string(),
        hash: empty_hash.to_string(),
    };
    assert!(matches!(runner.run(0, &dash), CheckOutcome::OtherError(_)));

    let missing = ParsedChecksum {
        algo_name: "sha3-256".to_string(),
        path: dir.path.join("does-not-exist").to_string_lossy().into_owned(),
        hash: empty_hash.to_string(),
    };
    assert!(matches!(runner.run(1, &missing), CheckOutcome::Missing(_)));

    let directory = ParsedChecksum {
        algo_name: "sha3-256".to_string(),
        path: dir.path.to_string_lossy().into_owned(),
        hash: empty_hash.to_string(),
    };
    assert!(matches!(runner.run(2, &directory), CheckOutcome::OtherError(_)));
}

#[test]
fn check_emitter_ignores_only_missing_and_tracks_stats() {
    let emitter = CheckEmitter::new(true, true);
    emitter.submit(1, "other", CheckOutcome::OtherError("boom".to_string()), None);
    emitter.submit(0, "gone", CheckOutcome::Missing("not found".to_string()), None);
    assert!(emitter.failed());
    assert_eq!(emitter.stats_missing_ignored.load(Ordering::Relaxed), 1);
    assert_eq!(emitter.stats_missing_failed.load(Ordering::Relaxed), 0);
    assert_eq!(emitter.stats_other_error.load(Ordering::Relaxed), 1);

    let quiet = CheckEmitter::new(true, true);
    quiet.submit(0, "gone", CheckOutcome::Missing("not found".to_string()), None);
    assert!(!quiet.failed());
    assert_eq!(quiet.stats_missing_ignored.load(Ordering::Relaxed), 1);
}

// ---------------------------------------------------------------- progress & monitor

#[test]
fn progress_sparse_set_accounting_and_restat() {
    let dir = ScratchDir::new("progress");
    let growing = dir.write("growing.bin", b"12345");
    let growing_str = growing.to_string_lossy().into_owned();

    let mut inputs = vec!["-".to_string(), growing_str.clone()];
    for i in 0..140 {
        inputs.push(dir.path.join(format!("missing-{}", i)).to_string_lossy().into_owned());
    }

    let progress = Progress::new(&inputs, false);
    progress.bar.set_draw_target(ProgressDrawTarget::hidden());
    {
        let state = progress.lock_state();
        assert_eq!(state.pending, 5);
        assert_eq!(state.settled, 0);
        assert_eq!(state.remaining, inputs.len());
        // stdin is excluded from restat_ids.
        assert_eq!(state.restat_ids.len(), inputs.len() - 1);
    }

    // Unknown-size input grows settled and total together; finish_file(0) is idempotent.
    progress.advance(0, 100, true);
    progress.finish_file(0, 0);
    progress.finish_file(0, 999);
    {
        let state = progress.lock_state();
        assert_eq!(state.settled, 100);
        assert_eq!(state.pending, 5);
        assert_eq!(state.remaining, inputs.len() - 1);
    }

    // Growing file reflected by restat() and settled with its final size.
    fs::write(&growing, b"1234567890").unwrap();
    progress.restat();
    {
        let state = progress.lock_state();
        assert_eq!(state.pending, 10);
    }
    progress.advance(1, 6, false);
    progress.finish_file(1, 0);
    {
        let state = progress.lock_state();
        assert_eq!(state.settled, 106);
        assert_eq!(state.pending, 0);
        assert_eq!(state.restat_ids.len(), inputs.len() - 2);
    }

    // Verify swap_remove keeps restat_pos valid across all remaining slots.
    for idx in 2..inputs.len() {
        progress.finish_file(idx, 0);
    }
    let state = progress.lock_state();
    assert_eq!(state.remaining, 0);
    assert!(state.restat_ids.is_empty());
    assert_eq!(clamp_u64(u128::from(u64::MAX) + 10), u64::MAX);
}

#[test]
fn restat_monitor_stops_promptly() {
    let inputs = ["-"];
    let progress = Arc::new(Progress::new(&inputs, false));
    progress.bar.set_draw_target(ProgressDrawTarget::hidden());

    for _ in 0..5 {
        let stop = Arc::new(Mutex::new(false));
        let condvar = Arc::new(Condvar::new());
        let mut monitor = Some(spawn_restat_monitor(&progress, &stop, &condvar));
        let start = std::time::Instant::now();
        shutdown_progress(&stop, &condvar, &mut monitor, Some(&progress));
        assert!(monitor.is_none());
        assert!(
            start.elapsed() < RESTAT_INTERVAL,
            "shutdown_progress should wake the monitor immediately"
        );
    }
}

// ---------------------------------------------------------------- DirectIoReader

#[cfg(any(
    target_os = "linux",
    target_os = "android",
    target_os = "freebsd",
    target_os = "netbsd",
    target_os = "dragonfly"
))]
#[test]
fn direct_io_reader_matches_slice_across_sizes() {
    let dir = ScratchDir::new("directio");
    let spec = HashSpec { algorithm: Algorithm::Sha3_256, size: 0, seed: None, function_name: b"" };

    for (idx, len) in [1usize, 4095, 4096, 4097, 1024 * 1024 + 17].iter().enumerate() {
        let data: Vec<u8> = (0..*len).map(|i| u8::try_from(i % 251).unwrap()).collect();
        let path = dir.write(&format!("f-{}.bin", idx), &data);
        let expected = hash_input(DataSource::Slice(&data), &spec, None).unwrap();

        let (file, _) = open_input(&path, false, true).unwrap();
        let mut reader = DirectIoReader::new(file, *len as u64);
        let actual = hash_input(DataSource::DirectIo(&mut reader), &spec, None).unwrap();
        assert_eq!(actual, expected, "DirectIoReader mismatch for size {}", len);
    }
}
