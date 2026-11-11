#!/bin/sh
set -e

git fetch origin main
test -z "$(git status --porcelain)" || { echo "Working tree dirty; commit or stash first."; exit 1; }

cargo fmt --check
cargo clippy --all-targets --all-features
cargo deny check
cargo build --release
cargo +nightly udeps --all-targets
cargo test --release
./target/release/rusha3 --version
cargo release patch --no-publish --no-push --no-tag --execute
