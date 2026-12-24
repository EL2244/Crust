#!/bin/sh
# Builds bin/ekem-test and bin/ekem. The release program is built last, without the feature 'testing'.
set -e
cd "$(dirname "$0")/.."
mkdir -p bin
cargo build --offline --release --features testing --bin ekem-test
cp "${CARGO_TARGET_DIR:-target}/release/ekem-test" bin/
cargo build --offline --release --bin ekem
cp "${CARGO_TARGET_DIR:-target}/release/ekem" bin/
