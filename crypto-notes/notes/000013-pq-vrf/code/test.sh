#!/bin/sh
# test.sh CRATE check|vectors|default|portable|long: checks that a crate's tests compile, or runs those on vectors, all in the
# default build, all with the feature portable, or the long ones.
set -e
cd "$1"
portable() { RUSTFLAGS= cargo "$@" --locked --tests --features portable --target-dir target/portable; }
case $2 in
check) # cargo check, and builds that reuse earlier work, pass some code that a clean build refuses
    export CARGO_INCREMENTAL=0 CARGO_PROFILE_DEV_OPT_LEVEL=0 CARGO_PROFILE_TEST_OPT_LEVEL=0
    cargo build --locked --tests && { ! grep -q '^portable = ' Cargo.toml || portable build; } ;;
vectors) cargo test --locked --lib vectors:: ;;
default) cargo test --locked --lib && cargo test --locked --test '*' ;;
portable) portable test ;;
long) cargo test --locked --tests -- --ignored ;;
*) exit 2 ;;
esac
