#!/bin/bash
# build-hol.sh DIR: builds HOL Light with the models of s2n-bignum in DIR. REQUIREMENTS.md lists the packages.
set -e; mkdir -p "$1"; cd "$1"; ulimit -s unlimited; export OCAMLPATH=${OCAMLPATH:-/usr/local/lib}
get() { [ -d $2 ] || git clone -q https://github.com/$1 $2; git -C $2 checkout -q $3; }
get jrh13/hol-light hol-light a4e3638841f84c246c7fd58f092f1f2734a0514d; HOLLIGHT_USE_MODULE=1 make -C hol-light
get awslabs/s2n-bignum s2n-bignum aa59eba476b9f08fd1f09b6db5ede656f2f48eb0; make -C s2n-bignum/x86 x86-insns.ml
