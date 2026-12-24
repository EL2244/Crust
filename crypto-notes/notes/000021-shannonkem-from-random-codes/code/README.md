# Code for ShannonKEM

- [implementation](implementation/) is the KEM in Rust, with test vectors and a second implementation in C that checks the first.
- [checks](checks/) evaluates the failure bounds and the numerical inequalities in the security proofs.
- [estimates](estimates/) computes the costs of attacks that the paper derives in Part V, and runs the small experiment behind the algebraic estimate.

The Rust code needs the nightly toolchain that `implementation/rust-toolchain.toml` pins, and its second implementation needs a C compiler. The Python scripts need Python 3, and those in `estimates` also the package in `requirements.txt` (`python3 -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt`). The experiment in estimates needs a C++ compiler.
