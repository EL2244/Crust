# Code

- [implementation](implementation) is the KEM in Rust.
- [checks](checks) evaluates the numerical steps of the proofs. It also has the tree of the compression, which is part of the specification.
- [attacks](attacks) computes the costs of attacks.

The Rust code needs the nightly toolchain that `rust-toolchain.toml` in its crate pins, and a C compiler. The Python programs need Python 3 and the packages in `requirements.txt` (`python3 -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt`).
