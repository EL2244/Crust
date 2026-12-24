# Code

- [implementation](implementation) is EitherKEM in Rust, with test vectors. It uses the library of the [ShannonKEM note](../../000021-shannonkem-from-random-codes/README.md).
- [checks.py](checks.py) evaluates the sizes, the failure bound of the LWE component and the assumed costs in the main theorem.
- [estimate.py](estimate.py) evaluates the published core-SVP formulas at our three LWE instances.

The two Python programs need no libraries, and each takes about 20 seconds of processor time. Run each with `python3 NAME.py`. The crate needs the nightly Rust that `implementation/rust-toolchain.toml` pins. Its second implementation needs gcc, and NumPy, which `python3 -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt` installs.
