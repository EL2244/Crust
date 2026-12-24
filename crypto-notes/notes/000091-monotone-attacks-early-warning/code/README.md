# Code

- [simulation](simulation) runs the splitting test on simulated decoders.
- [numbers](numbers) evaluates the bounds in the paper and the costs of known attacks.
- [exchange](exchange) is the key exchange in Rust.

They need Python 3 with the packages in `requirements.txt` (`python3 -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt`), stable Rust (rustc or cargo) and a C compiler.
