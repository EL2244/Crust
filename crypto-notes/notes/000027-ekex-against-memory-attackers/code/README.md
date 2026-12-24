# Code for eKEX-402

- [implementation](implementation/) is a Rust program that plays a session. It is made for measuring and testing the protocol.
- [checks](checks/) verifies the numerical conditions in the security proof. It also holds the parameters, the 88 code sizes of the assumption and the strategy of the dialogues.
- [estimates](estimates/) evaluates the attack estimates of the [eKEX note](../../000026-ekex-from-code-equivalence/README.md) at these code sizes.

The programs need Python 3 and a stable Rust toolchain with `rustc` and `cargo`.
