# Clarity × Crust: capped-counter compatibility experiment

Independent educational experiment inspired by [lean-clarity](https://github.com/jakob-btc/lean-clarity). No affiliation or upstream acceptance claimed.

The Clarity contract holds fictional counters, not tokens. Its cap starts at 100, and deposits operate only over the common unsigned 64-bit input domain. The equivalent Crust example is `examples/programs/piggy_bank.crust`. In both implementations a successful increment changes the saved counter; a rejected increment leaves it unchanged. We compare Boolean success and the resulting counter, not error codes, execution cost, transaction formats or account authorization.

## Evidence

- Crust revision `f18c3b9d52cb24682b25b6aef60cf01b5607dce7` (the verified compiler checkout).
- lean-clarity revision `f4f01b410cbc3572e0e991d2dff43357bb061458`, Apache-2.0. The simnet helper is used from its original checkout, not redistributed.
- Z3 5.5.0, Solders/LiteSVM 0.29.0, Clarinet SDK 4.3.0, Clarity 4.
- Eight sequential synthetic calls, all matched, two scoped Crust program rules proved, 840-byte sBPF ELF. Two runs produced identical normalized receipts.
- [receipt.json](receipt.json), SHA-256 `7002ed92955259bd43e720ba856c4764f33f57af952f49291a533d29c6cf0ed2`.

## Reproduce locally

Clone the pinned Crust and lean-clarity revisions into separate writable folders. Install Crust's pinned native Python dependencies using its lockfile, and install the pinned Clarinet packages with `npm ci --ignore-scripts --prefix harness` from the lean-clarity checkout.

Copy `clarity-counter.mjs` into the lean-clarity `harness/` directory (it imports that checkout's `sim.mjs`). Run it with the absolute path to this note's `capped-counter.clar` and redirect JSON output to a temporary file. Then from the pinned Crust checkout, run `PYTHONPATH=. python /absolute/path/to/compare_crust.py /absolute/path/to/clarity-results.json`. Compare the emitted receipt with the committed receipt. No RPC, wallet, or network runtime execution is needed; dependencies must be installed before offline runs.

## Limits

The common domain excludes Clarity's wider u128 inputs. This comparison is bounded to one eight-call trace and preconditions of valid local VM state. It uses Crust's local test helper and trusts the specified VM and prover models. It does not prove source translation, Clarity interpreter correspondence, cross-chain equivalence or any live contract security. lean-clarity's Lean 4.37.1 checks were not run, and no upstream code has changed. No production deployment.

## Proposed upstream discussion

Would a small, optional, external Crust comparison of a harmless Clarity counter be useful as an independent executable reference? Keep the existing Lean checker and Clarinet harness authoritative for their respective scopes. If maintainers agree, we can submit a reproducible example with the source and receipt, without adding Crust as a mandatory dependency.
