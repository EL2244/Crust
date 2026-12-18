# Vault Op 9 shared fixture — provenance and Lean harness interface

`settle-positive.json` is the canonical **positive-path** fixture for
PercolatorVault Op 9, `SettleMaturedWithdrawVault`: a matured queued withdrawal
settled permissionlessly — the full pending amount (2,500 shares) is burned
exactly, the payout is the capped pro-rata amount
(`min(floor(2500·40000/50000), floor(2500·1800/2500)) = min(2000, 1800) = 1800`),
paid via the Core Op 7 CPI into the token account whose owner field is the
receipt's owner, and the queue is cleared (pending / unlock / request slot /
exit cap all zeroed). It is the shared-fixture companion to the AnTT theorem
`settle-promise` in `src/Vault/Promises.antt`.

- **Fixture:** `settle-positive.json` (format `percolator-op9-fixture/1`)
- **Checker:** `python3 tools/check_op9_fixture.py --check` — read-only, never
  writes; exit 0 agree / 1 mismatch / 2 error. It verifies the fixture's
  recorded digests, re-derives the expected post-state byte-level from the
  pre-state bytes (an independent Python following of `src/Vault/Module.antt`
  `settle`, with the cap formula of percolator-lean's `pvExitCapLimit`), and
  cross-checks the derived vault/receipt post-state bytes against the
  `fx-pv-settle-vault` / `fx-pv-settle-receipt` literals in `src/Abi.antt`
  (same scenario as `tools/gen_abi.py`'s `dbPvMatured`).
- **Digests:** `tools/fixtures/SHA256SUMS` (repo-root relative; verify with
  `sha256sum -c tools/fixtures/SHA256SUMS`).

## Honest status — what has and has not been run

- The expected outputs are **not compiled-Lean output**. As of this package
  there is nothing to run them against on the Lean side: in
  `aeyakovenko/percolator-lean`, `Percolator/PercolatorVault.lean`'s
  `dispatch` covers ops 0–8 only — **there is no Lean executable handler for
  Op 9** (`handleSettleMaturedWithdrawVault` does not exist), and
  COMPARISON.md already records that there is no Lean theorem for Op 9. The
  AnTT `settle` model is a hand port of ingredients that do exist in Lean:
  the `PvOff`/`PvRecOff` byte layout, the `VErr` codes, `pvExitCapLimit`,
  `pvCommitExitQueue`, `accruePvReceipt`, and `pvWithdrawPayoutNat`.
- No AnTT run was made for this package either (no toolchain on the build
  host; the `refl` fixtures in `src/Abi.antt` remain the AnTT-side check, by
  the repo author's recorded `antt check` status).
- What this package therefore establishes today is three-way **model/output
  agreement** — fixture ↔ independent Python derivation ↔ the ABI fixture
  bytes — plus a fixture format ready for a Lean runner. Claim ceiling:
  model/output agreement only, nothing about deployed sBPF bytecode.

## Lean-side harness interface (for the staged runner)

A Lean runner consumes the same fixture unchanged:

1. Parse `settle-positive.json`. Build the pre-state accounts from
   `accounts_pre` (`bytes_hex`, keyed by account key; lamports/owner given).
2. Build the instruction from `instruction` (prog, `data`, account keys in
   index order with signer/writable flags) at `scenario.slot`.
3. Provide the environment: `settleNav := scenario.env.settle_nav` (40000),
   `trail := []`. Model Core as accept-all/no-change (`coreNop`).
4. Run the Op 9 handler and emit a result object with exactly the fields of
   the fixture's `expected` section: `result`, `error_code`, `burn`, `nav`,
   `live_payout`, `cap_limit`, `payout`, `accounts_post` (per-account
   `bytes_hex` + `sha256`), and the `cpi` descriptor
   (`prog`/`op`/`accs`/`signers`/`writable`/`data`).
5. Agreement = every emitted field equals the fixture's `expected`, byte-for-
   byte on account bytes. `tools/check_op9_fixture.py --check` is the
   reference for the comparison shape.

**Blocker, stated plainly:** step 4 first requires an Op 9 handler in
percolator-lean — writing `handleSettleMaturedWithdrawVault` (dispatch op 9)
from the same ingredients is the real Lean-side work this fixture exposes.
Until that exists and is run on a Lean toolchain host (Mac / big runner; this
repo's build host has no `lake`/`lean`), the Lean side of this fixture is
**staged, not executed**. A staged copy of the fixture (digest-pinned, must
match `SHA256SUMS`) plus a harness skeleton live in the local
percolator-lean checkout under `op9-fixture/` — unpublished, pending the
dev's separate approval to push anything to that repo.
