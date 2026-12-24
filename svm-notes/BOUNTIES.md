# Proposed SVM Notes bounties

**Proposed only: not funded, not accepting paid claims yet.** These are candidate independent research tasks, each suggested at 0.25 SOL equivalent; total proposed budget 1.25 SOL. They are not entries in the funded ledger. Existing Round 3 tasks are unaffected. Maintainer approval is required before any slot opens, before assignment, and before payment.

| Slot | Research question | Expected evidence |
| --- | --- | --- |
| SVMN-B01 | Deterministic receipt provenance | Define a versioned manifest for benign local arithmetic examples; independently compare two builds; record normalized source, artifact and toolchain identities. |
| SVMN-B02 | Exact fee rounding | Model integer basis-point fee allocation on fictional balances; prove conservation and explicit rounding remainder; compare with an independent arithmetic oracle. |
| SVMN-B03 | Portable checked arithmetic | Compare a small synthetic checked-add/sub corpus on Linux and macOS; report toolchain versions, outcomes and reproducibility limits. |
| SVMN-B04 | Proof/fixture evidence taxonomy | Create a machine-readable claim index for existing benign sample programs, distinguishing model, compiled-program check, fixture and author-reported claims. Independently check citations. |
| SVMN-B05 | Bounded numerical equivalence | Explore conservative rational error bounds for a small synthetic numerical kernel, report assumptions and separate mathematical bounds from sampled numerical outcomes. No financial execution. |

## Acceptance criteria

All work is offline and synthetic. Include an original note, pinned source revision, reproducible commands, deterministic fixtures, machine-readable evidence using the template, explicit unproved/failed outcomes and a short scope statement. For mathematical claims, supply a checker result that establishes the stated theorem under its assumptions. A second contributor should be able to reproduce the result. No claims of mainnet readiness, no vulnerability reproduction against actual systems, no wallets or fund movement. Reviewers may accept a documented negative result if it answers the scoped research question.

Each task has one proposed award; no commitment exists until the owner approves funding and opens the official issue. No duplicate payment for already-funded Round 3 work. The canonical funding ledger remains `bounties/ledger.json`.
