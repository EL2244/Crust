# Lean for the recursive design's inner proofs

Most of the theorems that [the page](../../../notes/short-proofs/recursive-inner-proofs.md) cites are in [`shared/recursive-ledger`](../../shared/recursive-ledger), and Section 7 of the page lists them. `QueryExtraction.lean` adds the forms that need no circuit file.

- `H_know` and `Sv_know` are Theorem 2 for proofs that are checked by queries, with BLAKE3's whole cipher ideal and up to 2^131 classical calls. They assume the checks `okAll` and `omOk` of Lean's text of the verifier, which are proved for H (`okAll_chid`, `omOk_true`) and run as compiled code for Sv. The table is decoded from the log by a relation, with no running time.
- `at_2_128` shows that the weaker of the two bounds is below 1/2 + 2^-11 at 2^128 calls.
- `shape_V` and `shape_S` prove the numerical part of the hypothesis of `Lf.safeSliceX`, at the sizes of Section 5 and 136 bits.

Even a verifier that accepted nothing would satisfy the soundness statements. That Lean's text accepts honest proofs is [tested](../../../code/short-proofs/recursive-inner-proofs/lean_agreement.out).
