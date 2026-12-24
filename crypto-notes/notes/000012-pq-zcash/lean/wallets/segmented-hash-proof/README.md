# Lean for a wallet proof filled by two owners

[SegmentedCounting.lean](SegmentedCounting.lean) proves the counting lemmas behind the hiding theorems of [Two owners can fill one hash-based wallet proof](../../../notes/wallets/segmented-hash-proof.md): a holder's masked shares depend on its witness only through one element, the defect.

The model is abstract. A holder is a function from blocks of uniform masks to blocks of outputs, all in finite abelian groups, and probabilities are counts of masks. The hypothesis `Tri` says that output block $i$ is a surjective additive map of mask block $i$ plus an offset, and that no earlier output reads that mask block. The map and the offset may depend on the earlier masks in any way.

"Earlier" refers to the order of the blocks, which in Section C.5 is not the order of sending. So for the two-owner split the theorems apply at fixed challenges that pass the holder's tests. Lemma 1 of the page, proved on paper, handles adaptive ones.

The theorems are in the namespace `ShareCounting`.

| Theorem | What it says | On the page |
| --- | --- | --- |
| `uniform` | Under `Tri`, all output prefixes of one length come from equally many masks, whatever the witness. Its proof uses `fibre` and `step`. | Lemma 3 |
| `one_element` | Under `Tri` for both witnesses, add one more output, equal to the defect minus a function of the masked outputs. If the defect depends only on those outputs and the open value, then any function of all the outputs has the same distribution for two witnesses with equal open value. | Lemma 2, at fixed good challenges |
| `defects` | Let the verifier's claim follow a linear recursion on the messages and on public terms, and let every message, the final value and, up to a public term, the initial claim be sums of shares. Then the two sides of its final equation differ by the sum of the holders' defects plus a public value. | The sum in the proof of (S) and completeness |
| `partition` | In characteristic 2, one more value splits a weighted claim into a claim for each half. | The first two identities of Lemma 6(f) |

[TriWitness.lean](TriWitness.lean) has the instances. `tri_pads` shows that over any finite field, outputs that each add a nonzero multiple of a fresh pad meet `Tri`, when the multiples and offsets read only the earlier pads. For a holder with three masks whose open value is a product, `send_tri` shows `Tri` and `send_hides` applies `one_element`, and `send_tri192` is the case of $2^{192}$ elements. Examples show that the witness can leak if a map is not onto (`needs_onto`), a mask is used twice (`needs_fresh`), an output reads a later mask (`needs_order`) or the defect reads more than the open value (`needs_open`). `needs_two` shows that `partition` needs characteristic 2.

The hash, the security games, the coding bounds and the proof that the two-owner split meets its conditions lie outside this model, and the page argues them on paper.
