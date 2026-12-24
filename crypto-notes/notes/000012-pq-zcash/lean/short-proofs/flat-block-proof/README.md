# Lean for the flat block proof

The files in this folder belong with [A 38% shorter block proof, from one small-field row per level](../../../notes/short-proofs/flat-block-proof.md). They close the opening of protocol R with the parameters of the page's Section 5. The levels, the single-level lemmas and the listed rows live in [the folder on random moduli](../random-modulus-rows), in the namespace `BlockRowFolds`.

The setting is an interactive oracle proof with uniformly random challenges and a classical prover. The prover picks which columns count as found. Hashes, nonces and Merkle trees do not appear, and neither does time. Each challenge comes with a *label*. Round-by-round soundness says that each prefix determines a bad set, of density no greater than the label, outside which acceptance implies the claim.

[`ListedLevels.lean`](ListedLevels.lean) defines `Listed` as a stack of levels that match listed rows in their sizes, agreements and numbers of samples and points. The bases, layouts and evaluation points may be anything, as long as the points of a level are distinct. A sample is uniform or coded, and a point is a 64-bit number reduced modulo $\ell$. Sample, fold, $\zeta$, $\gamma$ and point rounds are labeled $2^{\mathsf{g}-\lambda}$, where $\mathsf{g}$ is the listed grinding. Any other round is labeled $1/q$ or $2/q$.

Further rounds can be inserted after the samples, and these keep their own labels. A *front* is any rounds that end in weights and a value for the cells of the table, as steps 1 to 6 of the protocol do. The theorems, for $|B|=2^{32}$ and $|F|=2^{128}$, are in [`Statements.lean`](Statements.lean).

| Theorem | What it says |
| --- | --- |
| `listed_sound` | A listed stack is sound round by round, for any rounds inserted after the samples that leave a false claim on every bad table |
| `listed_claim` | With a front and the switch of step 7 inserted after the samples: if, off its own bad sets, the front leaves a false claim on the cells of every bad table, acceptance gives the table that the samples single out, and it is good |
| `listed_labels` | No set of challenges is empty, and no label exceeds $2^{24-\lambda}$, if the same holds of the inserted rounds |
| `entries_count`, `entry_exists` | Each of the 45 entries has a listed stack that accepts every table after a true claim |
| `entry_front` | Each entry has a listed stack on words of 128 bits and a front that meet the hypotheses of `listed_claim`. The front proves a product of two sums of bits, with values sent after the samples. No label exceeds $2^{24-\lambda}$, and true products are accepted |
| `entry_separates` | Each entry has a listed stack that rejects the claim $0=1$ off its bad sets, while no bad sets within the labels make it reject $0=0$ |

`towers_exist`, in [`ConcreteStacks.lean`](ConcreteStacks.lean), fixes such fields and gives each entry a stack that meets the hypothesis of [`tower_sound`](../random-modulus-rows/TowerStatements.lean), accepts true claims and rejects the claim $0=1$ off its bad sets.

In Lean an inner table always has 16 rows. A level with fewer rows therefore amounts to the case where the extra rows are zero. [`tools/match_levels.py`](tools/match_levels.py) checks the Lean rows against [the page's lists](../../../code/short-proofs/flat-block-proof/levels.out) for sets W, A and U, and it reports no mismatch in any protocol parameter.
