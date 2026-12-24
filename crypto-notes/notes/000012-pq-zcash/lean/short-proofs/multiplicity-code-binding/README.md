# Binding a long public string with short digests and multiplicity codes

These files prove the coding theory and the counting behind [the page of the same name](../../../notes/short-proofs/multiplicity-code-binding.md).

**List recovery** (`ListRecovery.lean`, namespace `MultiplicityRecovery`). `Recoverable` says that any $N$ (position, symbol) pairs cover at most $L$ words of the multiplicity code on $A$ or more of its $p$ positions. `list_recovery` is Theorem 1. It gives $L=l(l+1)p^{2(s-1)}$ from the theorem's inequality, written with `Phi`, when $k\le p$, $`m+s-2<p`$, $`l<p`$, $`j_0<\min(m,s)`$, $2l(k-1)\le p^2$ and $`l(k-1)<A\mu`$. Its main steps are `inverted` (the change of variables), `interpolate`, `volume_bound` and `root_count` (Lemma 3). `list_recovery_Fp` and `list_recovery_field` count monomials in place of the volume.

**Thresholds** (the same file). `stair_65521_s20` to `stair_65521_s200` are the fourteen certified columns of Section B, at $N=2^{128}$, with the arithmetic checked by the kernel. The other `stair_` theorems give three thresholds each for longer strings, at $p=2^{17}-1$ and $p=2^{19}-1$. In `TreeAndPin.lean`, `lists_upper` reads two columns as fewer than $2^{6400}$ words at $A=2{,}308$ and fewer than $2^{2400}$ at $A=3{,}784$, and `lists_lower` shows that the first cannot be lowered to $2^{116}$.

**Weights** (`HasseVanishingOrders.lean`). `VanishingOrders.hasse_vanish_charP` gives the weights $m+s-1-2i$ of Lemma 1 when $`m+s-2<p`$. An example over $`\mathbb{F}_2`$ shows that this hypothesis is needed. The weights' optimality is proved only on the page.

**Agreement** (`ListBounds.lean`, namespace `AgreementListBound`). `strata` is the inequality of Lemma 7(a), and `mds_list` and `johnson` are the two bounds of Lemma 7(b).

**The pin** (`NewtonPin.lean`, namespace `NewtonChainPin`). `pin_list_parsed` is the count of Lemma 8(i), `zcheck` that of Lemma 8(ii), and `pin_round_by_round` that of Lemma 9, for uniform points of the field. The oracle is ideal: a uniform tree of answers below one commit cell, each of which `pin_list_parsed` parses to evaluation points or rejects. The page supplies the step from there to a random oracle, which needs canonical encodings and excludes digest collisions and inversions.

**Tree and pin** (`TreeAndPin.lean`, namespace `TreeAndPin`). `strata_pass` is Lemma 7(a) as a probability. `tree_and_pin` is the bound of Theorem 4 for one commit cell and one challenge. The leaves are fixed, the tree of answers is drawn, the attacker picks its word, values and last quotient by any rule, and then one position per stratum and a uniform $z$ are drawn. The checks (`Accepts`) pass for a word other than `Pin`, the one listed word that the chain carries, with probability at most the pin's term plus the larger of the other two. It assumes a bound $L$ on the list.

`tree_191` is the Reed–Solomon tree of 191 calls, with no such assumption: 23,328 leaves in 22 strata, $A=777$, 21 pin calls, and the sum of the pin's term and the challenge's term as its bound. An example supplies its fields, points and layout. By `terms_191`, the pin's term, which grinding does not lower, is at most $2^{-566}$, the sum is at most $2^{-104}$, and the charge of Theorem 4 to one query is at most $2^{-128}$ with 24 bits of grinding. `honest_accepts` shows that honest data pass every challenge when the parser rejects no answer, and `no_pin_loses` that `Pin` is undefined without pin calls once two words are listed.

Theorems 4 and 5 against an attacker with many queries to a random oracle are proved on the page.

`JohnsonListCount.lean` (namespace `FractionTupleList`) shows that a large enough set of points names one tuple of rational functions (`names`), for [recursion/cross-prover-batching](../../recursion/cross-prover-batching/README.md), which imports it.
