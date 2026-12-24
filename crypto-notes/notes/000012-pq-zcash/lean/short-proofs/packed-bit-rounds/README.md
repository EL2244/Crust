# Twisted sums and skew rounds

[TwistedSums.lean](TwistedSums.lean) covers the algebra of a skew round, from Section A of [Skew rounds: from bits to packed words in six field elements](../../../notes/short-proofs/packed-bit-rounds.md). A skew round halves a sum whose terms lie inside field automorphisms, much as a sumcheck round halves an ordinary sum. The file proves Lemmas 1 and 2, proves that a round is complete and sound, and chains the single rounds. The proof system built on these rounds is argued on paper.

## The model

The field $F$ may have any characteristic, so the statements keep the minus signs that the page drops in characteristic 2. A table is a function from lists of bits to $F$.

Given a list of automorphisms $s$, each paired with a coefficient $t$ called its *twist*, the twisted sum `Skew.tw` applies each term of the product of the binomials $1+ts$ to its own entry of the table. It is defined by splitting off the first factor, and `Skew.tw_closed` shows that this agrees with the page's closed formula. `Skew.fold` is the prover's table after one round, and `Skew.foldAll` is the single entry left after all of them.

## What is proved

| Theorem | Statement | On the page |
| --- | --- | --- |
| `Skew.tw_closed` | The twisted sum is $\sum_j\psi_js^j(U_j)$, with the coefficients `Skew.psi`. | Lemma 1(a) |
| `Skew.tw_fold` | The twisted sum of the table folded at $r$ is that of its even half plus $r$ times that of its odd half. | Lemma 1(b) |
| `Skew.foldAll_closed` | The entry left after all rounds is $\sum_j\phi_jU_j$, with the coefficients `Skew.phi`. | Lemma 1(c) |
| `Skew.foldAll_eq` | The entry left after all rounds is again a twisted sum, for the reversed list of inverses (`Skew.dual`) with the challenges as twists. Its table is the original one, with the index bits reversed and each entry's own automorphism (`Skew.op`) applied. | Lemma 1(c) |
| `Skew.dual_dual`, `Skew.dualTable_dualTable` | Taking the dual twice returns the list, and the table at every index as long as the list. `Skew.dualTable` names the table of the row above. | Lemma 1(d) |
| `Skew.single_complete`, `Skew.single_sound` | A round on one twisted sum, with a message of one element, keeps a true claim true if the message is honest. Whatever the message, at most one challenge makes a false claim true, and `Skew.single_attained` gives a message for which one does. | Theorem 1 |
| `Skew.batched_identity`, `Skew.batched_sound` | The same holds for finitely many sums that share the automorphisms but have their own twists, coefficients and tables, with a message of two elements and at most two such challenges. | Theorem 1 |
| `Skew.rounds_complete`, `Skew.rounds_sound` | Single rounds on a whole list of $n$ automorphisms, against a prover that sees the earlier challenges: a true claim has a prover that keeps it true, and a false one survives with probability at most $n/\vert F\vert$. | Theorem 1 |
| `Skew.six_rounds` | The instance at the page's parameters: in the field with $2^{192}$ elements, a false claim about $`\sum_{j<64}\sigma^j(U_j)`$ survives six rounds with probability at most $6/2^{192}$. | Sections B and C |
| `Skew.plain_round`, `Skew.weighted_round` | In characteristic 2, both sumcheck rounds are complete, and at most two challenges make a false claim true. | Lemma 2 |

The theorems on soundness are stated for a finite $F$. Those on skew rounds carry an extra term `k`, the page's *bystander* $R$, for the part of the claim that takes no part in the round.
