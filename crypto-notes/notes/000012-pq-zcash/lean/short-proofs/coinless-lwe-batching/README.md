# Lean for the batch arguments from LWE

These files go with [Batch arguments from LWE, with one matrix product as the hash](../../../notes/short-proofs/coinless-lwe-batching.md). They prove the hash lemma (Lemma 1), completeness and extraction for the flat argument (Theorem 2(a)), and three cases of the width bound (Theorem 6).

Keys range over finite spaces, and probabilities are counts or weighted sums. A prover is any randomized map from keys to proofs, and for a deterministic one the game counts the keys on which it wins (`FlatBatch.Prover.ofFun_wins`). Running time is not modeled, so each computational step is a hypothesis about one explicit test.

## The hash

| Result | Theorem | File |
|-|-|-|
| Lemma 1(a) | `CoinlessHash.planted_key_hash` | `ArcSpread.lean` |
| Lemma 1(b) | `CoinlessHash.fewKeys` | `TorusHashLemma.lean` |

Each counts the planted keys on which a large defect can cancel. In these statements `q`, `m`, `n`, `u` and `χ` are the page's $P$, $t$, $n'$, $r$ and $\beta$. The bounds are below 1 only when there are enough rows: `CoinlessHash.standard_set` proves that the first standard set brings the bound of (a) to $2^{-\lambda'}$.

`CoinlessHash.code_mass_ones` does the count of Lemma 1(b) for any finite family of offsets.

## The flat argument

`FlatBatch.lean` contains these theorems. In it, `K`, `P`, `q'`, `m` and `t` correspond to $A$, $p$, $P$, $t$ and $T$ on the page. The Lean verifier allows `u` sub-blocks in each step, and the scheme on the page is the special case `u = 1`.

- `FlatBatch.complete` gives perfect completeness.
- `FlatBatch.det` shows that, under `FlatBatch.Mode` (a key in extraction mode, with (C1) and (C2)), an accepted proof yields either a binary witness or a step in which a defect cancels. It rests on `FlatBatch.sound`, and `FlatBatch.gap_matrix_form` states the gap that a Gram matrix gives.
- `FlatBatch.thm_binary` bounds the probability that extraction fails, under `FlatBatch.Mode`, (C3) and noise bounded by $\beta$. Its hypothesis `FlatBatch.Hop` is the use of LWE: the test for a fitting pair cannot tell a planted key from a uniform one.
- `FlatBatch.hop_of_lwe` derives that hypothesis from LWE for one row, by the hybrid argument of Lemma 2.
- `FlatBatch.extraction_of_lwe` puts the two together to reach the bound of Theorem 2(a). It fixes the matrix and its trapdoor, and assumes a bound on the advantage of each explicit reduction against LWE. `FlatBatch.thm_binary` takes signed advantages, so its bound can be averaged over the matrix and the trapdoor.
- `FlatBatch.good_witness` spells out what a successful extraction gives: a vector of bits that satisfies the statement at the hidden index.
- `FlatBatch.mode_map` proves the bijections underlying index hiding. The page argues index hiding itself, and the sizes.
- `FlatBatch.mode_of_tgen` proves that under (C1) and (C2) every output of $\mathsf{TGen}$ meets the hypothesis `FlatBatch.Mode`. `FlatBatch.table_mode` and `FlatBatch.table_hash` are the instance at the row for Theorem 2(a) in Section J: (C1) to (C3) hold, and the statistical term of the bound is at most $2^{-128}$.
- `FlatBatch.zero_hash_broken` is a broken variant. With all challenges zero, the verifier accepts, for every matrix $A$ and all but tiny sizes, a proof that one bit of every witness equals 2. The Gram matrices in this proof are zero, so the page's verifier accepts it too. `FlatBatch.table_zero_hash` is the instance at the same row, where the statistical term for the real hash is at most $2^{-128}$.

The Lean verifier is slightly more permissive than the page's, since it bounds the off-diagonal Gram entries in absolute value only. Its extraction bound therefore covers the page's verifier. Its completeness leaves out the check that those entries are nonnegative, which an honest prover passes because they are sums of products of bits.

## The width bound

In `ZeroCertificate.lean`, `ZeroCertificate.dictator_bound_lsb` is Theorem 6(a) in the form where the phase does not wrap around, and `ZeroCertificate.dictator_bound_msb` is Theorem 6(b), with its test taken modulo $p$. `ZeroCertificate.second_diff_bound` is Theorem 6(c) for $\Psi(u)=u(1-u)$, when $\nu_j\ne 0$ for some $j\ne i$. Each assumes that its one test cannot tell the modes of the string apart. The tests are predicates, and the page argues that they are efficient. A *dictator* is the function $w\mapsto w_i$.

`ZeroCertificate.lsb_attained` shows that the bound of (a) is attained by the scheme that sends $w$ itself, and `ZeroCertificate.lsb_needs_hiding` that a string which names its mode passes the test with one entry. `ZeroCertificate.second_diff_witness` meets the hypothesis of (c) with the certificate that lists all products $w_jw_k$.
