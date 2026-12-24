# Stating the proximity bound in ten lines of Lean

Many of our hash-based proofs rest on one probability bound, Theorem 1(b) of [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md). It is proved in Lean, but Lean checks only that a proof proves its statement. To see that the statement is the theorem we meant, a person must read it, with every definition that it uses. Definitions can surprise. In ours, an event over an empty set has probability 0, so a verifier with no possible challenges is provably sound.

Here we make that reading short for the case that most of our proof systems use, called the *implemented form*. We restate it as an inequality between two integers, in ten lines that use only definitions from Mathlib, Lean's mathematics library. The bound covers one round of an interactive protocol. We then follow it into three verifiers, whose theorems do use definitions of our own, and say what those mean and what the theorems assume. [Frigo and shelat](https://eprint.iacr.org/2026/2481) go further for Polygero, which also tests rows with polynomial challenges: they report Lean proofs of its soundness analysis, extractor, recursive composition and parameters.

## The bound

The prover commits to $w$ *rows*, honestly the values of polynomials of degree below $k$, and to an *offset*, which can serve as a mask. The verifier sends random *seeds*, which give each row a polynomial multiplier. The prover responds with the coefficients of the combined row. If the response matches on many points, we want the rows to be fractions there, with one denominator of low degree. The theorem counts the seeds for which that can fail. The implemented form makes the multipliers from powers of the seeds, and asks for a match on at least $k+3r$ points, where $r$ bounds their degree. Theorem 1(b) has two other cases, uniform multipliers and a Lagrange basis, which we do not restate.

**Theorem (the implemented form).** Let $B\subseteq K$ be fields, where $K$ has $Q$ elements, and let the domain be any $n$ points of $B$. Take $w\ge 1$, $A\ge k+2r+1$ and $A\ge k+3r$, where $k$ and $r$ may be 0. (The first bound on $A$ matters only at $r=0$.) Let $X_0,\ldots,X_r\in K[X]$ be linearly independent, of degree at most $r$. Fix any functions on the domain as the offset $U_0$, with values in $K$, and the rows $U_1,\ldots,U_w$, with values in $B$. Seeds $\xi_j,\alpha_j\in K$ give the multipliers

```math
z_i=\sum_{j=0}^{r}\xi_j\alpha_j^{i-1}X_j.
```

Call a tuple of seeds *bad* if some set $S$ of at least $A$ points of the domain has both of these properties:

- Some $g\in K[X]$ of degree below $k+r$ equals $U_0+\sum_i z_iU_i$ on $S$.
- There is no nonzero $D\in B[X]$ of degree at most $r$, with $P_i\in B[X]$ of degree below $k+r$, such that $DU_i=P_i$ on $S$ for all $i\ge 1$.

Then

```math
\#\{\text{bad tuples}\}\cdot\binom{A-r-1}{k+r}\le(wQ)^{r+1}\binom{n}{k+2r+1}.
```

Here it is in [Lean](../../lean/systems/trusting-proximity-bound/README.md), where `χ j` is the pair $(\xi_j,\alpha_j)$, `algebraMap` carries $B$ into $K$, and rows are numbered from 0.

```lean
theorem plain_power_bound {B K : Type} [Field B] [Field K] [Fintype K] [Algebra B K] (Dom : Finset B)
    {k r w A : ℕ} (hw : 1 ≤ w) (hA : k + 2 * r + 1 ≤ A) (hA' : k + 3 * r ≤ A)
    (Xb : Fin (r + 1) → K[X]) (li : LinearIndependent K Xb) (hX : ∀ j, (Xb j).natDegree ≤ r)
    (U₀ : B → K) (U : Fin w → B → B) :
    #{χ : Fin (r + 1) → K × K | ∃ g : K[X], g.degree < (k + r : ℕ) ∧ ∃ S ⊆ Dom, A ≤ #S ∧
        (∀ x ∈ S, g.eval (algebraMap B K x) = U₀ x + ∑ i : Fin w,
          (∑ j, (χ j).1 * (χ j).2 ^ (i : ℕ) * (Xb j).eval (algebraMap B K x)) * algebraMap B K (U i x)) ∧
        ¬ ∃ D : B[X], D ≠ 0 ∧ D.natDegree ≤ r ∧ ∀ i, ∃ P : B[X], P.degree < (k + r : ℕ) ∧
          ∀ x ∈ S, D.eval x * U i x = P.eval x} * (A - (r + 1)).choose (k + r)
      ≤ (w * Fintype.card K) ^ (r + 1) * (#Dom).choose (k + 2 * r + 1)
```

No notation, macro or instance of ours changes the meaning of a word in it. Its file imports our development, so this has to be checked there; `mathlib_power_bound`, below, needs no such check. The proofs have no `sorry` and use only Lean's three standard axioms.

There are $Q^{2(r+1)}$ tuples in all, and the binomial on the left is positive. So uniform seeds are bad with probability at most

```math
\epsilon_1=\Big(\frac{w}{Q}\Big)^{r+1}\binom{n}{k+2r+1}\Big/\binom{A-r-1}{k+r}.
```

The fractions $P_i/D$ on $S$ are also unique. If $`P'_i/D'`$ fits too, then $`D'P_i-DP'_i`$ has degree below $k+2r$ and vanishes on $S$, so it is zero. The theorem `mathlib_power_bound` includes this, and its statement sits in a file that imports only Mathlib.

A bound on an impossible event would carry no information, and for this reason Lean also contains a proof that bad seeds can exist. On $k+2r+1$ points the row $X^{k+r}$ admits no denominator; with every row equal to it and offset 0, the zero tuple is bad whenever $A\le n$ (`plain_power_bound_bad`). Phrased in our definitions, honest rows match a response on all of the domain (`premise_can_hold`).

## At the sizes of our formats

We apply the bound to three verifiers, at 27 sizes.

- **Wallet proofs, at four sizes.** Two belong to the tower design, which stacks four fixed levels of proof. Two belong to the recursive design's bounded-depth variant, which has fixed layers of proof in place of open merging.
- **Recursive proofs, at four sizes.** In [the recursive design's 81 kB variant](../recursion/self-verifying-proof-format.md), Pool is the mergeable proof, Seal is the final proof, and Big and Mid serve large merges. Each folds its data through shrinking levels, and the test is the last level.
- **A block proof, at 19 sizes.** This is the bounded-depth variant's [masked proof over many wallet proofs](../recursion/masked-wallet-aggregation.md), which also ends in the test. In Lean names, `seal` means this proof, and not the recursive design's Seal.

For the first eight, all at $Q=2^{64}$, the table lists $-\log_2\epsilon_1$ next to each round's target. Each figure is the error of one round, taken with uniform seeds and rounded down, and `row_digits` and `row_digits_tight` check these values in integer arithmetic. [A script](../../code/systems/trusting-proximity-bound/README.md) pulls the parameters out of the Lean tables and [prints the errors](../../code/systems/trusting-proximity-bound/bits.out) for all 27 sizes.

| Proof | $n$ | $k$ | $w$ | $r$ | $A$ | Bits | Target |
|-|-|-|-|-|-|-|-|
| Wallet, tower | 51,200 | 1,296 | 644 | 176 | 1,878 | 133.97 | 132 |
| Wallet, tower | 51,200 | 1,392 | 596 | 186 | 1,985 | 132.46 | 132 |
| Wallet, bounded-depth | 53,248 | 1,584 | 644 | 208 | 2,225 | 137.54 | 136 |
| Wallet, bounded-depth | 55,296 | 1,712 | 596 | 218 | 2,441 | 137.40 | 136 |
| Recursive, Pool (81 kB) | 131,072 | 496 | 96 | 101 | 862 | 143.71 | 132 |
| Recursive, Seal | 229,376 | 496 | 48 | 112 | 895 | 167.53 | 132 |
| Recursive, Big | 16,384 | 960 | 48 | 97 | 1,252 | 181.34 | 132 |
| Recursive, Mid | 43,008 | 640 | 96 | 98 | 935 | 168.96 | 132 |

For the block proof, with $Q=2^{128}$, this round has 129.58 bits at its weakest size and more than 140 at the rest, and Lean checks that it never drops below 129 (`sealRows_numbers`). With 8 bits of *grinding* (proof of work done before the seeds are drawn), it clears the target of 132.

## From one round to a verifier

The theorems about verifiers state *round-by-round knowledge soundness*. A protocol (`Proto`) is a tree of messages and challenges, in which each challenge is labeled with an error. Whatever the prover has sent so far, the next challenge must have a *bad set*, of probability at most its label (`RBR`). If every challenge avoids its bad set and the verifier accepts, the extractor must return a witness (`Outcome`, `Knowledge`).

This extractor reads the whole transcript, where Definition 1 of [the test's page](../short-proofs/reed-solomon-polynomial-multipliers.md#4-the-compiler) gives it only a prefix. The two notions agree if the statement and the extractor's output are fixed before some challenge (`knowledge_iff_doomed_settled`, in the test's development). Here the prover may choose the statement, but does so before the rows, and the output is fixed once $g$ is sent.

The labels are errors before grinding, which Lean does not model. The table gives the rounds after the seeds, other than those of inner protocols and earlier levels, from [the output above](../../code/systems/trusting-proximity-bound/bits.out) and [a second one](../../code/systems/trusting-proximity-bound/rounds.out), with the grinding that each format specifies. The challenge $\zeta$ is described below.

| Round | Bits before grinding | Bits of grinding |
|-|-|-|
| Query points, all 27 sizes | 111 to 121 | 13 to 21 |
| Wallet proofs, $\zeta$ | 119.66 to 120.00 | 13 or 17 |
| Wallet proofs, each of the last five rounds, of error $6/2^{128}$ | 125.41 | 7 or 11 |
| Block proof, each sum round of the last level, of error $2/2^{128}$ | 127 | 6 |
| Recursive proofs, $\zeta$ and the sum rounds | over 184 | 0 |

Each round reaches its target with that grinding. The labels at the seeds, $\zeta$ and the query points are whole numbers of bits, rounded down, except that the block proof's seeds carry 129 at every size.

The extractor solves the linear system $DU_i=P_i$ on the points where $g$ matches, with any solver. It then reads the fractions as polynomials by a fixed linear projection or, in the block proof, returns them if they are polynomials already. Lean does not count time, and an unbounded extractor could hold or search out a witness. Knowledge soundness would then say only that one exists. Lean shows the simplest case: for an extractor that returns one fixed witness, valid for every statement, it holds with no hypothesis on the inner protocol (`reading_free_for_search`). So the theorems name these steps. They hold for every solver and projection, whatever a solver returns on a system with no solution. Gaussian elimination and long division are among them, and give an extractor that runs in polynomial time. The system has $r+1+w(k+r)$ unknowns, [at most 1.2 million](../../code/systems/trusting-proximity-bound/rounds.out) at our sizes.

**Wallet proofs** (`leaf_built`). Lean writes out the test and the closing checks, eight rounds in all. Between them runs an *inner protocol*, which reduces the circuit to a linear claim. The theorem assumes that it is sound for every fixed table of polynomials (`S1`). That is argued on paper, in Section 4 of [the tower's inner protocols](../short-proofs/tower-inner-protocols.md) and Section 5 of [the recursive design's inner proofs](../short-proofs/recursive-inner-proofs.md).

**Recursive proofs** (`recursive_ends_tower`). The last level extracts a *valid row* of the level before it: one that meets the claims handed down, and agrees on enough points with the fold of that level's rows. So it can replace the row sent in the clear in Theorem 1 of [the page on folded openings](../short-proofs/folded-tower-openings.md). This holds for any linear layout of the row in the last level's table, under two conditions on the earlier level. That level must batch its checks soundly, and its query points must be no likelier than independent uniform points to fall all in a given set (`Spread`).

To fit that theorem, the result is converted from bad sets (`recursive_Z` and its three companions) to *doomed* transcripts (`Doomed`). The empty transcript is doomed, and a complete one that is doomed is rejected. At each challenge, a doomed transcript either already fixes an extracted witness that satisfies the relation, or stays doomed except with probability at most the label.

**The block proof** (`seal_rows`, `seal_valid`). Its last level, too, extracts a valid row of the preceding level, under the same conditions on layout and batching. In this case that preceding level reads a plain list of points of its domain. Query points are 64-bit numbers reduced modulo the size of the domain, so they are slightly biased. The bias multiplies a label by at most $(1+N/2^{64})^t$, for $t$ points on a domain of size $N$ (`mod_weight`). That costs the earlier levels [less than $2\cdot 10^{-10}$ bit](../../lean/systems/trusting-proximity-bound/tools/modulo_points.out).

The form that fits Theorem 1 on folded openings (`seal_ends_tower`) assumes `Spread`. Such points fail it unless $N$ divides $2^{64}$ (`spread_false_t`), which holds at [only 3 of the 19 preceding levels](../../code/systems/trusting-proximity-bound/rounds.out). This development does not join the block proof's levels into one protocol. Theorem 2 of [the block proof's page](../recursion/masked-wallet-aggregation.md) does so on paper, and a separate development, described there, bounds every round of the whole verifier, given a mechanical check of its circuit files (`Vs.safeX`).

These theorems might hold for an uninteresting reason, since `RBR` is trivially true with a label of 1, or with an empty set of challenges or messages (`rbr_void`). The rounds spelled out here avoid all of these cases. The verifiers, moreover, do not just reject. Suppose that the rounds that we do not write out accept the honest prover's messages. Then it always passes the block proof's last level (`sealLast_complete`). The other two verifiers sample a challenge $\zeta$ from a large field and refuse it when it lies in a subspace containing at most a $2^{-64}$ fraction of the field. Apart from that event, an honest wallet prover always passes (`Leaf.honest`, `Leaf.View.last_sound`), and an honest recursive prover passes unless a coordinate of the point handed down to the last level equals 1 (`familyLast_complete`, then `finalTwoWords_complete` for the sum rounds). Each coordinate is a sumcheck challenge from a field of $2^{192}$ elements. Inner protocols and earlier levels carry separate labels.

Lean meets the hypotheses at all 27 sizes, using toy inner protocols and layouts (`leaf_built_closed`, `four_closed`, `seal_closed`). Lean also exhibits instances in which the conclusion fails for the empty relation, as it should (`leaf_not_free`, `refusing_not_free`). These instances cover the verifiers of the wallet and recursive proofs.

## The other definitions to read

The verifier theorems are proved from the bound as [the test's own Lean development](../../lean/short-proofs/reed-solomon-polynomial-multipliers/README.md) states it, with our definitions. There `basic_powers_form` is both parts of the test's Theorem 1 for multipliers made of powers, and `basic_powers_bits` reads the seeds as words of one bit string, 64 bits each in the wallet and recursive proofs. The block proof draws its seeds as field elements.

| Used by | Definitions | Meaning |
|-|-|-|
| `basic_powers_form` | `Pr`, `ev` | Share of a finite type; value at a point |
| | `Frac`, `Basic` | $DU_i=P_i$ on $S$, with $D\ne 0$ and the degrees above; the conclusions of Theorem 1 |
| | `IsBasis`, `IsLagrange` | Conditions on the $X_j$ |
| `basic_powers_bits` adds | `agree`, `ForAllResponses` | Where $g$ matches; for all $g$ and $S$ |
| | `Denom`, `CommonDenom`, `UniqueFrac`, `bin` | Denominators, uniqueness and the ratio of binomials |
| The verifiers add | `bind`, `All` | Protocols in sequence; true of every transcript |
| | `Table`, `fold` | A table of polynomials; its weighted sum |
| | `Solver`, `fracs`, `rat`, `subst`, `Projection`, `polys` | The extractor's steps |
| | `Split`, `rep`, `tower`, `cantor` | Bases for polynomials and field elements |
| | `S2` | A nonzero vector folds to a nonzero value, off bad sets |
| | `Leaf.proto`, `ending`, `sealLast` | The three protocols |

The theorems about a valid row also draw on the levels, towers and `embed` of [the development on folded openings](../../lean/short-proofs/folded-tower-openings/README.md). [A short Lean program](../../lean/systems/trusting-proximity-bound/ProximityChecks/DefinitionClosure.lean) prints the definitions behind the main statements. The count on which a fold's error rests is restated with Mathlib's definitions too (`plain_pair_agreement_count`).

## Where the statements stop

All these protocols are interactive, with classical messages. The theorems range over all messages, so they put no limit on the prover's computation, classical or quantum. The rows are fixed before the seeds, and $g$ is sent whole and in the clear. The commitment binds the prover to no witness until $g$ is sent. Nothing is claimed about hiding or recursion.

For all three verifiers, the rounds that reduce constraints to a linear claim lie outside these developments. So do checks made inside circuits and, at the 27 sizes above, *erasures*: columns of the commitment that the extractor cannot recover. Hints, which a circuit would accept now and check later, are taken to be true.

Hashing, grinding and the match between code and specification are not modeled either. Theorem 5 of [the test's page](../short-proofs/reed-solomon-polynomial-multipliers.md) gives a non-interactive argument in a hash format of its own. The pages on these three verifiers analyze their own formats, with an ideal hash.
