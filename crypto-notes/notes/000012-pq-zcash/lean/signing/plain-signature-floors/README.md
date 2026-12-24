# Lower bounds for stateless random-oracle signatures, in Lean

This folder proves forms of the asymptotic [lower bounds for stateless signatures](../../../notes/signing/plain-signature-floors.md) that are built from a random oracle alone. Each bound comes from a generic forger with unlimited computation. The proofs differ from those on the page, and the theorems state only that suitable constants exist. Section 11 of the page and Section A3 of its supplement give the constants that the proofs take, and sizes below which the statements are then vacuous.

## The model

The model of schemes and forgers is imported from [signature-redraw-floors](../signature-redraw-floors). Oracle inputs (cells), values and randomness range over finite types, and every algorithm is a decision tree. A forger is *plain* if it never redraws an oracle answer. The file `PolynomialCostStatements` writes out the ordinary unforgeability game on its own, and `plainGame` proves that plain forgers and the forgers of that game translate into each other with the same advantage. The page's $q_G$, $Q$, $\lambda$ and $\ell$ are `Q0`, `qs`, `lam` and `l`.

Queries are bounded in one of two ways. *Separate* bounds (`Scheme.Bounds`) limit the depth of each algorithm on all inputs, and $q$ is at least the depths of signing and verification added together. *Joint* bounds (`Scheme.Joint`) count the cells that honest executions read, as the page does. The proofs pass from joint bounds to separate ones by cutting each algorithm off at its bound (`CutScheme`).

## The main theorems

The verifier is deterministic unless the table says otherwise. All the forms of Theorems 1, 2 and 21 take $\eta\le 1/2$. The last column gives the file that holds the statement.

| On the page | Theorem | Form proved | Statement |
|-|-|-|-|
| Main theorem (a) | `binomial_floor_joint` | Joint bounds, with $q_G\le q$ and $1\le v\le q/2$; only where $\lceil c\sqrt{v}\rceil\le v$; at least as many messages as the bound on queries | `JointBinomialStatement` |
| Main theorem (b) | `forger_level_calls` | Joint bounds; $1\le v\le q$; $2^{\lambda/2}$ in place of $2^{\lambda/8}$; the verifier may be randomized | `JointCoinStatements` |
| Main theorem (c) | `honestLengthFloor` | Joint bounds; honest signatures lie in a set of at most $2^{\ell+1}$ strings | `HonestLengthStatement` |
| Corollary 3, second claim | `perfectForgerCost` | Joint bounds; $q\ge 2$ | `JointBinomialStatement` |
| Corollary 4, second claim | `totalCallFloor` | $Q\le 2^{\lambda/2}$; key generation counted in $q$; any constant completeness; the verifier may be randomized | `JointCoinStatements` |
| Verifier queries at polynomial cost | `polyQueries` | $v=\Omega(\lambda^2/\log^2\lambda)$; the verifier may be randomized | `PolynomialCostStatements` |
| Length at polynomial cost | `polyLength` | $\ell=\Omega(\lambda^3/\log^2\lambda)$ | `PolynomialCostStatements` |
| Theorem 1(i) | `forger_bound_small_msg` | Separate bounds; $N/\delta^2$ signatures and messages | `BinomialFloorStatement` |
| Theorem 1(ii) | `forger_bound_single_all` | Joint bounds; $1/\delta$ is a factor of $P$, in place of the factors $1/\delta$ elsewhere; the verifier may be randomized | `JointCoinStatements` |
| Theorem 2(i), 2(ii) | `length_floor_repeated`, `length_floor` | Separate bounds; $v\ge 2$; $1/\delta$ is a factor of $P$, in place of the factors $1/\delta$ elsewhere; (i) has a further factor $P^{ck}$ in its queries; signatures form a type with at most $2^{\ell+1}$ elements | `LengthStatements` |
| [Corollary 22(i)](../../../notes/signing/plain-signature-floors-adaptive.md) | `adaptiveLengthFloor` | Joint bounds; (Ans) with $\ell_A=q$; honest signatures lie in a set of at most $2^{\ell+1}$ strings | `AdaptiveLengthStatement` |
| Length for adaptive verifiers at polynomial cost | `polyAdaptive` | $\ell+v\log\lambda=\Omega(\lambda^3/\log^2\lambda)$; (Ans) with $\ell_A=q$ | `AdaptiveLengthStatement` |
| Theorem 21(ii) | `adaptiveFloorSingle` | Separate bounds; $1/\delta$ is a factor of $P$, in place of the factors $1/\delta$ elsewhere; $4k^2q^3$ in place of $8k^2q^2v$ in the condition on $Jk$; $N^2$ in the number of queries; $q\ge 2$, and above the sum of the two depths; signatures form a type with at most $2^{\ell+1}$ elements | `AdaptiveLengthStatement` |

Part (c), `polyLength` and Theorem 2 assume that the verifier's set of cells is fixed by its input (`Scheme.DetQuery`). Theorem 21, Corollary 22 and `polyAdaptive` allow an adaptive verifier, and assume (Ans) instead (`Scheme.Ans`). By `ans_of_card`, (Ans) holds whenever all answers have at most $\ell_A$ bits.

The bounds at polynomial cost are the claims of the two pages' openings, and follow from (b), (c) and Corollary 22(i). They take joint bounds with $q_G,q\le\lambda^d$, completeness at least $1/2$, at least $2^{\lambda}$ messages, and level $\lambda$ for $2^{\varepsilon\lambda}$ signatures or more. In the two bounds on length, honest signatures lie in a set of at most $2^{\ell+1}$ strings. The level is the page's (`HasLevel`), in the game as written out. The constant and the threshold for $\lambda$ depend only on $d$ and $\varepsilon$.

## Schemes that meet the hypotheses

These theorems show that schemes with the stated properties exist. Except for `tableScheme` and `polyChain`, the proofs use the subset tree of the page's Section 9. The statements are in `LevelNonVacuity`, `JointBinomialStatement` and `PolynomialCostStatements`, and the proofs in `LevelInstances` and `TableScheme`.

**The orders are right.** For every message space, every $n\ge 2$ and every $w\ge 2n$, the theorem `lowerSide` gives a perfectly complete scheme with $v=n(n+1)$ and $q=w^6$. A forger with at most $z=q^{(\sqrt{v}-1)/6}$ signatures and $T$ queries wins against it with probability at most $4(T+v)/z$. So the exponent $\sqrt{v}$ cannot be improved: by `binomialTight`, the statement of (a) with another function $\phi$ and any constant requires $\phi(v)\ge(n-12)/6$ at every $v=n(n+1)$. By `polyTree`, at arbitrarily large $\lambda$ there is a scheme of cost $\lambda^4$ with fixed queries, level $\lambda$ for $2^{\lambda}$ signatures and $v\le 24\lambda^2/\log^2\lambda$. It meets the hypotheses of `polyQueries` and `polyLength`, and matches the first. By `polyChain`, in `ChainLengthInstance`, the chain tree matches `polyAdaptive`. For every integer $\lambda\ge 4^{13}$ and messages of $2\lambda$ bits or more, it meets the hypotheses with $q_G,q\le\lambda^3$ and $2^{\lambda}$ signatures, and has $v\le\lambda^{5/2}$ and $\ell\le 30\lambda^3/\log^2\lambda$.

**The hypotheses hold together.** Whatever the constants are, some scheme meets every hypothesis of each part of the main theorem. For (a) this is `instBinomial`, where $z/v$ can be made as large as one likes. For (b) and (c) it is `instLevelCalls` and `instLength`, where the lower bound can be made as large as one likes. For Corollary 22(i) it is `instAdaptiveLength`, in `AdaptiveLengthInstance`, where the lower bound exceeds $6v\log q$ by as much as one likes. In the same file, `instPolyAdaptive` meets the hypotheses of `polyAdaptive` with $v\le\lambda^2$, so that the term $v\log\lambda$ is negligible. The theorem `instTotal` meets the hypotheses of Corollary 4, and `instLevel` and `instKeySig` those of two bounds of signature-redraw-floors, at arbitrarily large $\lambda$.

**Key generation and messages matter.** By `tableScheme`, one query of key generation for each message is enough for every level, for any number of signatures, with $v=1$. So the bound on $v$ fails if key generation is unbounded, or if messages are few.

**Dropping a hypothesis.** `BrokenVariants`, in the namespace `PlainSigFloors.Broken`, restates three bounds with one hypothesis dropped (`but_none` and `binomial_none` recover the originals). By `queries_needs` and `length_needs`, the statements of `polyQueries` and `polyLength` are false without the bound on key generation, the number of messages, completeness or the level, and false for one signature in place of $2^{\varepsilon\lambda}$. By `binomial_needs` and `part_a_needs`, part (a) is false without its hypothesis on key generation, messages or completeness. No such counterexample is given for the bound on the signer's queries or for fixed queries.

**The game has content.** In the game as written out, a scheme has no level $\lambda>0$ if a signature on one message is always valid for another (`replay_loses`) or one can be computed from the public key (`public_loses`), and a signature that the signer gave is no forgery (`signed_wins_nothing`). `CostPins` shows what a call to the signer or the oracle costs a forger.

## Finding one's way in the proofs

There are three parallel proofs, which reuse the same names for their own variants of the experiment. Each theorem imports at most one of them, and the first line of each proof module says which it belongs to.

| Proof | Its definitions | What rests on it |
|-|-|-|
| Query bounds | `ExperimentDefs` | (b), Corollary 4, Theorem 1(ii) and `polyQueries` |
| Length bounds | `ExperimentDefinitions` | (c), Theorems 2 and 21(ii), Corollary 22(i), `polyLength` and `polyAdaptive` |
| Query bounds for an arbitrary distribution of worlds | `WorldExperimentDefs` | (a), Corollary 3 and Theorem 1(i) |

In names and comments, a *floor* is a lower bound, a *call* is an oracle query, a *pool* is a batch, a *slot* holds one run, *camouflage* means decoys, and the *learner* computes the closure. The *Palm* lemmas play the part of the Mecke formula.
