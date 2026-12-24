# Stating the proximity bound in ten lines of Lean

This is the Lean for [the page of the same name](../../../notes/systems/trusting-proximity-bound.md). It restates the one-round bound of the polynomial-multiplier test with Mathlib's definitions alone, for multipliers made of powers of the seeds and $A\ge k+3r$. It also writes out three verifiers that use the test. It builds on [the test's own development](../../short-proofs/reed-solomon-polynomial-multipliers/README.md) and on [the one for folded openings](../../short-proofs/folded-tower-openings/README.md).

In names and comments, a *leaf* is a wallet proof, the *seal* is [the masked block proof](../../../notes/recursion/masked-wallet-aggregation.md), and a *coin* is a challenge. The *level below* a last level is the one before it. The recursive shapes Z, S, W and D are Pool, Seal, Big and Mid of [the self-verifying proof](../../../notes/recursion/self-verifying-proof-format.md).

## The bound

- `plain_power_bound` (PowerBound.lean) counts the bad tuples of seeds, for $A\ge k+2r+1$ and $A\ge k+3r$. Start here.
- `mathlib_power_bound` adds uniqueness of the fractions. Its statement is in ProximityChecks/MathlibPowerBound.lean, which imports only Mathlib.
- `row_digits` (StatedBits.lean) checks the errors of the wallet and recursive proofs to a hundredth of a bit, counting the bits of grinding in the rounds after the seeds, and `row_digits_tight` shows that one more hundredth fails in the round of seeds. The verifier theorems use whole bits.
- `plain_pair_agreement_count` (PairAgreement.lean) restates the count behind a fold in the same way. Under its conditions on the parameters, it bounds how many $y$ make $u_0+yu_1$ agree with a polynomial of degree below $k$ on a set of at least $a$ points where $u_0$ and $u_1$ do not both agree with such polynomials.

## The verifiers

**Wallet proofs** (Leaf.lean, LeafRows.lean, Radix.lean). `leaf_built` gives round-by-round knowledge soundness at four sizes, assuming that the inner protocol is sound for fixed tables (`S1`). `Leaf.honest` shows that the honest prover passes with any mask, if $\zeta$ lies outside $K$ and the inner protocol accepts its message $h$.

**Recursive proofs** (RecursiveLevels.lean, TowerJoin.lean). `recursive_Z`, `recursive_S`, `recursive_W` and `recursive_D` treat the four last levels. They assume that the level is knowledge sound when its table is sent in the clear (`hc`). `recursive_ends_tower` discharges `hc`, and shows that these levels meet `Tower.OK`, the hypothesis of the theorem on folded openings. It assumes that the level before batches its checks soundly (`Merge`), and that its $t$ query points all fall in any fixed set $T$ with probability at most $(\lvert T\rvert/n)^t$ (`Spread`). It also assumes a layout that carries its linear claims over (`hE`, which `hE_true` meets for every linear layout). `recursive_upper` checks the arithmetic of the five earlier levels.

**The block proof** (SealLastLevel.lean, SealEndsTower.lean, ProximityChecks/ModuloFactor.lean). `seal_rows` treats the last level at 19 sizes, assuming bad sets against a false table (`S1`) and against a vanishing fold (`S2`). `sealLast_complete` gives completeness of this level alone, if the inner protocol accepts the honest fold. Given `Merge`, `hE` and a level before whose challenge is a plain list of domain points (`hq`), `seal_valid` discharges `S1` and `S2` and extracts a valid row of the level before. `seal_ends_tower` gives `Tower.OK` if that level also meets `Spread`.

The block proof draws a point by reducing a number below $M=2^{64}$ modulo the domain's size $N$. This fails `Spread` unless $N$ divides $M$ (`spread_false_t`), and $N$ divides $M$ at only nine of the 51 earlier levels described next (`seal_upper_sizes`). But it raises the probability of $t$ points by a factor of at most $(1+N/M)^t$ (`mod_weight`). In SealUpperLevels.lean, `seal_upper` and `seal_upper_biased` check that the error formulas of the earlier levels reach 132 bits, with grinding and this factor counted. Each of the 19 sizes has two or three such levels, 51 in all. For these Lean checks the arithmetic level by level, and does not compose them into one protocol.

## Checks on the statements

- `leaf_exists` and `recursive_exists` construct the fields and domains at each size.
- `plain_power_bound_bad` exhibits a bad tuple. `premise_can_hold`, `conclusion_can_fail` and `first_round_not_free` do the like for the test's own statement.
- `leaf_built_closed`, `four_closed` and `seal_closed` meet the hypotheses at all 27 sizes, with toy inner protocols and layouts. Their statements fix the sizes of the fields, domains and strata, and leave no set of challenges empty. `leaf_first_size` (LeafInstance.lean) is one leaf at the first size that meets the hypotheses of both `leaf_built` and `leaf_not_free`. `leaf_closed` adds up the round errors when the merged claim is checked directly, and `below_exists` meets the hypotheses of `seal_valid` at each of the 51 earlier levels.
- `Z_closed` applies the theorem on folded openings to Pool, over any fields of the sizes that `recursive_exists` constructs. `IsPool` fixes the sizes of both levels, points drawn by strata, the parameters that `recursive_upper` checks, a merge by powers, and a bijective layout with weights that meet `hE`. Such towers exist, and each is round-by-round knowledge sound for a linear claim on its table.
- `leaf_not_free`, `refusing_not_free` and `familyLast_not_free` give instances whose conclusion fails for the empty relation. So `S1` cannot be dropped from `leaf_built`, nor `hc` from the recursive theorems or from the test's `familyLast`, from which they are derived.
- `claimOf_iff` shows that the claim tested by a recursive last level holds exactly when the claim left by the sum rounds does.
- `familyLast_premise` meets `hc` with a bare linear claim, and `hE_false` shows why three rows are packed into one before `hE` is asked for.
- `reading_free_for_search` shows why the verifier theorems name their extractors: one that already holds a witness meets the conclusion with no hypothesis.
- `grinding_format` and `accepts_happens` concern the test's non-interactive theorem. A format that grinds as it assumes exists, and its accepting event is not empty.
- `rbr_void` shows that round-by-round soundness is vacuous at an error label of 1, or at an empty set of challenges or messages.
- ProximityChecks/DefinitionClosure.lean prints the definitions behind the main statements.

## The model

All protocols are interactive. Rows are fixed before the seeds, which are uniform and independent. Fields are given only by their sizes and degrees, messages are polynomials rather than bytes, and hints are replaced by their true values. Hashing, grinding, running time and erasures are not modeled.

## Scripts

Run these with python3. The round errors at the 27 sizes are printed by [a script in the code folder](../../../code/systems/trusting-proximity-bound/README.md).

- tools/leaf_fields.py checks that the wallet proof's concrete fields meet the abstract hypotheses.
- tools/modulo_points.py computes the bits lost by reducing 64-bit numbers modulo the domain's size. The loss is below $2\cdot 10^{-10}$ bit at the 51 levels above, and at ten levels of batch proofs whose sizes are written in the script.
