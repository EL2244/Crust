# Cubic constraints for addition, and the short ring switch

This folder checks the algebra of Sections 6 and 7 of [Hash-based proofs on plain hash calls](../../../notes/short-proofs/plain-hash-calls.md). All names are in the namespace `HashRowRounds`. The sources say *row* for a constraint and *coin* for a challenge.

A round *has degree* $d$ if, whatever the prover sends, a false claim stays false for all but at most $d$ values of the challenge. The soundness theorems below are statements of this kind, round by round, for one fixed table.

## Constraints for addition

- `block`: for $w>0$, the $w$ constraints of one three-term sum hold exactly when $o=a+b+m \bmod 2^w$. `block2_bv` is the same for a two-term sum of bit vectors.
- `row_needed`: no constraint can be dropped. For each one, some false value of $0+0+0$ fails it and passes all the others.
- `steps`: if the constraints hold along a list of half-steps of BLAKE3's mixing function, then applying the claimed sums gives the same state as running the half-steps. `steps_complete`: every list of half-steps has sums that meet the constraints.
- `shift_identity` and `shift_iff`: when constraint $n$ is weighted by $x^n$ for a nonzero $x$, its product of bits from position $n+1$ can be moved to position $n$, provided that $P$ vanishes at both ends. If the powers of $x$ are independent over $`\mathbb{F}_2`$, the weighted sum vanishes exactly when every constraint holds.
- `word`: if the first $2w$ powers of $x$ are independent, the weighted sum for two sums packed in one word vanishes exactly when both are right. `word_field` gives such an $x$ in $\mathrm{GF}(2^{64})$ for $w=32$.

## The rounds that check them

- `fixed_coins`: for $x\ne 1$, the fixed challenges $x^{2^e}/(1+x^{2^e})$ weigh constraint $n$ by a nonzero constant times $x^n$.
- `prods_sound` and `prods_complete`: the last round, with challenge $\alpha$, has degree 10 and passes an honest prover. `cubic_complete`, `fold_factor` and `pad_weight` are the identities behind a cubic round, the fold's factor and the weight of the first message's pads.
- `front_sound` and `front_complete`: on a domain of 64 points, with polynomials of degree at most 63, the joined rounds keep the claim false if the combined check is nonzero somewhere on the domain, and pass an honest prover if it is zero everywhere there.
- `falseRowBound`: take 64 independent powers of $x$, a domain and polynomials as in the item above, and, at one point of the domain, a group of constraints whose forms $A,B,C,P,Q$ are bits, with $P$ zero at both ends, as they are for any table of bits in the page's layout. Then a false bit constraint, or a false packed constraint of lanes 1 or 2, makes the claim false for all but $3\cdot 2^{\nu}$ values of the first challenge, where $2^{\nu}$ is the number of groups of 64 constraints (the page's $2^{b+2}$). It then stays false through rounds of degrees 189, 3 and 10. `false_row_rounds_complete` is the converse for an honest prover.

## The short switch

- `table_sound` and `table_complete`: take a finite field of characteristic 2, a table of words with bit coefficients, and an inverse of the trace matrix $\mathsf{H}$. Then $m$ rounds of degree 2 and $m$ of degree 1 turn a false claim on the bits into a false claim on the words, and an honest prover turns a true one into a true one. The verifier uses the true value $v_1$. The page has $m=6$, and its $\Xi_n$ is `Lam` here.
- `hankel` and `dual_sum` are the identities that these use. `from_sent` writes each $\langle\mathsf{t}^{2^n},W\rangle$ as a function of $s'$.

## The fields

- `modulus`: a root $x$ of $X^{64}+X^4+X^3+X+1$ meets both hypotheses above. Its first 64 powers are independent over $`\mathbb{F}_2`$, and $\mathsf{H}$ has an inverse with entries 0 and 1. `root_192` gives such a root in $\mathrm{GF}(2^{192})$.
- `dual_of_basis`: such an inverse exists for any power basis of dimension $2^m$ mapped into the field.

## Witnesses

`Witnesses.lean` tests the definitions. Run along BLAKE3's schedule, 112 half-steps give the hashes of the empty string and of `abc` (`blake3_empty`, `blake3_abc`). In a field of more than 189 elements the games of soundness and completeness exclude each other (`front0_excl`). In $\mathrm{GF}(2^{192})$, `falseRowBound` for one group of 64 constraints, zero pads and one false bit constraint holds (`frb_true`), and is false if $P$ may be nonzero at either end (`no_top_false`, `no_bottom_false`), and `table_sound` is false for coefficients that are not bits (`no_bits_false`).

## What is not modeled

Only the pads of the round that sends the factors enter the joined rounds. Terms that ride along with a claim enter the single rounds and the short switch, but not the joined rounds. Hiding, the bookkeeping of pads, the unpacking of lanes 1 and 2, the hashing of the transcript and the verifier's code are not modeled.
