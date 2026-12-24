# Lean for the lattice NIZK with no random oracle

These modules check parts of the soundness proof in [A concrete lattice NIZK with no random oracle](../../../notes/zero-knowledge/oracle-free-lattice-nizk.md). They prove the probe lemma and the algebra of extraction. They treat the decoder and the chain of games in the abstract. The assembly into Theorem 1, the noise bounds, the running times and zero knowledge are argued on paper, in the page.

## The probe lemma

`QaryPoisson.probe_bound_gen`, in `NearestPlaneDecoder.lean`, is the bound of Lemma 6 for any covariance Σ = rᵀr, with 0.394 in place of the probability's factor 0.39. It is reached through `ProbeExtraction.probe_bound`, which takes bounds on the Fourier coefficients as hypotheses, and `ProbeExtraction.probe_bound'`, which takes the Poisson formula. `QaryPoisson.qary` proves that formula.

`ProbeInstance.lean` adds that the multiplier is unique (`QaryPoisson.window_unique`). It also has two examples on the lattice qZ with q = 2^148, at the prototype's a, C and K. For y = q/2^17 the hypotheses hold, and `QaryPoisson.probe_at_prototype` is the bound that results. The vector y = q/2 is far from the lattice but 2y is not, and its phase never lands in a nonzero window (`QaryPoisson.half_escapes`).

## From a short solution to a witness

`RingExtraction.ext`, in `ExtractionRelation.lean`, is the conclusion of Lemma 7, for any list of triples and any ring with a coefficient basis. Its hypotheses, collected in `RingExtraction.Cond`, are the inequalities of condition (a), bounds on the public digits and the linear map, and a bound on the coefficients of a product. `RingExtraction.cs_neg` proves that last bound in Z[X]/(X^d+1).

`RingInstance.lean` derives the bound on the digits from their size (`RingExtraction.gop_of_digits`), which gives the constant in (a). `RingExtraction.cond_at_prototype` shows that the hypotheses hold at d = 8192, p = 65537, five balanced digits in base 2^30 and any q from 2^148 that is prime to p. It covers all strings and ciphertexts, all relations whose linear rows have norm at most 2^38, and norm bounds above those of the four sizes in Section G. Such digits exist for q up to 2^149 (`RingExtraction.ring_digits`). An honest encryption of one triple at q = 2^148 + 1 meets all the hypotheses of `ext` (`RingExtraction.ext_instance`).

`ExtractionIdentities.lean` states the two identities of Lemma 7 on their own, as `ProbeExtraction.star` and `ProbeExtraction.link`. `ProbeExtraction.delta_p` is the first identity at δ = p, for a triple that forces bits. It holds for φ = pm with any m, which illustrates why p must exceed the bound D on denominators.

## The decoder and the trapdoor

In `NearestPlaneDecoder.lean`, `TrapdoorDecoder.dec_ok` and `TrapdoorDecoder.decides` show that the extractor's decoder finds a close vector and decides whether one exists. They take as given a full-rank set of vectors of Λ⊥ with small Gram–Schmidt norms. `TrapdoorDecoder.trapdoor_basis` builds a basis from a gadget trapdoor, with Gram–Schmidt norms at most max(B_t + 1, Q/B_t^(κ−1)) times the largest norm of a column of [−E; I], or at most 1. A column's norm is at most γ_E. At the extractor's parameters the second term of the maximum is the larger, as it is in Lemma 5's B′, so this bound is at most Lemma 5's.

## The games

`SoundnessGames.games`, in `HybridGames.lean`, follows the chain of games for an abstract scheme. Each hop names a distinguisher, which is given the key without its secret, and the last step names an SIS solver (`SoundnessGames.last`). The hypotheses are the advantages of those seven distinguishers, the probability of the good event, the closeness of the assembled probe to a true Gaussian (*domination*), and the fact that the planted keys predict the challenge. The distinguishers test whether extraction fails and whether the good event holds. Because the page shows that they can do so efficiently with the trapdoor, their advantages are LWE advantages.

`SoundnessGames.dom`, in `GaussianDomination.lean`, derives domination from smoothing bounds, which it takes as hypotheses. `SoundnessGames.consts` and `SoundnessGames.sixteen` do the arithmetic behind the constant 16, for the smoothing that condition (o) gives. In `GameInstance.lean`, an attacker that wins by solving SIS on the last key meets all the hypotheses of `games`, with no loss but the guess of the multiplier. `SoundnessGames.direct_bound` applies `games` to this attacker and states the bound that results, and `SoundnessGames.sol_needs_norm` shows the norm bound at work.

## Names

The page's s and s′ are `s1` and `s2`. Its f′ and e′ are `f1` and `e1`, and its f and e are `f2` and `e2`. The multiplier υ is `u`, and the vector of bits is `dv`.
