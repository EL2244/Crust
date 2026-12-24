import Shared.Complexity.PolyTime.Search.Elimination
import Shared.Probability.Fourier.Degree
import SparseSearchToDecision.Main

/-!
# The definitions mean what they should

Small checks of resilience, girth, the hardness assumptions and pseudorandomness. Other theorems of the project serve
the same purpose: `isCover_iff_sum_eq_zero` (a `k`-cover is an even cover), `resilient_iff` and `girth_is_large`.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Filter Finset

variable {n m k t w : ℕ} {σ : ℝ}

/-! ## Resilience and girth -/

/-- The standard predicate `x₁ + x₂ + x₃ + x₄ x₅`. -/
def triSumAnd (z : Str 5) : F2 := z 0 + z 1 + z 2 + z 3 * z 4

/-- If two inputs are fixed, then one of the three summands is still free, and flipping it flips the output. -/
theorem triSumAnd_resilient : Resilient 2 triSumAnd := by
  intro I fixed small
  obtain ⟨i, summand, free⟩ : ∃ i ∈ ({0, 1, 2} : Finset (Fin 5)), i ∉ I :=
    exists_mem_notMem_of_card_lt_card (small.trans_lt (by decide))
  have flips (z : Str 5) : triSumAnd (z + Pi.single i 1) = triSumAnd z + 1 := by
    simp only [mem_insert, mem_singleton] at summand
    obtain rfl | rfl | rfl := summand <;> simp [triSumAnd] <;> ring
  have commutes (z : Str 5) : I.piecewise fixed (z + Pi.single i 1) = I.piecewise fixed z + Pi.single i 1 :=
    funext fun j => by
      by_cases hj : j ∈ I
      · simp [hj, ne_of_mem_of_not_mem hj free]
      · simp [hj]
  have symmetry := pr_unif_comp (law_add_right (Pi.single i 1 : Str 5)) fun z => triSumAnd (I.piecewise fixed z) = 1
  simp only [commutes, flips, F2.add_one_eq_one_iff, Law.pr_not] at symmetry
  rw [Balanced]
  linarith

/-- So the theorems apply to this predicate with `t = 3`, and with no larger `t`. -/
theorem triSumAnd_not_resilient : ¬Resilient 3 triSumAnd := fun resilient => by
  have balanced := resilient {0, 1, 2} 0 (by decide)
  have product (z : Str 5) : triSumAnd (({0, 1, 2} : Finset (Fin 5)).piecewise 0 z) = 1 ↔
      ∀ i ∈ ({3, 4} : Finset (Fin 5)), z i = 1 := by
    simp [triSumAnd, piecewise, F2.mul_eq_one_iff]
  rw [Balanced, Law.pr_congr _ product, unif_fun, Law.pr_pi_forall_mem _ _ fun _ (c : F2) => c = 1,
    prod_pair (by decide), pr_unif_eq] at balanced
  norm_num at balanced

/-- The outputs of a `(t - 1)`-resilient predicate are `w`-wise independent if the `t`-girth is greater than `w`. -/
theorem outputs_independent {P : Str k → F2} {G : Tuples n m k} (resilient : Resilient (t - 1) P)
    (girth : GirthAbove t w G) : (law (localFunction P G)).KWiseUniform w := by
  have sign (z : Str k) : bitSign (P z) = -2 * excess (deterministic P) z := by
    rw [excess, eq_unif_iff_pr_one.1 resilient.balanced, deterministic, Law.pr_pure, bitSign_zmod]
    split_ifs <;> norm_num
  refine Cube.kWiseUniform_iff.2 fun J nonempty small => ?_
  simp only [ex_law, Cube.chi, localFunction, sign, prod_mul_distrib, Law.ex_const_mul]
  exact mul_eq_zero_of_right _
    (resilient.correlationImmune.ex_prod_eq_zero (A := G) nonempty fun cover => (girth J cover).not_ge small)

/-- The conditions on `w` in part (b) of the theorems are met by `w = n ^ δ`. -/
theorem girthBound_power {δ : ℝ} (pos : 0 < δ) (small : δ < (t - 2 * σ) / (t - 2)) : GirthBound t σ (power · δ) :=
  ⟨by growth, δ, small, .of_forall fun n => power_le n δ⟩

/-- They are also met by the bound `r ⌊log n⌋` of Theorem 3.4. -/
theorem girthBound_subexponential {δ : ℝ} (pos : 0 < δ) (small : δ < (t - 2 * σ) / (t - 2)) :
    GirthBound t σ fun n => ⌈(n : ℝ) ^ δ⌉₊ * Nat.log 2 n := by
  obtain ⟨δ', above, below⟩ := _root_.exists_between small
  exact ⟨by growth, δ', below, by growth⟩

/-! ## The hardness assumptions are not refuted by guessing -/

/-- A solver that ignores the labels finds the key with probability at most `2 / 2 ^ n`. -/
theorem recoveryProb_blind_le (A : Law (Tuples n m k)) (η : ℝ) (guess : Tuples n m k → Law (Str n)) :
    recoveryProb A η (fun seen => guess seen.1) ≤ 2 / 2 ^ n := by
  have two_keys (y : Str n) : ((unif (Str n)).pr fun x => IsKey k x y) ≤ 2 / 2 ^ n :=
    calc _ ≤ (unif (Str n)).pr (· = y) + (unif (Str n)).pr (· = y - 1) :=
          Law.pr_le_add _ fun x key => key.imp Eq.symm fun complement => eq_sub_of_add_eq complement.2.symm
      _ = 2 / 2 ^ n := by simp [pr_unif_eq, div_eq_mul_inv, two_mul]
  simp only [recoveryProb, plantedLocal, Law.ex_bind, Law.ex_map, Law.ex_const]
  exact A.ex_le_const fun G =>
    (Law.ex_comm (unif (Str n)) (guess G) fun x y => ind (IsKey k x y)).trans_le (Law.ex_le_const _ two_keys)

/-- At the noise rate 1/2 the labels are useless. -/
theorem recoveryProb_pure_noise_le (A : Law (Tuples n m k)) (two : 2 ≤ n) (solver : Samples n m k → Law (Str n)) :
    recoveryProb A (1 / 2) solver ≤ 1 / 2 := by
  have uniform (z : Str k) : noisyXor (1 / 2) z = unif F2 := by
    rw [noisyXor, bernoulliBit_half]
    exact law_add_left _
  calc recoveryProb A (1 / 2) solver
      = recoveryProb A (1 / 2) fun seen => ((unif F2).iid _).bind fun y => solver (seen.1, y) := by
        simp only [recoveryProb, plantedLocal, uniform, Law.ex_bind, Law.ex_map, Law.ex_const, Law.pr_bind]
    _ ≤ 2 / 2 ^ n := recoveryProb_blind_le A _ fun G => ((unif F2).iid _).bind fun y => solver (G, y)
    _ ≤ 2 / 2 ^ 2 := div_le_div_of_nonneg_left zero_le_two (by norm_num) (pow_le_pow_right₀ one_le_two two)
    _ = 1 / 2 := by norm_num

/-- So at that rate the search problem is hard for circuits of every size. -/
theorem searchHard_of_pure_noise (A : Ensemble k σ) (S : ℕ → ℕ) : SearchHardFor A (fun _ => 1 / 2) S :=
  (eventually_ge_atTop 2).mono fun n two _ _ _ => recoveryProb_pure_noise_le (A n) two _

/-- It is hard for machines too. -/
theorem uniformlySearchHard_of_pure_noise (A : Ensemble k σ) : UniformlySearchHard A fun _ => 1 / 2 :=
  fun _ _ => (eventually_ge_atTop 2).mono fun n two _ => recoveryProb_pure_noise_le (A n) two _

/-- An inverter that ignores the outputs gets even a single output right with probability only 1/2. -/
theorem inversion_blind_le [NeZero n] {P : Str k → F2} (balanced : Balanced P) (large : 2 * k ^ 2 ≤ n) (pos : 0 < m)
    (guess : Tuples n m k → Str n) : inversionProb (distinctTuples n m k) P (fun seen => guess seen.1) ≤ 1 / 2 := by
  refine Law.ex_le_const_support _ fun G possible => ?_
  have distinct := injective_of_possible large possible ⟨0, pos⟩
  have inputs : (law fun (x : Str n) j => x (G ⟨0, pos⟩ j)) = unif (Str k) := by
    rw [law, unif_fun, unif_fun]
    exact Law.pi_map_comp _ distinct
  have output : (law fun x => localFunction P G x ⟨0, pos⟩) = unif F2 :=
    (law_comp inputs P).trans (resilient_zero_iff.2 balanced).balanced
  calc _ ≤ (unif (Str n)).pr fun x => localFunction P G x ⟨0, pos⟩ = localFunction P G (guess G) ⟨0, pos⟩ :=
        Law.pr_mono _ fun x preimage => by rw [preimage]
    _ = 1 / 2 := by rw [pr_eq_of_unif output, ZMod.card, Nat.cast_ofNat]

/-! ## The assumptions and the conclusions fail where they should -/

/-- The parity function. -/
abbrev parity (z : Str k) : F2 := ∑ j, z j

/-- The matrix of the parities. -/
def parityMatrix (G : Tuples n m k) : Matrix (Fin m) (Fin n) F2 := .of fun i v => ∑ j, if G i j = v then 1 else 0

theorem parityMatrix_mulVec (G : Tuples n m k) (x : Str n) : (parityMatrix G).mulVec x = localFunction parity G x := by
  funext i
  simp only [parityMatrix, localFunction, Matrix.mulVec, dotProduct, Matrix.of_apply, sum_mul]
  rw [sum_comm]
  simp

/-- Gaussian elimination. -/
def eliminate (seen : Samples n m k) : Str n := (genInverse (parityMatrix seen.1)).mulVec seen.2

theorem eliminate_inverts (G : Tuples n m k) (x : Str n) :
    localFunction parity G (eliminate (G, localFunction parity G x)) = localFunction parity G x := by
  simp only [← parityMatrix_mulVec]
  exact mulVec_genInverse _ ⟨x, rfl⟩

/-- The test that accepts if elimination finds a key that gives all the labels. -/
def consistent (seen : Samples n m k) : F2 := if (parityMatrix seen.1).mulVec (eliminate seen) = seen.2 then 1 else 0

/-- Both take polynomial time, and have circuits of polynomial size. -/
theorem elimination_is_efficient (one_le : 1 ≤ σ) :
    let both (n : ℕ) (seen : Samples n (power n σ) k) := (eliminate seen, consistent seen)
    Efficient both ∧ ∃ c : ℕ, ∀ᶠ n in atTop, HasCirc (both n) (n ^ c) := by
  have fast : Efficient fun (p : ℕ × ℕ) (seen : Samples p.1 p.2 k) => (eliminate seen, consistent seen) := by
    have field : PField (ext enc fun p : ℕ × ℕ => Samples p.1 p.2 k) fun _ => F2 := .const F2
    unfold consistent eliminate parityMatrix
    efficient
  have labels : PTime (ext enc fun n => Samples n (power n σ) k) fun p => p.2.2 := by ptime
  have length : PTime (ext enc fun n => Samples n (power n σ) k) fun p => power p.1 σ := .of_listed_fin labels.listed
  have few := polyBounded_power (zero_le_one.trans one_le)
  obtain ⟨size, polynomial, circuits⟩ :
      PolySize fun n (seen : Samples n (power n σ) k) => (eliminate seen, consistent seen) :=
    .of_advice (power · σ) (pbound_of_polyBounded few).size_enc_nat fun e hn hm =>
      ⟨fast.call (n := fun p : Σ n, Samples n (power n σ) k => (p.1, power p.1 σ)) (x := fun p => p.2) (by ptime) .var,
        by ptime, by ptime⟩
  obtain ⟨c, small⟩ := Shared.polyBounded_iff_eventually.1 polynomial
  exact ⟨efficient_iff.2 (fast.call (n := fun p : Σ n, Samples n (power n σ) k => (p.1, power p.1 σ))
    (x := fun p => p.2) (PTime.self.weaken.pair length) .var), c, small.mono fun n => (circuits n).mono⟩

/-- Parity without noise is not one-way. -/
theorem parity_not_oneWay (A : Ensemble k σ) (one_le : 1 ≤ σ) : ¬IsOneWay A parity := fun oneWay => by
  obtain ⟨-, c, small⟩ := elimination_is_efficient (k := k) one_le
  obtain ⟨n, hard, small, pos⟩ := ((oneWay c).and (small.and (eventually_ge_atTop 1))).exists
  have : NeZero n := ⟨by omega⟩
  have rarely := hard eliminate ((IsProj.fst .id).comp_circ small)
  simp only [eliminate_inverts, Law.pr_true, Law.ex_const] at rarely
  norm_num at rarely

/-- Without noise, and with many more samples than bits, the test has advantage at least 7/8 on every law of
hypergraphs. -/
theorem le_labelAdvantage_consistent (A : Ensemble k σ) (one_lt : 1 < σ) :
    ∀ᶠ n in atTop, ∀ [NeZero n], 7 / 8 ≤ labelAdvantage (A n) (noisyXor 0) (deterministic consistent) := by
  have noiseless : (noisyXor 0 : Predicate k) = deterministic parity := funext fun z => by
    simp [noisyXor, bernoulliBit, deterministic]
  filter_upwards [eventually_union_bound_small one_lt one_half_pos] with n unlikely _
  have always : ((planted (A n) (noisyXor 0)).bind (deterministic consistent)).pr (· = 1) = 1 := by
    have accepts (G : Tuples n (power n σ) k) (x : Str n) : consistent (G, fun i => parity fun j => x (G i j)) = 1 :=
      ite_eq_left ((parityMatrix_mulVec ..).trans (eliminate_inverts G x))
    simp [noiseless, planted, plantedLocal, deterministic, Law.pi_pure, Law.ex_bind, Law.ex_map, accepts, Law.pr_pure]
  have rarely : (((A n).prod (unif _)).bind (deterministic consistent)).pr (· = 1) ≤ 1 / 8 := by
    refine le_trans (Law.pr_mono ((A n).prod (unif _)) (E := fun seen => consistent seen = 1) fun seen accepts => ?_)
      ((pr_uniform_explained_le (A n) parity one_half_pos.le).trans unlikely)
    have solves : localFunction parity seen.1 (eliminate seen) = seen.2 := by
      rw [← parityMatrix_mulVec]
      exact by_contra fun fails => zero_ne_one ((ite_eq_right fails).symm.trans accepts)
    exact ⟨eliminate seen, by rw [Explains, add_halves]; simp [solves]⟩
  rw [labelAdvantage, advantage, always]
  linarith [le_abs_self (1 - (((A n).prod (unif _)).bind (deterministic consistent)).pr (· = 1))]

/-- The conclusions of the theorems need the hardness of search. Without noise a circuit and a machine have constant
advantage, however the hypergraph is conditioned. -/
theorem not_looksRandom_without_noise (A : Ensemble k σ) (one_lt : 1 < σ) :
    ¬LooksRandom A (fun _ => noisyXor 0) (WithAdvantage fun _ => 1 / 2) ∧
      ¬UniformlyLooksRandom A (fun _ => noisyXor 0) fun _ => 1 / 2 := by
  obtain ⟨fast, c, small⟩ := elimination_is_efficient (k := k) one_lt.le
  have large := le_labelAdvantage_consistent A one_lt
  refine ⟨fun random => ?_, fun random => ?_⟩
  · obtain ⟨n, random, large, small, pos⟩ := ((random c).and (large.and (small.and (eventually_ge_atTop 1)))).exists
    have : NeZero n := ⟨by omega⟩
    linarith [large.trans (pseudorandomGiven_planted_iff.1 random _ ((IsProj.snd .id).comp_circ small))]
  · have machine : PPT fun n => deterministic (consistent (n := n) (m := power n σ) (k := k)) :=
      ppt_iff.2 (.pure (efficient_iff.1 fast).snd)
    obtain ⟨n, random, large, pos⟩ := ((random _ machine).and (large.and (eventually_ge_atTop 1))).exists
    have : NeZero n := ⟨by omega⟩
    linarith [large.trans random]

/-- So by Theorem 3.2, the search problem without noise is not hard at any exponent above 1, for circuits or for
machines. -/
theorem not_searchHard_without_noise (three : 3 ≤ k) (one_lt : 1 < σ) :
    ¬SearchHard (hypergraphs k σ) (fun _ => 0) ∧ ¬UniformlySearchHard (hypergraphs k σ) fun _ => 0 := by
  have range : (1 : ℝ) < k / 2 := by linarith [(Nat.cast_le (α := ℝ)).2 three, (Nat.cast_ofNat : ((3 : ℕ) : ℝ) = 3)]
  obtain ⟨τ, above, within⟩ := exists_rat_btwn (lt_min one_lt range)
  obtain ⟨smaller, below⟩ := lt_min_iff.1 within
  obtain ⟨γ, γ_pos, rfl⟩ : ∃ γ > 0, σ = τ + γ := ⟨σ - τ, sub_pos.2 smaller, by ring⟩
  obtain ⟨circuits, machines⟩ := not_looksRandom_without_noise (hypergraphs k τ) above
  have rate := noiseRate_const γ_pos le_rfl one_half_pos
  have weak (C : ℝ) : ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ (2 * τ - k : ℝ) ≤ 1 / 2 := by growth
  refine ⟨fun hard => circuits fun c => ?_, fun hard => machines fun D fast => ?_⟩
  · obtain ⟨C, random⟩ := sparse_lpn_theorem k τ γ above.le below γ_pos
    filter_upwards [(random _ rate hard).1 c, weak C] with n random weak _ D small using (random D small).trans weak
  · obtain ⟨C, random⟩ := sparse_lpn_uniform k τ γ above.le below γ_pos
    filter_upwards [(random _ rate hard).1 D fast, weak C] with n random weak _ using random.trans weak

/-- Part (b) needs its condition on the girth. Without it, a circuit and a machine have noticeable advantage. -/
theorem not_negligible_without_girth {η : ℝ} (one_le : 1 ≤ σ) (below : σ < k / 2) (nonneg : 0 ≤ η)
    (lt_half : η < 1 / 2) :
    ¬LooksRandom (hypergraphs k σ) (fun _ => noisyXor η) Polynomially ∧
      ¬UniformlyLooksRandom (hypergraphs k σ) (fun _ => noisyXor η) fun n => 1 / n ^ k := by
  obtain ⟨c, pos, tight⟩ := sparse_lpn_tight k σ one_le below
  obtain ⟨fast, e, small⟩ := compare_twins_is_efficient k univ σ one_le
  obtain ⟨θ, θ_pos, hθ⟩ : ∃ θ > 0, θ = c * (1 - 2 * η) ^ 2 := ⟨_, mul_pos pos (pow_pos (by linarith) 2), rfl⟩
  have gap : ∀ᶠ n : ℕ in atTop, (1 / n ^ k : ℝ) < θ * (n : ℝ) ^ (2 * σ - k) := by growth
  have noticeable : ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], (1 / n ^ k : ℝ) <
      labelAdvantage (hypergraphs k σ .distinct n) (noisyXor η) (deterministic (compareTwins univ)) := by
    filter_upwards [tight, gap] with n tight gap _
    exact gap.trans_le (hθ ▸ tight η nonneg lt_half.le)
  refine ⟨fun random => ?_, fun random => ?_⟩
  · obtain ⟨n, random, noticeable, small, one_le⟩ :=
      ((random (e + k)).and (noticeable.and (small.and (eventually_ge_atTop 1)))).exists
    have : NeZero n := ⟨by omega⟩
    have bound := pseudorandomGiven_planted_iff.1 random _
      (small.mono (Nat.pow_le_pow_right one_le (Nat.le_add_right e k)))
    refine noticeable.not_ge (bound.trans (one_div_le_one_div_of_le (by positivity) ?_))
    exact_mod_cast Nat.pow_le_pow_right one_le (Nat.le_add_left k e)
  · have machine : PPT fun n => deterministic (compareTwins (n := n) (m := power n σ) (univ : Finset (Fin k))) :=
      ppt_iff.2 (.pure (efficient_iff.1 fast))
    obtain ⟨n, random, noticeable, one_le⟩ := ((random _ machine).and (noticeable.and (eventually_ge_atTop 1))).exists
    have : NeZero n := ⟨by omega⟩
    exact noticeable.not_ge random

end SparseSearchToDecision
