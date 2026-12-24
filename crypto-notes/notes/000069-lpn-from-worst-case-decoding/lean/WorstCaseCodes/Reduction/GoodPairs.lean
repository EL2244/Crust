import Shared.Probability.Concentration.Binomial
import WorstCaseCodes.Reduction.Notions

/-!
# A random pair is good (Lemma 3.8)

An error that slips past a detector of level `l` makes `ω⁻ˡ` times more noise, but only a share of about `ωˡ` of the errors
slip past. So the sums are about as quiet in every state as they were at the start. And a position is seldom flagged, so
few positions would refuse a new weak spot, so few are skipped.
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography Finset Matrix

variable {h : ℕ} {P : Params h} {solver : Solver P.k P.m} {σ : State P} {τ d : ℝ}

/-! ## The weight -/

/-- The error is seldom twice as heavy as its mean. -/
theorem pr_heavy_le (hP : P.InRange) : (P.noise.pr fun e => 2 * P.w < hammingNorm e) ≤ 1 / P.w := by
  have w_pos := hP.w_pos
  have tail := (binomial P.n P.η).chebyshev_upper (fun t : ℕ => (t : ℝ)) w_pos
  rw [ex_binomial_cast P.η_nonneg hP.η_le_one, variance_binomial P.η_nonneg hP.η_le_one, ← mul_assoc, mul_comm _ P.η,
    ← Params.w] at tail
  rw [Params.noise, pr_bernoulli_hammingNorm P.η_nonneg hP.η_le_one fun t => 2 * P.w < t, Fintype.card_fin]
  refine (Law.pr_mono _ fun t heavy => by linarith).trans (tail.trans ?_)
  rw [div_le_div_iff₀ (by positivity) w_pos]
  linarith [mul_nonneg (sq_nonneg P.w) P.η_nonneg]

/-! ## One position -/

/-- Equation (3.3). A detector seldom overlooks an error, because it is odd and seldom reports one. -/
theorem Params.IsDetector.pr_overlooks_le {D : Str P.k → Law F2} {i : Fin P.n} {ξ : ℝ} (hD : P.IsDetector D i ξ)
    (hP : P.InRange) : (P.noise.ex fun y => (D (P.G *ᵥ y)).pr fun b => y i = 1 ∧ b ≠ 1) ≤ 2 * P.η * ξ := by
  have η_nonneg := P.η_nonneg
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hD.quiet (by positivity))
  rw [← Law.ex_const_mul]
  refine (Law.ex_pi_update _ i _).trans_le (le_trans (Law.ex_mono _ fun y => ?_) (Law.ex_pi_update _ i _).ge)
  have flip : P.G *ᵥ Function.update y i 1 = P.G *ᵥ Function.update y i 0 + fun a => P.G a i := by
    have split : Function.update y i 1 = Function.update y i 0 + Pi.single i 1 :=
      funext fun j => by by_cases same : j = i <;> simp [same]
    rw [split, mulVec_add, mulVec_single_one, col_apply']
  simp only [ex_bernoulliBit η_nonneg hP.η_le_one, flip, hD.odd _, Law.pr_map, Function.update_self, true_and, ne_eq,
    F2.add_one_eq_one_iff, not_not, zero_ne_one, false_and, Law.pr_false]
  generalize D (P.G *ᵥ Function.update y i 0) = μ
  have half : 0 ≤ 1 - 2 * P.η := by linarith [hP.η_le_ω, hP.ω_small]
  linarith [mul_nonneg (mul_nonneg η_nonneg half) (μ.pr_nonneg (· = 1)),
    mul_nonneg (sq_nonneg P.η) (μ.pr_nonneg (¬· = 1))]

private theorem pr_pairs_at (i : Fin P.n) (E : Str P.n → F2 → Prop) :
    ((σ.pairs solver).pr fun pair => E pair.1 (pair.2 i)) = P.noise.ex fun e => ((σ i).detect solver (P.G *ᵥ e)).pr (E e) :=
  P.noise.ex_congr fun e => Law.pr_pi_apply (fun i => (σ i).detect solver (P.G *ᵥ e)) i (E e)

private theorem pr_pairs_fst (E : Str P.n → Prop) : ((σ.pairs solver).pr fun pair => E pair.1) = P.noise.pr E :=
  congrArg (·.pr E) (by simp [State.pairs] : (σ.pairs solver).map Prod.fst = P.noise)

private theorem pr_error (hP : P.InRange) (i : Fin P.n) : ((σ.pairs solver).pr fun pair => pair.1 i = 1) = P.η :=
  (pr_pairs_fst (· i = 1)).trans (hP.pr_noise_apply i)

/-- An error at a position of level `l` goes unflagged with probability about `ωˡ`. -/
theorem State.Valid.pr_overlooked_le (valid : σ.Valid solver) (hP : P.InRange) (i : Fin P.n) :
    ((σ.pairs solver).pr fun pair => pair.1 i = 1 ∧ pair.2 i ≠ 1) ≤ 2 * P.η * (B h * P.ω ^ (σ i).level.val) := by
  by_cases bottom : (σ i).level = 0
  · have one_le : (1 : ℝ) ≤ B h := Nat.one_le_cast.2 (by rw [B, K]; omega)
    refine ((Law.pr_mono _ fun _ => And.left).trans_eq (pr_error hP i)).trans ?_
    rw [bottom, Fin.val_zero, pow_zero]
    linarith [mul_le_mul_of_nonneg_left one_le P.η_nonneg, P.η_nonneg]
  · exact (pr_pairs_at i fun e b => e i = 1 ∧ b ≠ 1).trans_le (((valid i).detector bottom).pr_overlooks_le hP)

theorem State.Valid.pr_flagged_le (valid : σ.Valid solver) (hP : P.InRange) (i : Fin P.n) :
    ((σ.pairs solver).pr fun pair => pair.2 i = 1) ≤ B h * P.ω := by
  have ω_pos := hP.ω_pos
  rw [pr_pairs_at i fun _ b => b = 1]
  by_cases bottom : (σ i).level = 0
  · refine P.noise.ex_le_const fun e => le_of_eq_of_le (Law.pr_eq_zero (Law.pi _) fun bits => ?_) (by positivity)
    have none : (σ i).voters.length = 0 := congrArg List.length ((valid i).no_voters bottom)
    have silent := hammingNorm_le_card_fintype.trans_eq (Fintype.card_fin _) (a := hammingNorm bits)
    exact ne_of_eq_of_ne (ite_eq_right (by omega)) zero_ne_one
  · exact ((valid i).detector bottom).quiet.trans (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one ω_pos.le (by linarith [hP.ω_small]) (Fin.val_ne_of_ne bottom)) (Nat.cast_nonneg _))

/-! ## The noise -/

/-- A bound on the noise that position `i` causes, unless it is uniform in the sums: that of `J` layers if it is in error,
and that of all its layers if the error is overlooked. -/
private def damage (σ : State P) (e Φ : Str P.n) (i : Fin P.n) : ℝ :=
  (if e i = 1 then P.J * P.η else 0) + if e i = 1 ∧ Φ i ≠ 1 then P.layers (σ i).level * P.η else 0

private theorem damage_nonneg (e Φ : Str P.n) (i : Fin P.n) : 0 ≤ damage σ e Φ i := by
  have := P.η_nonneg
  unfold damage
  split_ifs <;> positivity

private theorem sumNoise_le_damage (hP : P.InRange) {e Φ : Str P.n}
    (caught : ¬∃ i, (σ i).level = Fin.last h ∧ e i = 1 ∧ Φ i ≠ 1) : P.sumNoise e (σ.trust Φ) ≤ ∑ i, damage σ e Φ i := by
  have meets (v : Str P.n) (wrong : v ⬝ᵥ e = 1) : ∃ i, v i = 1 ∧ e i = 1 := by
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (ne_of_eq_of_ne wrong one_ne_zero)
    exact ⟨i, F2.mul_eq_one_iff.1 (F2.eq_one_of_ne_zero hi)⟩
  have joins {l : Fin (h + 1)} (low : l ≠ Fin.last h) : (P.coordinate l 0).pr (· = 1) ≤ P.layers l * P.η := by
    simpa [Params.coordinate, low, pr_bernoulliBit P.η_nonneg hP.η_le_one] using
      pr_nsmul_eq_one_le (bernoulliBit P.η) (P.layers l)
  refine ((Law.pr_mono _ meets).trans (Law.pr_exists_le _ _)).trans (sum_le_sum fun i _ => ?_)
  rw [Params.sums, Law.pr_pi_apply _ i fun b => b = 1 ∧ e i = 1]
  by_cases error : e i = 1
  · by_cases flagged : Φ i = 1
    · simpa [damage, State.trust, error, flagged, Params.layers] using joins (l := 0) (Fin.ne_of_val_ne hP.h_pos.ne)
    · simpa [damage, State.trust, error, flagged] using le_add_of_nonneg_of_le (mul_nonneg P.J.cast_nonneg P.η_nonneg)
        (joins fun top => caught ⟨i, top, error, flagged⟩)
  · simp [damage, error]

/-- The extra layers and the rarity of overlooked errors cancel. -/
private theorem ex_damage_le (valid : σ.Valid solver) (hP : P.InRange) (i : Fin P.n) :
    ((σ.pairs solver).ex fun pair => damage σ pair.1 pair.2 i) ≤ (2 * B h + 1) * (P.J * P.η ^ 2) := by
  have cancel : P.ω ^ (σ i).level.val * P.layers (σ i).level = P.J := by
    have N_pos : (0 : ℝ) < P.N := Nat.cast_pos.2 hP.N_pos
    rw [Params.ω, Params.layers, _root_.one_div_pow]
    push_cast
    field_simp
  simp only [damage, Law.ex_add, Law.ex_ite, pr_error hP]
  linear_combination mul_le_mul_of_nonneg_right (valid.pr_overlooked_le hP i)
    (mul_nonneg (P.layers (σ i).level).cast_nonneg P.η_nonneg) + 2 * B h * P.η ^ 2 * cancel

theorem State.Valid.pr_noisy_le (valid : σ.Valid solver) (hP : P.InRange) (hτ : 0 < τ) :
    ((σ.pairs solver).pr fun pair => τ < P.sumNoise pair.1 (σ.trust pair.2)) ≤
      2 * B h / P.w + (2 * B h + 1) * (P.J * P.w * P.η) / τ := by
  have η_nonneg := P.η_nonneg
  have ω_pos := hP.ω_pos
  have top : ((σ.pairs solver).pr fun pair => ∃ i, (σ i).level = Fin.last h ∧ pair.1 i = 1 ∧ pair.2 i ≠ 1) ≤
      2 * B h / P.w := by
    refine (Law.pr_exists_le_card_mul_const _ (p := 2 * P.η * (B h * P.ω ^ h)) fun i => ?_).trans ?_
    · by_cases top : (σ i).level = Fin.last h
      · simpa [top] using valid.pr_overlooked_le hP i
      · exact (Law.pr_eq_zero _ fun _ all => top all.1).trans_le (by positivity)
    · have few := mul_le_mul_of_nonneg_left hP.few_errors (B h).cast_nonneg
      rw [le_div_iff₀ hP.w_pos, Fintype.card_fin]
      rw [Params.w] at few ⊢
      linarith
  have rest : ((σ.pairs solver).pr fun pair => τ < ∑ i, damage σ pair.1 pair.2 i) ≤
      (2 * B h + 1) * (P.J * P.w * P.η) / τ := by
    refine (Law.pr_gt_le _ (fun _ => sum_nonneg fun _ _ => damage_nonneg ..) hτ).trans (div_le_div_of_nonneg_right ?_ hτ.le)
    rw [Law.ex_sum]
    refine (sum_le_sum fun i _ => ex_damage_le valid hP i).trans_eq ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Params.w]
    ring
  exact le_trans (Law.pr_le_add _ fun _ noisy => or_iff_not_imp_left.2 fun caught =>
    noisy.trans_le (sumNoise_le_damage hP caught)) (add_le_add top rest)

/-! ## The sets -/

/-- By Markov's inequality, a random set that is unlikely to contain any given position is likely to be admissible. -/
theorem pr_not_admissible_le {Ω : Type} {n b : ℕ} (n_pos : 0 < n) (b_pos : 0 < b) (spots : List (Finset (Fin n)))
    (μ : Law Ω) (Ψ : Ω → Finset (Fin n)) {p : ℝ} (thin : ∀ i, (μ.pr fun a => i ∈ Ψ a) ≤ p) :
    (μ.pr fun a => ¬Admissible b spots (Ψ a)) ≤ b * p := by
  have total : (0 : ℝ) < ∑ i, (load b spots i : ℝ) :=
    sum_pos (fun i _ => Nat.cast_pos.2 (pow_pos b_pos _)) ⟨⟨0, n_pos⟩, mem_univ _⟩
  have mean : (μ.ex fun a => ∑ i ∈ Ψ a, (load b spots i : ℝ)) ≤ p * ∑ i, (load b spots i : ℝ) :=
    calc _ = μ.ex fun a => ∑ i, if i ∈ Ψ a then (load b spots i : ℝ) else 0 := by simp
      _ ≤ _ := by
        simp only [Law.ex_sum, Law.ex_ite, mul_zero, add_zero, mul_sum]
        exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (thin i) (Nat.cast_nonneg _)
  refine (μ.pr_mono fun a refused => ?_).trans ((μ.pr_gt_le (φ := fun a => b * ∑ i ∈ Ψ a, (load b spots i : ℝ))
    (fun _ => mul_nonneg b.cast_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _)) total).trans ?_)
  · exact_mod_cast not_le.1 refused
  · rw [div_le_iff₀ total, Law.ex_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left mean b.cast_nonneg

/-- The probability that a position lies in `Ψₗ` grows by at most the factor `2b` with each level. -/
theorem State.Valid.pr_mem_weakSpot_le (valid : σ.Valid solver) (hP : P.InRange) (l : ℕ) (i : Fin P.n) :
    ((σ.pairs solver).pr fun pair => i ∈ σ.weakSpot pair.1 pair.2 l) ≤ (2 * P.b) ^ l * (B h + 1) * P.ω := by
  have b_pos : 0 < P.b := lt_of_lt_of_le (by positivity) hP.b_large
  induction l generalizing i with
  | zero =>
    simp only [State.weakSpot, mem_filter, mem_univ, true_and]
    refine (Law.pr_or_le _ _ _).trans ?_
    rw [pr_error hP, pow_zero]
    linarith [valid.pr_flagged_le hP i, hP.η_le_ω]
  | succ l ih =>
    refine le_trans (Law.pr_le_add _ fun _ mem => by exact (mem_filter.1 mem).2.imp_right And.right)
      ((add_le_add (ih i) (pr_not_admissible_le hP.n_pos b_pos (σ i).spots _ _ ih)).trans ?_)
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right (Nat.one_le_cast.2 b_pos) ((Law.pr_nonneg _ _).trans (ih i))]

theorem State.Valid.pr_many_skipped_le (valid : σ.Valid solver) (hP : P.InRange) (hd : 0 < d) :
    ((σ.pairs solver).pr fun pair => d ≤ #(σ.weakSpot pair.1 pair.2 h)) ≤ (2 * P.b) ^ h * (B h + 1) * P.ω * P.n / d := by
  refine (Law.pr_ge_le _ (fun _ => Nat.cast_nonneg _) hd).trans (div_le_div_of_nonneg_right ?_ hd.le)
  have mean := ((σ.pairs solver).ex_card_filter univ fun i pair => i ∈ σ.weakSpot pair.1 pair.2 h).trans_le
    (sum_le_sum fun i _ => valid.pr_mem_weakSpot_le hP h i)
  simpa [mul_comm (P.n : ℝ)] using mean

/-! ## The lemma -/

/-- A bound on the probability that a random pair is not good. -/
def Params.badProb (P : Params h) (τ d : ℝ) : ℝ :=
  (2 * B h + 1) / P.w + (2 * B h + 1) * (P.J * P.w * P.η) / τ + (2 * P.b) ^ h * (B h + 1) * P.ω * P.n / d

/-- **Lemma 3.8.** In every valid state, a random pair is good with high probability. -/
theorem State.Valid.pr_not_good_le (valid : σ.Valid solver) (hP : P.InRange) (hτ : 0 < τ) (hd : 0 < d) :
    ((σ.pairs solver).pr fun pair => ¬σ.Good τ d pair.1 pair.2) ≤ P.badProb τ d := by
  have heavy := (pr_pairs_fst (σ := σ) (solver := solver) _).trans_le (pr_heavy_le hP)
  have other := (Law.pr_or_le _ _ _).trans (add_le_add (valid.pr_noisy_le hP hτ) (valid.pr_many_skipped_le hP hd))
  refine le_trans (Law.pr_le_add _ fun pair bad => ?_) ((add_le_add heavy other).trans_eq (by rw [Params.badProb]; ring))
  by_contra! none
  exact bad ⟨none.1, none.2.1, none.2.2⟩

end WorstCaseCodes
