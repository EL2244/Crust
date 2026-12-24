import LearningDnf.Background.Basic

/-! # The minimax theorem, for strategies drawn with uniform coins

Mathlib's minimax theorem gives real weights. Rounding them costs an arbitrarily small δ. -/

noncomputable section
namespace LearningDnf
open Pke Finset

/-- Uniform coins imitate any weights, as far as finitely many averages can tell. -/
theorem exists_coins_near {ι J : Type} [Fintype ι] [Finite J] {w : ι → ℝ} (nonneg : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (φ : J → ι → ℝ) {δ : ℝ} (pos : 0 < δ) :
    ∃ (Ω : Coins) (X : Ω → ι), ∀ j, |((unif Ω).ex fun ω => φ j (X ω)) - ∑ i, w i * φ j i| ≤ δ := by
  have := Fintype.ofFinite J
  let ψ j i := φ j i - ∑ i, w i * φ j i
  obtain ⟨M, large⟩ := exists_nat_gt ((∑ j, ∑ i, |ψ j i|) / δ)
  -- The element i gets just over M * w i of the outcomes.
  let n i := ⌊M * w i⌋₊ + 1
  have above i : M * w i ≤ n i := by simpa [n] using (Nat.lt_floor_add_one (M * w i)).le
  have below i : (n i : ℝ) ≤ M * w i + 1 := by simpa [n] using Nat.floor_le (mul_nonneg M.cast_nonneg (nonneg i))
  obtain ⟨i₀⟩ : Nonempty ι := by
    by_contra empty
    have := not_nonempty_iff.1 empty
    simp at total
  have : Nonempty (Σ i, Fin (n i)) := ⟨⟨i₀, 0, Nat.succ_pos _⟩⟩
  refine ⟨.of (Σ i, Fin (n i)), Sigma.fst, fun j => ?_⟩
  show |((unif (Σ i, Fin (n i))).ex fun ω => φ j ω.1) - _| ≤ δ
  have card_pos : (0 : ℝ) < Fintype.card (Σ i, Fin (n i)) := Nat.cast_pos.2 Fintype.card_pos
  have many : (M : ℝ) ≤ Fintype.card (Σ i, Fin (n i)) := by
    have := sum_le_sum (s := univ) fun i _ => above i
    rw [← mul_sum, total, mul_one] at this
    simpa using this
  have centered : ∑ i, w i * ψ j i = 0 := by simp only [ψ, mul_sub, sum_sub_distrib, ← sum_mul, total, one_mul, sub_self]
  have excess : ∑ ω : Σ i, Fin (n i), ψ j ω.1 = ∑ i, (n i - M * w i) * ψ j i := by
    simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, centered, mul_zero, sub_zero]
    rw [Fintype.sum_sigma]
    simp
  have small : |∑ i, (n i - M * w i) * ψ j i| ≤ ∑ j, ∑ i, |ψ j i| := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun i _ => ?_)
      (single_le_sum (f := fun j => ∑ i, |ψ j i|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ j)))
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith [above i], by linarith [below i]⟩)
  have mean : ((unif (Σ i, Fin (n i))).ex fun ω => φ j ω.1) - ∑ i, w i * φ j i =
      (unif (Σ i, Fin (n i))).ex fun ω => ψ j ω.1 := by simp only [ψ, Law.ex_sub, Law.ex_const]
  rw [mean, ex_unif, Fintype.expect_eq_sum_div_card, excess, abs_div, abs_of_pos card_pos, div_le_iff₀ card_pos]
  rw [div_lt_iff₀ pos] at large
  nlinarith

/-- A finite game has a saddle point in mixed strategies. -/
theorem exists_optimal_weights {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (u : A → B → ℝ) :
    ∃ p ∈ stdSimplex ℝ A, ∃ q ∈ stdSimplex ℝ B, ∀ a b, ∑ b', q b' * u a b' ≤ ∑ a', p a' * u a' b := by
  classical
  let score : (B → ℝ) →ₗ[ℝ] (A → ℝ) →ₗ[ℝ] ℝ := Matrix.toLinearMap₂' ℝ (Matrix.of fun b a => u a b)
  obtain ⟨q, hq, p, hp, saddle⟩ := Sion.exists_isSaddlePointOn (f := fun q p => score q p)
    ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary B)⟩ (convex_stdSimplex ℝ B) (isCompact_stdSimplex ℝ B)
    (fun p _ => (score.flip p).continuous_on_pi.lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun p _ => ((score.flip p).convexOn (convex_stdSimplex ℝ B)).quasiconvexOn)
    (convex_stdSimplex ℝ A) ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary A)⟩ (isCompact_stdSimplex ℝ A)
    (fun q _ => (score q).continuous_on_pi.upperSemicontinuous.upperSemicontinuousOn _)
    (fun q _ => ((score q).concaveOn (convex_stdSimplex ℝ A)).quasiconcaveOn)
  refine ⟨p, hp, q, hq, fun a b => ?_⟩
  simpa [score, Matrix.toLinearMap₂'_apply, Pi.single_apply] using
    saddle _ (single_mem_stdSimplex ℝ b) _ (single_mem_stdSimplex ℝ a)

/-- **Minimax.** If no mixture of A's scores v against every b, then some mixture of B's holds every a to about v. -/
theorem exists_hard_mixture {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] (u : A → B → ℝ) {v δ : ℝ}
    (hard : ¬∃ (Ω : Coins) (a : Ω → A), ∀ b, v ≤ (unif Ω).ex fun ω => u (a ω) b) (pos : 0 < δ) :
    ∃ (Ω : Coins) (b : Ω → B), ∀ a, ((unif Ω).ex fun ω => u a (b ω)) ≤ v + δ := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  obtain ⟨p, hp, q, hq, saddle⟩ := exists_optimal_weights u
  obtain ⟨Ξ, X, near_p⟩ := exists_coins_near hp.1 hp.2 (fun b a => u a b) (half_pos pos)
  obtain ⟨Ω, Y, near_q⟩ := exists_coins_near hq.1 hq.2 u (half_pos pos)
  obtain ⟨b, reply⟩ := not_forall.1 fun h => hard ⟨Ξ, X, h⟩
  exact ⟨Ω, Y, fun a => by linarith [(abs_le.1 (near_q a)).2, saddle a b, (abs_le.1 (near_p b)).1, not_le.1 reply]⟩

/-- If the scores lie between 0 and 1, the second player may have infinitely many strategies. -/
theorem exists_hard_mixture_of_bounded {A : Type} {B : Type*} [Finite A] [Nonempty A] (u : A → B → ℝ) {v δ : ℝ}
    (nonneg : ∀ a b, 0 ≤ u a b) (le_one : ∀ a b, u a b ≤ 1)
    (hard : ¬∃ (Ω : Coins) (a : Ω → A), ∀ b, v ≤ (unif Ω).ex fun ω => u (a ω) b) (pos : 0 < δ) :
    ∃ (Ω : Coins) (b : Ω → B), ∀ a, ((unif Ω).ex fun ω => u a (b ω)) ≤ v + δ := by
  -- Keep one strategy for each vector of rounded scores.
  have half := half_pos pos
  let round (b : B) (a : A) : Fin (⌊1 / (δ / 2)⌋₊ + 1) :=
    ⟨⌊u a b / (δ / 2)⌋₊, Nat.lt_succ_of_le (Nat.floor_le_floor (div_le_div_of_nonneg_right (le_one a b) half.le))⟩
  have close {b b' : B} (same : round b = round b') (a : A) : u a b ≤ u a b' + δ / 2 := by
    have same : ⌊u a b / (δ / 2)⌋₊ = ⌊u a b' / (δ / 2)⌋₊ := congrArg Fin.val (congrFun same a)
    have upper := (div_lt_iff₀ half).1 (Nat.lt_floor_add_one (u a b / (δ / 2)))
    have lower := (le_div_iff₀ half).1 (Nat.floor_le (div_nonneg (nonneg a b') half.le))
    rw [same] at upper
    linarith
  obtain ⟨b₀, -⟩ := not_forall.1 fun h => hard ⟨.of A, id, h⟩
  have : Nonempty {r // ∃ b, round b = r} := ⟨⟨_, b₀, rfl⟩⟩
  obtain ⟨Ω, r, holds⟩ := exists_hard_mixture (fun a (r : {r // ∃ b, round b = r}) => u a r.2.choose) (v := v + δ / 2)
    (fun ⟨Ω, a, wins⟩ => hard ⟨Ω, a, fun b => by
      have kept : ∃ b', round b' = round b := ⟨b, rfl⟩
      have := (wins ⟨_, kept⟩).trans ((unif Ω).ex_mono fun ω => close kept.choose_spec (a ω))
      rw [Law.ex_add, Law.ex_const] at this
      linarith⟩) half
  exact ⟨Ω, fun ω => (r ω).2.choose, fun a => (holds a).trans (by linarith)⟩

end LearningDnf
