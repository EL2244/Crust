import PlantedClique.Signs.Tails

/-!
# The norm of a random matrix (Lemma 13.5)

The norm is at most twice the largest value of xᵀ Ξ y over two nets, and a union bound covers these. The nets come from
Mathlib's bound on packings of a ball.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Finset Matrix

variable {I J : Type} [Fintype I] [Fintype J]

/-! ## Nets -/

section

open Module (finrank)
open Besicovitch (card_le_of_separated card_le_multiplicity)

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In the ball of radius 2, take as many points as possible that are at least 1 apart. Every point of the ball is near
one of them, and a comparison of volumes shows that in dimension `d` there are at most `5 ^ d`. -/
private theorem exists_coarse_net :
    ∃ net : Finset E, #net ≤ 5 ^ finrank ℝ E ∧ ∀ x : E, ‖x‖ ≤ 2 → ∃ z ∈ net, ‖x - z‖ ≤ 1 := by
  classical
  let sizes := {N | ∃ s : Finset E, #s = N ∧ (∀ x ∈ s, ‖x‖ ≤ 2) ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ ‖x - y‖}
  obtain ⟨net, most, inside, apart⟩ : Besicovitch.multiplicity E ∈ sizes :=
    Nat.sSup_mem ⟨0, ∅, by simp⟩ ⟨_, fun _ ⟨s, size, inside, apart⟩ => size ▸ card_le_of_separated s inside apart⟩
  refine ⟨net, card_le_of_separated net inside apart, fun x hx => ?_⟩
  by_contra! far
  have more := card_le_multiplicity (s := insert x net) (by grind) (by grind [norm_sub_rev])
  rw [card_insert_of_notMem fun mem => (far x mem).not_ge (by simp), most] at more
  omega

/-- Cover the unit ball by smaller ones. Each factor `5 ^ d` in their number halves their radius. -/
private theorem exists_fine_net (k : ℕ) :
    ∃ net : Finset E, #net ≤ (5 ^ finrank ℝ E) ^ k ∧ ∀ x : E, ‖x‖ ≤ 1 → ∃ z ∈ net, ‖x - z‖ ≤ (1 / 2) ^ k := by
  classical
  obtain ⟨coarse, few, covers⟩ := exists_coarse_net E
  induction k with
  | zero => exact ⟨{0}, by simp⟩
  | succ k ih =>
    obtain ⟨net, size, near⟩ := ih
    refine ⟨image₂ (fun z w => (1 / 2 : ℝ) • (z + w)) net coarse, by grw [card_image₂_le, size, few, pow_succ], ?_⟩
    intro x short
    obtain ⟨w, hw, close⟩ := covers ((2 : ℝ) • x) (by simpa [norm_smul] using short)
    obtain ⟨z, hz, closer⟩ := near _ close
    refine ⟨_, mem_image₂_of_mem hz hw, ?_⟩
    calc _ = ‖(1 / 2 : ℝ) • ((2 : ℝ) • x - w - z)‖ := congrArg _ (by module)
      _ ≤ (1 / 2) ^ (k + 1) := by grw [norm_smul_of_nonneg one_half_pos.le, closer, pow_succ']

end

/-- The Euclidean unit ball has a 1/4-net of exponential size. -/
theorem exists_quarter_net (I : Type) [Fintype I] : ∃ net : Finset (I → ℝ), #net ≤ Real.exp (6 * Fintype.card I) ∧
    (∀ z ∈ net, l2Norm z ≤ 1) ∧ ∀ x : I → ℝ, l2Norm x ≤ 1 → ∃ z ∈ net, l2Norm (x - z) ≤ 1 / 4 := by
  obtain ⟨net, few, covers⟩ := exists_fine_net (EuclideanSpace ℝ I) 3
  refine ⟨{z ∈ net | ‖z‖ ≤ 1}.image WithLp.ofLp, ?_, forall_mem_image.2 (by simp [l2Norm_eq_norm_toLp]), ?_⟩
  · calc _ ≤ ((5 : ℝ) ^ Fintype.card I) ^ 3 := by grw [card_image_le, card_filter_le, few]; simp
      _ ≤ (Real.exp 2 ^ Fintype.card I) ^ 3 := by gcongr; linarith [Real.quadratic_le_exp_of_nonneg zero_le_two]
      _ = _ := by rw [← pow_mul, ← Real.exp_nat_mul]; push_cast; ring_nf
  intro x short
  simp only [l2Norm_eq_norm_toLp, exists_mem_image, WithLp.toLp_sub, WithLp.toLp_ofLp] at short ⊢
  generalize WithLp.toLp 2 x = y at short ⊢
  -- A point within 1/8 of 7y/8 lies in the unit ball, and within 1/4 of `y`.
  have inner : ‖(7 / 8 : ℝ) • y‖ ≤ 7 / 8 := by grw [norm_smul, short]; norm_num
  have moved : ‖y - (7 / 8 : ℝ) • y‖ ≤ 1 / 8 :=
    calc _ = ‖(1 / 8 : ℝ) • y‖ := congrArg _ (by module)
      _ ≤ _ := by grw [norm_smul, short]; norm_num
  obtain ⟨z, mem, near⟩ := covers _ (inner.trans (by norm_num))
  refine ⟨z, mem_filter.2 ⟨mem, ?_⟩, ?_⟩
  · linarith [norm_le_insert ((7 / 8 : ℝ) • y) z]
  · linarith [norm_sub_le_norm_sub_add_norm_sub y ((7 / 8 : ℝ) • y) z]

/-- A bound on xᵀ A y over two nets bounds the norm. -/
theorem opNorm_le_of_nets {A : Matrix I J ℝ} {c : ℝ} {X : Finset (I → ℝ)} {Y : Finset (J → ℝ)}
    (hX : ∀ x, l2Norm x ≤ 1 → ∃ z ∈ X, l2Norm (x - z) ≤ 1 / 4) (inside : ∀ z ∈ X, l2Norm z ≤ 1)
    (hY : ∀ y, l2Norm y ≤ 1 → ∃ z ∈ Y, l2Norm (y - z) ≤ 1 / 4) (bound : ∀ x ∈ X, ∀ y ∈ Y, x ⬝ᵥ A *ᵥ y ≤ c) :
    A.opNorm ≤ 2 * c := by
  have form {x y a b} (hx : l2Norm x ≤ a) (hy : l2Norm y ≤ b) : x ⬝ᵥ A *ᵥ y ≤ A.opNorm * a * b := by
    have := (l2Norm_nonneg x).trans hx
    grw [le_abs_self (x ⬝ᵥ _), abs_dotProduct_mulVec_le, hx, hy]
  -- Moving each of two unit vectors to its net changes the form by at most a quarter of the norm.
  have ball {x y} (hx : l2Norm x ≤ 1) (hy : l2Norm y ≤ 1) : x ⬝ᵥ A *ᵥ y ≤ c + A.opNorm / 2 := by
    obtain ⟨x', memx, nearx⟩ := hX x hx
    obtain ⟨y', memy, neary⟩ := hY y hy
    have errors := add_le_add (form nearx hy) (form (inside x' memx) neary)
    rw [sub_dotProduct, mulVec_sub, dotProduct_sub] at errors
    linarith [bound x' memx y' memy]
  have nonneg : 0 ≤ c + A.opNorm / 2 := by simpa using ball (x := 0) (y := 0)
  suffices A.opNorm ≤ c + A.opNorm / 2 by linarith
  refine opNorm_le_of_unit nonneg fun y unit => ?_
  obtain zero | nonzero := eq_or_ne (A *ᵥ y) 0
  · rwa [zero, l2Norm_zero]
  simpa [dotProduct_self_eq_l2Norm_sq, sq, nonzero] using ball (l2Norm_normalize nonzero).le unit.le

/-! ## The union bound -/

/-- Chernoff's bound for one form xᵀ Ξ y in vectors of length at most 1. -/
private theorem pr_form_ge_le {Ω : Type*} {μ : Law Ω} {Ξ : Ω → Matrix I J ℝ} {σ a : ℝ} (hσ : 0 < σ) (ha : 0 ≤ a)
    (light : ∀ x y, (μ.ex fun ω => Real.exp (x ⬝ᵥ Ξ ω *ᵥ y)) ≤ Real.exp (σ ^ 2 * (x ⬝ᵥ x * y ⬝ᵥ y) / 2))
    {x : I → ℝ} {y : J → ℝ} (hx : l2Norm x ≤ 1) (hy : l2Norm y ≤ 1) :
    (μ.pr fun ω => a * σ ≤ x ⬝ᵥ Ξ ω *ᵥ y) ≤ Real.exp (-(a ^ 2 / 2)) := by
  have short : x ⬝ᵥ x * y ⬝ᵥ y ≤ 1 := by
    grw [dotProduct_self_eq_l2Norm_sq, dotProduct_self_eq_l2Norm_sq, hx, hy, one_pow, one_mul]
  have generating (l : ℝ) : (μ.ex fun ω => Real.exp (l * (x ⬝ᵥ Ξ ω *ᵥ y))) ≤ Real.exp ((σ * l) ^ 2 / 2) := by
    have scaled := light (l • x) y
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at scaled
    exact scaled.trans (Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left short (sq_nonneg (σ * l))]))
  exact (Law.pr_ge_le_of_ex_exp_le (l := a / σ) (by positivity) (generating _) _).trans_eq
    (congrArg _ (by field_simp; ring))

/-- **Lemma 13.5,** with the tails given by a moment generating function. If every form xᵀ Ξ y in unit vectors has the
tails of a Gaussian of width `σ`, then a matrix with at most `N` rows and columns rarely has a norm much above σ √N. -/
theorem pr_opNorm_gt_le {Ω : Type*} (μ : Law Ω) (Ξ : Ω → Matrix I J ℝ) {σ t : ℝ} {N : ℕ} (hσ : 0 < σ) (ht : 20 ≤ t)
    (rows : Fintype.card I ≤ N) (columns : Fintype.card J ≤ N)
    (light : ∀ x y, (μ.ex fun ω => Real.exp (x ⬝ᵥ Ξ ω *ᵥ y)) ≤ Real.exp (σ ^ 2 * (x ⬝ᵥ x * y ⬝ᵥ y) / 2)) :
    (μ.pr fun ω => t * σ * √N < (Ξ ω).opNorm) ≤ Real.exp (-(t ^ 2 / 16)) := by
  obtain rfl | pos := N.eq_zero_or_pos
  · have := Fintype.card_eq_zero_iff.1 (Nat.le_zero.1 rows)
    exact (μ.pr_eq_zero fun ω => by simp [Subsingleton.elim (Ξ ω) 0]).trans_le (Real.exp_pos _).le
  obtain ⟨X, fewX, insideX, coversX⟩ := exists_quarter_net I
  obtain ⟨Y, fewY, insideY, coversY⟩ := exists_quarter_net J
  calc _ ≤ μ.pr fun ω => ∃ z ∈ X ×ˢ Y, t * √N / 2 * σ ≤ z.1 ⬝ᵥ Ξ ω *ᵥ z.2 := μ.pr_mono fun ω large => by
        by_contra! small
        have norm := opNorm_le_of_nets coversX insideX coversY fun x hx y hy => (small _ (mk_mem_product hx hy)).le
        linarith
    _ ≤ #(X ×ˢ Y) * Real.exp (-((t * √N / 2) ^ 2 / 2)) := μ.pr_exists_mem_le_card_mul _ fun z mem =>
        pr_form_ge_le hσ (by positivity) light (insideX _ (mem_product.1 mem).1) (insideY _ (mem_product.1 mem).2)
    _ ≤ Real.exp (6 * N) * Real.exp (6 * N) * Real.exp (-((t * √N / 2) ^ 2 / 2)) := by
        grw [card_product, Nat.cast_mul, fewX, fewY, rows, columns]
    -- Half of the exponent t² N / 8 pays for the nets.
    _ ≤ Real.exp (-(t ^ 2 / 16)) := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, div_pow, mul_pow, Real.sq_sqrt N.cast_nonneg]
        nlinarith only [pow_le_pow_left₀ (by norm_num) ht 2, Nat.one_le_cast (α := ℝ).2 pos]

/-- The same for a fixed matrix plus sub-Gaussian noise. -/
theorem Around.pr_opNorm_gt_le {μ : Law (I × J → ℝ)} {u : I × J → ℝ} {σ t : ℝ} {N : ℕ} (h : Around μ u (σ ^ 2))
    (hσ : 0 < σ) (ht : 20 ≤ t) (rows : Fintype.card I ≤ N) (columns : Fintype.card J ≤ N) :
    (μ.pr fun G => (mat u).opNorm + t * σ * √N < (mat G).opNorm) ≤ Real.exp (-(t ^ 2 / 16)) := by
  refine (μ.pr_mono fun G large => ?_).trans
    (PlantedClique.pr_opNorm_gt_le μ (fun G => mat (G - u)) hσ ht rows columns fun x y => ?_)
  · exact lt_of_lt_of_le (by linarith) (opNorm_sub_opNorm_le (mat G) (mat u))
  · simpa [← outer_dotProduct, outer_dotProduct_outer, neg_add_eq_sub] using h.const_add (-u) (outer x y)

end PlantedClique
