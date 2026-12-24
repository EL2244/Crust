import Shared.LinearAlgebra.Sums
import ShamirLeakage.ListRecovery.HiddenDerivatives

/-!
# More unknowns than conditions (Lemma 17.2, steps 1 to 3)

The multiplicity is `M = 2 D ^ 3`. The unknowns are the monomials whose derivatives have total order at most `W`, where
`W` is about `2 D M / log D`, and whose degree in `X` would be small enough. The substitution raises the total order by
at most `M`, which multiplies the number of monomials by at most `3 D ^ (1 - δ / 2)`. But the remainder can have only
`M / D` different exponents, where the numerator had about `δ M`. So the unknowns win by a factor `D ^ (δ / 2)`.
-/

namespace ShamirLeakage.ListRecovery

open Finset Real

variable {D : ℕ} {δ : ℝ}

/-- The orders `1, …, D` of the proper derivatives of the numerator and of the denominator. -/
def order (D : ℕ) (j : Bool × Fin D) : ℕ := j.2 + 1

theorem order_pos (j : Bool × Fin D) : 0 < order D j := Nat.succ_pos _

theorem sum_order_le : ∑ j, order D j ≤ 2 * D ^ 2 :=
  (sum_le_card_nsmul _ _ D fun j _ => j.2.2).trans_eq (by simp; ring)

/-! ## The exponents of the proper derivatives -/

/-- By Markov's inequality, a fraction `δ / 2` of the exponents of total order at most `W` give a small degree. -/
theorem many_of_small_degree {W : ℕ} {deg : Bool → ℕ} {κ M : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 3) (hκ : 0 < κ)
    (hM : 0 < M) (hdeg : deg true + deg false ≤ κ)
    (hW : (1 + log D) * (W + 2 * D ^ 2) ≤ (1 + δ) * ((2 * D + 1) * M)) :
    δ * #(simplex (order D) W) ≤ 2 * #{β ∈ simplex (order D) W | weight (deg ·.1) β ≤ (1 + 2 * δ) * (M * κ)} := by
  have mean := sum_weight_le (order_pos (D := D)) (deg ·.1) W
  set all := simplex (order D) W
  set good := {β ∈ all | weight (deg ·.1) β ≤ (1 + 2 * δ) * (M * κ)}
  have harmonic : ∑ j : Bool × Fin D, (deg j.1 / order D j : ℝ) ≤ κ * (1 + log D) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul hdeg (sum_range_inv_le_one_add_log D)
      (sum_nonneg fun _ _ => by positivity) hκ.le)
    simp [Fintype.sum_prod_type, order, sum_range, add_mul, mul_sum, div_eq_mul_inv, sum_add_distrib]
  have rounding : ((W + ∑ j, order D j : ℕ) : ℝ) ≤ W + 2 * D ^ 2 := by
    exact_mod_cast Nat.add_le_add_left sum_order_le W
  have log_nonneg := log_natCast_nonneg D
  replace mean : ∑ β ∈ all, (weight (deg ·.1) β : ℝ) ≤ (1 + δ) * (M * κ) * #all := by
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 2 * D + 1 by positivity)
    rw [show (Fintype.card (Bool × Fin D) : ℝ) = 2 * D by simp] at mean
    calc _ ≤ κ * (1 + log D) * ((W + 2 * D ^ 2) * #all) := mean.trans (by gcongr)
      _ = κ * #all * ((1 + log D) * (W + 2 * D ^ 2)) := by ring
      _ ≤ κ * #all * ((1 + δ) * ((2 * D + 1) * M)) := mul_le_mul_of_nonneg_left hW (by positivity)
      _ = _ := by ring
  have markov : #all * ((1 + 2 * δ) * (M * κ)) ≤
      #good * ((1 + 2 * δ) * (M * κ)) + ∑ β ∈ all, (weight (deg ·.1) β : ℝ) := by
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← sum_const, ← sum_const, sum_filter (s := all), ← sum_add_distrib]
    refine sum_le_sum fun β _ => ?_
    split_ifs with h
    · simp
    · linarith
  have : δ * #all ≤ (1 + 2 * δ) * #good := le_of_mul_le_mul_right (by linarith) (mul_pos hM hκ)
  exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- Raising the total order by `M` multiplies the number of exponents by at most `3 D ^ (1 - δ / 2)`. -/
theorem simplex_grows_slowly {W M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 3) (hD : 0 < D) (hM : 2 * D ^ 2 ≤ M) (pos : 0 < W)
    (hW : (1 + 3 / 4 * δ) * ((2 * D + 1) * M) ≤ (1 + log D) * W) :
    D ^ (δ / 2) * (#(simplex (order D) (W + M)) : ℝ) ≤ 3 * D * #(simplex (order D) W) := by
  have growth := card_simplex_add_le (order_pos (D := D)) pos (sum_order_le.trans hM)
  rw [show (Fintype.card (Bool × Fin D) : ℝ) = 2 * D by simp] at growth
  have exponent : M * ((2 * D + 1) / W) ≤ (1 - δ / 2) * (1 + log D) := by
    rw [← mul_div_assoc, div_le_iff₀ (by exact_mod_cast pos)]
    have factors : 1 ≤ (1 - δ / 2) * (1 + 3 / 4 * δ) := by nlinarith
    have := mul_le_mul_of_nonneg_right factors (show (0 : ℝ) ≤ (2 * D + 1) * M by positivity)
    have := mul_le_mul_of_nonneg_left hW (show 0 ≤ 1 - δ / 2 by linarith)
    linarith
  have hD : (0 : ℝ) < D := by exact_mod_cast hD
  have factor : D ^ (δ / 2) * exp (M * ((2 * D + 1) / W)) ≤ 3 * D :=
    calc _ ≤ exp (1 + log D) := by rw [rpow_def_of_pos hD, ← exp_add]; exact exp_le_exp.2 (by linarith)
      _ ≤ _ := by rw [exp_add, exp_log hD]; exact mul_le_mul_of_nonneg_right exp_one_lt_three.le hD.le
  refine (mul_le_mul_of_nonneg_left growth (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right factor (by positivity)

/-- One bound `W` on the total order serves for both estimates. -/
theorem exists_total_order (hδ : 0 < δ) (hδ' : δ ≤ 1 / 3) (large : 3 ≤ δ * D) :
    ∃ W : ℕ, 0 < W ∧ W ≤ 8 * D ^ 4 ∧ (1 + 3 / 4 * δ) * ((2 * D + 1) * (2 * D ^ 3)) ≤ (1 + log D) * W ∧
      (1 + log D) * (W + 2 * D ^ 2) ≤ (1 + δ) * ((2 * D + 1) * (2 * D ^ 3)) := by
  have one : (1 : ℝ) ≤ D := by nlinarith
  have log_nonneg := log_natCast_nonneg D
  have log_le := log_le_sub_one_of_pos (zero_lt_one.trans_le one)
  obtain ⟨w, pos, hw⟩ : ∃ w : ℝ, 0 < w ∧ (2 * D + 1) * (2 * D ^ 3) = (1 + log D) * w :=
    ⟨(2 * D + 1) * (2 * D ^ 3) / (1 + log D), by positivity, by field_simp⟩
  have square : (1 : ℝ) ≤ D ^ 2 := one_le_pow₀ one
  have cube : (0 : ℝ) < D ^ 3 := by positivity
  have lower : 4 * D ^ 3 ≤ w := le_of_mul_le_mul_left (by nlinarith) (zero_lt_one.trans_le one)
  have upper : w ≤ 6 * D ^ 4 := by nlinarith
  have above := Nat.le_ceil ((1 + 3 / 4 * δ) * w)
  have below : ⌈(1 + 3 / 4 * δ) * w⌉₊ + 2 * D ^ 2 ≤ (1 + δ) * w := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (1 + 3 / 4 * δ) * w by positivity)
    have := mul_le_mul_of_nonneg_left lower hδ.le
    have := mul_le_mul_of_nonneg_right large (sq_nonneg (D : ℝ))
    linarith
  refine ⟨⌈(1 + 3 / 4 * δ) * w⌉₊, Nat.ceil_pos.2 (by positivity), ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hδ' pos.le
    exact_mod_cast (show (⌈(1 + 3 / 4 * δ) * w⌉₊ : ℝ) ≤ 8 * D ^ 4 by linarith)
  · rw [hw, mul_left_comm]
    exact mul_le_mul_of_nonneg_left above (by positivity)
  · rw [hw, mul_left_comm]
    exact mul_le_mul_of_nonneg_left below (by positivity)

/-! ## Whole monomials -/

/-- An exponent vector consists of the exponents of `G₀`, of `U₀` and of the proper derivatives. -/
def joinExponents (D : ℕ) : ℕ × ℕ × (Bool × Fin D → ℕ) ≃ (Var D → ℕ) where
  toFun β v := Fin.cases (cond v.1 β.1 β.2.1) (fun j => β.2.2 (v.1, j)) v.2
  invFun s := (s (true, 0), s (false, 0), fun j => s (j.1, j.2.succ))
  left_inv β := by simp
  right_inv s := funext fun ⟨b, j⟩ => by cases b <;> cases j using Fin.cases <;> simp

/-- The monomials in which `X`, `G₀` and `U₀` have exponents below `Ξ`, `A` and `A'`, and the rest lie in `B`. -/
def box (Ξ A A' : ℕ) (B : Finset (Bool × Fin D → ℕ)) : Finset (ℕ × (Var D → ℕ)) :=
  range Ξ ×ˢ (range A ×ˢ range A' ×ˢ B).map (joinExponents D).toEmbedding

theorem mem_box {Ξ A A' : ℕ} {B : Finset (Bool × Fin D → ℕ)} {u : ℕ × (Var D → ℕ)} : u ∈ box Ξ A A' B ↔
    u.1 < Ξ ∧ u.2 (true, 0) < A ∧ u.2 (false, 0) < A' ∧ (fun j => u.2 (j.1, j.2.succ)) ∈ B := by
  simp only [box, mem_product, mem_map_equiv, mem_range]
  rfl

theorem card_box (Ξ A A' : ℕ) (B : Finset (Bool × Fin D → ℕ)) : #(box Ξ A A' B) = Ξ * (A * (A' * #B)) := by
  simp only [box, card_product, card_map, card_range]

theorem weight_split (c s : Var D → ℕ) : weight c s = c (true, 0) * s (true, 0) + c (false, 0) * s (false, 0) +
    weight (fun j : Bool × Fin D => c (j.1, j.2.succ)) fun j => s (j.1, j.2.succ) := by
  simp only [weight, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_succ]
  ring

theorem weight_order (s : Var D → ℕ) : weight (·.2) s = weight (order D) fun j => s (j.1, j.2.succ) := by
  rw [weight_split]
  simp only [Fin.val_zero, zero_mul, zero_add]
  rfl

/-- A choice of monomials for the interpolation, for a numerator and a denominator whose degrees are at most `deg true`
and `deg false` and which hit `τ` of the points. -/
structure Ansatz (D : ℕ) (deg : Bool → ℕ) (τ : ℝ) where
  /-- The order of vanishing at each point. -/
  M : ℕ
  unknowns : Finset (ℕ × (Var D → ℕ))
  conditions : Finset (ℕ × (Var D → ℕ))
  total_le : ∀ u ∈ unknowns, ∑ v, u.2 v ≤ 12 * D ^ 4
  degree_lt : ∀ u ∈ unknowns, (u.1 + weight (deg ·.1) u.2 : ℕ) < M * τ
  covers : ∀ h < M, ∀ u ∈ unknowns, ∀ t, Reaches M u.2 t → (h, t) ∈ conditions

/-- The monomials of (17.4), and their numbers. -/
theorem exists_ansatz_card {deg : Bool → ℕ} {κ : ℝ} {W M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 3)
    (hdeg : deg true + deg false ≤ κ) (hM : M = 2 * D ^ 3) (hW : W ≤ 8 * D ^ 4) :
    ∃ A : Ansatz D deg ((1 + 3 * δ) * κ),
      #A.conditions ≤ M * (2 * D ^ 2 * ((δ * M + 1) * #(simplex (order D) (W + M)))) ∧
      δ * M / 2 * κ * (δ * M / 2 * (δ * M / 2 *
        #{β ∈ simplex (order D) W | weight (deg ·.1) β ≤ (1 + 2 * δ) * (M * κ)})) ≤ #A.unknowns := by
  have floor_le := Nat.floor_le (show 0 ≤ δ * M / 2 by positivity)
  have le_floor := (Nat.lt_floor_add_one (δ * M / 2)).le
  generalize ⌊δ * M / 2⌋₊ = A at floor_le le_floor
  refine ⟨⟨M, box ⌈δ * M / 2 * κ⌉₊ (A + 1) (A + 1)
    {β ∈ simplex (order D) W | weight (deg ·.1) β ≤ (1 + 2 * δ) * (M * κ)},
    box M (2 * D ^ 2) (2 * A + 1) (simplex (order D) (W + M)), ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [mem_box, mem_filter, mem_simplex order_pos, card_box, Nat.lt_succ_iff]
  · rintro u ⟨-, hg, hq, total, -⟩
    have split := weight_split (fun _ => 1) u.2
    simp only [weight, dotProduct, one_mul] at split total
    have := (sum_le_sum fun j _ => Nat.le_mul_of_pos_left _ (order_pos j)).trans total
    have : 2 * A ≤ M := by exact_mod_cast (show (2 * A : ℝ) ≤ M by nlinarith [M.cast_nonneg (α := ℝ)])
    have : D ^ 3 ≤ D ^ 4 := by rcases D with - | D; exacts [le_rfl, Nat.pow_le_pow_right D.succ_pos (by omega)]
    omega
  · rintro u ⟨hξ, hg, hq, -, small⟩
    have hg := (Nat.cast_le.2 hg).trans floor_le
    have hq := (Nat.cast_le.2 hq).trans floor_le
    rw [weight_split]
    push_cast
    have := mul_le_mul_of_nonneg_left hg (deg true).cast_nonneg
    have := mul_le_mul_of_nonneg_left hq (deg false).cast_nonneg
    have := mul_le_mul_of_nonneg_left hdeg (show 0 ≤ δ * M / 2 by positivity)
    linarith [Nat.lt_ceil.1 hξ]
  · rintro h hh u ⟨-, hg, hq, total, -⟩ t ⟨remainder, denominator, raised⟩
    rw [weight_order, weight_order] at raised
    exact ⟨hh, Nat.lt_of_mul_lt_mul_left (a := D) (by linarith [Nat.zero_le (t (true, 0))]), by omega, by omega⟩
  · push_cast
    gcongr _ * (_ * ((?_ + 1) * _))
    linarith
  · push_cast
    gcongr ?_ * (?_ * (?_ * _))
    exact Nat.le_ceil _

/-- There are enough unknowns for the conditions at `2 ℓ τ` points. -/
theorem exists_ansatz {deg : Bool → ℕ} {ℓ τ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 3) (hℓ : 0 < ℓ) (hτ : 0 < τ)
    (large : 3 ≤ δ * D) (larger : 2000 * ℓ / δ ^ 3 ≤ D ^ (δ / 2)) (hdeg : (1 + 3 * δ) * (deg true + deg false) ≤ τ) :
    ∃ A : Ansatz D deg τ, 2 * ℓ * τ * #A.conditions < #A.unknowns := by
  obtain ⟨κ, hκ, rfl⟩ : ∃ κ, 0 < κ ∧ τ = (1 + 3 * δ) * κ := ⟨τ / (1 + 3 * δ), by positivity, by field_simp⟩
  replace hdeg := le_of_mul_le_mul_left hdeg (by positivity)
  have one : (1 : ℝ) ≤ D := by nlinarith
  have hD : 0 < D := by exact_mod_cast zero_lt_one.trans_le one
  obtain ⟨W, pos, hW, above, below⟩ := exists_total_order hδ hδ' large
  obtain ⟨A, conditions, unknowns⟩ := exists_ansatz_card hδ hδ' hdeg rfl hW
  have many := many_of_small_degree hδ hδ' hκ (by positivity) hdeg below
  have slow := simplex_grows_slowly (M := 2 * D ^ 3) hδ hδ' hD
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hD (by omega))) pos (by push_cast; exact above)
  have nonempty : (0 : ℝ) < #(simplex (order D) W) := by exact_mod_cast card_simplex_pos order_pos W
  push_cast at conditions unknowns
  generalize #{β ∈ simplex (order D) W | weight (deg ·.1) β ≤ (1 + 2 * δ) * (2 * D ^ 3 * κ)} = good at *
  generalize #(simplex (order D) (W + 2 * D ^ 3)) = reached at *
  have good_pos : (0 : ℝ) < good := by linarith [mul_pos hδ nonempty]
  have few : ℓ * reached ≤ 3 / 1000 * D * δ ^ 2 * good := by
    rw [div_le_iff₀ (by positivity)] at larger
    have := mul_le_mul_of_nonneg_right larger reached.cast_nonneg
    have := mul_le_mul_of_nonneg_right slow (show 0 ≤ δ ^ 3 by positivity)
    have := mul_le_mul_of_nonneg_right many (show 0 ≤ D * δ ^ 2 by positivity)
    linarith
  have room : 1 ≤ δ * (2 * D ^ 3) := by
    linarith [mul_le_mul large (one_le_pow₀ (n := 2) one) zero_le_one (by positivity)]
  refine ⟨A, lt_of_lt_of_le ?_ unknowns⟩
  calc _ ≤ 2 * ℓ * (2 * κ) * (2 * D ^ 3 * (2 * D ^ 2 * (2 * (δ * (2 * D ^ 3)) * reached))) := by
        gcongr _ * (?_ * _) * ?_
        · linarith
        · exact conditions.trans (by gcongr _ * (_ * (?_ * _)); linarith)
    _ = 64 * κ * δ * D ^ 8 * (ℓ * reached) := by ring
    _ ≤ 64 * κ * δ * D ^ 8 * (3 / 1000 * D * δ ^ 2 * good) := mul_le_mul_of_nonneg_left few (by positivity)
    _ < _ := by linarith [show 0 < κ * δ ^ 3 * D ^ 9 * good by positivity]

end ShamirLeakage.ListRecovery
