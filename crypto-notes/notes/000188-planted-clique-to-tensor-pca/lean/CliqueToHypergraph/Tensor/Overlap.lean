import CliqueToHypergraph.Tensor.WorstCase
import CliqueToHypergraph.Clique.Rich

/-!
# The large coordinates of the solver's answer are a rich set (proof of Theorem 5.1)
-/

noncomputable section

namespace CliqueToHypergraph.Pca

open Finset

variable {n : ℕ}

/-- The indicator vector of `S`, scaled to length 1. -/
def signal (S : Finset (Fin n)) (v : Fin n) : ℝ := if v ∈ S then (√S.card)⁻¹ else 0

theorem signal_dotProduct (S : Finset (Fin n)) (z : Fin n → ℝ) : signal S ⬝ᵥ z = (∑ v ∈ S, z v) / √S.card := by
  simp [signal, dotProduct, div_eq_inv_mul, mul_sum]

theorem signal_unit {S : Finset (Fin n)} (pos : 0 < S.card) : signal S ⬝ᵥ signal S = 1 := by
  have pos : (0 : ℝ) < S.card := Nat.cast_pos.2 pos
  rw [signal_dotProduct, sum_congr rfl fun v hv => show signal S v = _ from ite_eq_left hv, sum_const, nsmul_eq_mul,
    ← div_eq_mul_inv, div_div, Real.mul_self_sqrt pos.le, div_self pos.ne']

/-- The coordinates that are at least half as large as they would be if `z` were spread evenly over `s` of them. -/
def largeCoordinates (s : ℕ) (z : Fin n → ℝ) (v : Fin n) : Bool := ∑ u, z u ^ 2 ≤ 4 * s * z v ^ 2

theorem card_largeCoordinates_le (s : ℕ) {z : Fin n → ℝ} (nonzero : 0 < ∑ u, z u ^ 2) :
    ((marked (largeCoordinates s z)).card : ℝ) ≤ 4 * s := by
  refine le_of_mul_le_mul_right ?_ nonzero
  calc _ = ∑ _v ∈ marked (largeCoordinates s z), ∑ u, z u ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ marked (largeCoordinates s z), 4 * s * z v ^ 2 :=
      sum_le_sum fun v hv => of_decide_eq_true (mem_marked.1 hv)
    _ ≤ ∑ v, 4 * s * z v ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ = _ := (mul_sum _ _ _).symm

/-- The small coordinates give at most 0.5 of the overlap 0.9, so many coordinates in `S` are large. -/
theorem le_card_largeCoordinates_inter {S : Finset (Fin n)} (pos : 0 < S.card) {z : Fin n → ℝ}
    (h : Overlaps (signal S) z) : 0.16 * S.card ≤ ((marked (largeCoordinates S.card z) ∩ S).card : ℝ) := by
  obtain ⟨nonzero, overlap⟩ := (overlaps_iff _ _).1 h
  have hs : (0 : ℝ) < S.card := Nat.cast_pos.2 pos
  have root := Real.sqrt_pos.2 hs
  rw [signal_dotProduct, abs_div, abs_of_pos root, le_div_iff₀ root,
    ← sum_filter_add_sum_filter_not S (· ∈ marked (largeCoordinates S.card z))] at overlap
  simp only [dotProduct, ← sq] at nonzero overlap
  have each (v) (hv : v ∉ marked (largeCoordinates S.card z)) : |z v| ≤ √(∑ u, z u ^ 2) / (2 * √S.card) := by
    rw [le_div_iff₀ (by linarith), ← abs_of_pos (a := 2 * √S.card) (by linarith), ← abs_mul]
    refine Real.abs_le_sqrt ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hs.le]
    linarith [not_le.1 fun h => hv (mem_marked.2 (decide_eq_true h))]
  generalize marked (largeCoordinates S.card z) = V at *
  have rest : |∑ v ∈ S with v ∉ V, z v| ≤ √(∑ u, z u ^ 2) * √S.card / 2 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun v hv => each v (mem_filter.1 hv).2).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (card_filter_le _ _)).trans (Real.sq_sqrt hs.le).ge)
      (div_nonneg (Real.sqrt_nonneg _) (by linarith))).trans_eq ?_
    generalize √S.card = r at root
    field_simp
  have most : 0.4 * (√(∑ u, z u ^ 2) * √S.card) ≤ |∑ v ∈ S with v ∈ V, z v| := by
    linarith [overlap.trans (abs_add_le _ _)]
  have square := pow_le_pow_left₀ (by positivity) most 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hs.le, Real.sq_sqrt nonzero.le, sq_abs, filter_mem_eq_inter, inter_comm] at square
  have schwarz : (∑ v ∈ V ∩ S, z v) ^ 2 ≤ (V ∩ S).card * ∑ v, z v ^ 2 :=
    sq_sum_le_card_mul_sum_sq.trans (by gcongr; exact subset_univ _)
  exact le_of_mul_le_mul_right (by linarith) nonzero

theorem rich_largeCoordinates {S : Finset (Fin n)} (pos : 0 < S.card) {z : Fin n → ℝ} (h : Overlaps (signal S) z)
    {T : ℝ} (large : 200 * T ≤ S.card) : Rich T S (marked (largeCoordinates S.card z)) := by
  have few :=
    card_largeCoordinates_le S.card (z := z) (by simpa only [sq, dotProduct] using ((overlaps_iff _ _).1 h).1)
  have many := le_card_largeCoordinates_inter pos h
  have hs : (0 : ℝ) < S.card := Nat.cast_pos.2 pos
  generalize marked (largeCoordinates S.card z) = V at few many ⊢
  refine ⟨(card_pos.1 (Nat.cast_pos (α := ℝ).1 (lt_of_lt_of_le (by linarith) many))).mono inter_subset_left, ?_⟩
  linarith [mul_le_mul large few (Nat.cast_nonneg _) hs.le, pow_le_pow_left₀ (by linarith) many 2,
    sq_nonneg (S.card : ℝ)]

end CliqueToHypergraph.Pca
