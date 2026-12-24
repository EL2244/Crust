import OTThreshold.Background.Predictors

/-! # Rounding two close numbers to the same point (Step 3 of Theorem 12.1)

Two numbers may be very close and still lie on the two sides of a boundary between cells. So there are `K` ways of rounding,
whose boundaries are shifted against each other, and only a few of them separate two close numbers. All of them round to the
same `K + 1` points. -/

noncomputable section
namespace OTThreshold
open Complexity Finset

variable {K : ℕ}

/-- One of `K + 1` equally spaced points from `-1` to `1`. -/
def gridPoint (z : Fin (K + 1)) : Estimate := .clip (2 * z.val / K - 1)

namespace Dichotomy

/-- The place of `t` on a fine scale, which has `K` steps between two points of the grid. -/
def place (K : ℕ) (t : Estimate) : ℕ := ⌊(1 + t.val) / 2 * K ^ 2⌋₊

theorem place_le (K : ℕ) (t : Estimate) : (place K t : ℝ) ≤ (1 + t.val) / 2 * K ^ 2 := by
  have nonneg : 0 ≤ (1 + t.val) / 2 * K ^ 2 := mul_nonneg (by linarith [t.2.1]) (sq_nonneg _)
  exact_mod_cast Nat.floor_le nonneg

theorem lt_place (K : ℕ) (t : Estimate) : (1 + t.val : ℝ) / 2 * K ^ 2 < place K t + 1 := by
  have lt : (1 + t.val) / 2 * K ^ 2 < place K t + 1 := Nat.lt_floor_add_one _
  exact_mod_cast lt

private theorem scaled_le (K : ℕ) (t : Estimate) : (1 + t.val) / 2 * K ^ 2 ≤ (K ^ 2 : ℕ) := by
  push_cast
  exact mul_le_of_le_one_left (sq_nonneg _) (by linarith [t.2.2])

/-- Rounding to the grid, with the boundaries shifted by `u` fine steps. -/
def cell (u : Fin K) (t : Estimate) : Fin (K + 1) :=
  ⟨(place K t + u) / K, Nat.div_lt_of_lt_mul <| by
    rw [Nat.mul_succ, ← sq]
    exact Nat.add_lt_add_of_le_of_lt (Nat.floor_le_of_le (scaled_le K t)) u.2⟩

theorem polyTime_cell (u : Fin K) : PolyTime (cell u) :=
  have placed : PTime enc (place K) := .natFloorRat (by ptime) (.const _) (scaled_le K)
  PTime.polyTime ((placed.addNat (.const u.val)).divNat (.const K))

theorem abs_sub_cell_le (u : Fin K) (t : Estimate) : |(t.val - (gridPoint (cell u t)).val : ℝ)| ≤ 2 / K := by
  have pos : (0 : ℝ) < K := Nat.cast_pos.2 u.pos
  have below : (K * (cell u t).val : ℝ) ≤ place K t + K :=
    mod_cast (Nat.mul_div_le (place K t + u) K).trans (Nat.add_le_add_left u.2.le _)
  have above : (place K t + 1 : ℝ) ≤ K * ((cell u t).val + 1) :=
    mod_cast (Nat.le_add_right (place K t) u).trans_lt (Nat.lt_mul_div_succ (place K t + u) u.pos)
  refine (Estimate.abs_sub_clip_le t.abs_cast_le _).trans ?_
  have scaled : (t.val - (2 * (cell u t).val / K - 1 : ℚ) : ℝ) =
      2 / K * (((1 + t.val) / 2 * K ^ 2 - K * (cell u t).val) / K) := by
    push_cast
    field_simp
    ring
  rw [scaled, abs_mul, abs_of_pos (by positivity), abs_div, abs_of_pos pos]
  exact mul_le_of_le_one_right (by positivity) <| (div_le_one pos).2 <|
    abs_le.2 ⟨by linarith [place_le K t], by linarith [lt_place K t]⟩

/-- Hermite's identity. -/
private theorem sum_add_div (pos : 0 < K) (m : ℕ) : ∑ u ∈ range K, (m + u) / K = m := by
  induction m with
  | zero => exact sum_eq_zero fun u hu => by rw [zero_add, Nat.div_eq_of_lt (mem_range.1 hu)]
  | succ m ih =>
    have shift := (sum_range_succ' (fun u => (m + u) / K) K).symm.trans (sum_range_succ _ K)
    simp only [ih, add_zero, Nat.add_div_right m pos, ← add_assoc, add_right_comm m _ 1] at shift
    omega

/-- Each shift that separates two numbers accounts for at least one fine step between them. -/
theorem card_separating_le (pos : 0 < K) (t t' : Estimate) :
    (#{u : Fin K | cell u t ≠ cell u t'} : ℝ) ≤ K ^ 4 * (t.val - t'.val) ^ 2 + 2 := by
  wlog le : place K t ≤ place K t' generalizing t t'
  · simpa only [ne_comm, sub_sq_comm] using this t' t (not_le.1 le).le
  have sum_cell (t : Estimate) : ∑ u : Fin K, (cell u t).val = place K t :=
    (Fin.sum_univ_eq_sum_range (fun u => (place K t + u) / K) K).trans (sum_add_div pos _)
  have steps : #{u : Fin K | cell u t ≠ cell u t'} + place K t ≤ place K t' := by
    rw [card_filter, ← sum_cell t, ← sum_cell t', ← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    have : (cell u t).val ≤ cell u t' := Nat.div_le_div_right (Nat.add_le_add_right le u)
    split_ifs <;> omega
  have steps' : (#{u : Fin K | cell u t ≠ cell u t'} + place K t : ℝ) ≤ place K t' := mod_cast steps
  linarith [place_le K t', lt_place K t, sq_nonneg ((K : ℝ) ^ 2 * (t.val - t'.val) + 1 / 4)]

/-- Two random numbers that are close in mean square are usually rounded alike, for some shift. -/
theorem exists_shift (pos : 0 < K) {ρ : Law (Estimate × Estimate)}
    (close : ρ.ex (fun t => (t.1.val - t.2.val : ℝ) ^ 2) ≤ 1 / K ^ 4) :
    ∃ u : Fin K, ρ.pr (fun t => cell u t.1 ≠ cell u t.2) ≤ 3 / K := by
  have total : ∑ u : Fin K, ρ.pr (fun t => cell u t.1 ≠ cell u t.2) ≤ ∑ _u : Fin K, (3 / K : ℝ) :=
    calc _ = ρ.ex fun t => (#{u : Fin K | cell u t.1 ≠ cell u t.2} : ℝ) := (ρ.ex_card_filter _ _).symm
      _ ≤ ρ.ex fun t => K ^ 4 * (t.1.val - t.2.val) ^ 2 + 2 := ρ.ex_mono fun t => card_separating_le pos t.1 t.2
      _ ≤ 3 := by
        rw [Law.ex_add, Law.ex_const_mul, Law.ex_const]
        linarith [(le_div_iff₀ (by positivity)).1 close]
      _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
  obtain ⟨u, -, small⟩ := exists_le_of_sum_le ⟨⟨0, pos⟩, mem_univ _⟩ total
  exact ⟨u, small⟩

end Dichotomy
end OTThreshold
