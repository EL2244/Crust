import FoldTower.ParameterRowsHold
import FoldTower.CountedParameterRows
/-! Further numbers of the parameter tables. -/
set_option maxRecDepth 100000
open Finset
open scoped NNReal
namespace FoldTowerTests
lemma Row.sound_nil {xs : List Row} (h : xs.all (·.check []) = true) : ∀ x ∈ xs, x.Holds :=
  fun x hx => Row.sound (List.all_eq_true.1 h x hx)

theorem rowsCount_hold : rowsCount.length = 27 ∧ ∀ x ∈ rowsCount, x.Holds :=
  ⟨rfl, Row.sound_nil (by decide +kernel)⟩
theorem rowsTuned_hold : rowsTuned.length = 3 ∧ (∀ x ∈ rowsTuned, x.Holds) ∧
    Bits (575 * (2 ^ 31 / 2 ^ 192)) 0 14370 :=
  ⟨rfl, Row.sound_nil (by decide +kernel),
    bits_of (u := 575 * (2 ^ 31 / 2 ^ 192)) (by decide +kernel) (le_of_eq (by push_cast; rfl))⟩
theorem rowsMerge_hold : rowsMerge.length = 2 ∧ ∀ x ∈ rowsMerge, x.Holds :=
  ⟨rfl, Row.sound_nil (by decide +kernel)⟩

lemma not_bits {x : ℝ≥0} {u : ℚ} {g N : ℕ} (h : bitsOK u g N = false) (hx : (x : ℝ) = u) : ¬ Bits x g N := by
  intro hb
  refine of_decide_eq_false h ((Rat.cast_le (K := ℝ)).1 ?_)
  have := pow_le_pow_left₀ (by positivity) hb 100
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (_ : ℝ)), ← Real.rpow_mul (by norm_num),
    show -(N : ℝ) / 100 * (100 : ℕ) = -(N : ℝ) by push_cast; ring, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, ← one_div, le_div_iff₀ (by positivity), hx] at this
  push_cast
  exact this

lemma pts_cast (q n A t L m : ℕ) :
    (ptsErr q n A t L m : ℝ) = ((((A - 1 : ℕ) : ℚ) / n) ^ t + L * m / q : ℚ) := by
  rw [ptsErr]; generalize A - 1 = d; simp

/-- The listed bits at the points are rounded down exactly. -/
theorem rows_tight : ∀ x ∈ rows, ¬ Bits (ptsErr x.q x.n x.A x.t x.Lp x.m) x.gp (x.bp + 1) := fun x hx =>
  not_bits (by revert x; decide +kernel) (pts_cast ..)

/-- One query fewer passes on exactly five of the 28 levels. -/
theorem rows_fewer : ∀ i : Fin 28, ∀ x ∈ rows[i.1]?,
    (Bits (ptsErr x.q x.n x.A (x.t - 1) x.Lp x.m) x.gp 13200 ↔ i.1 ∈ [0, 10, 18, 23, 27]) := by
  have : ∀ i : Fin 28, ∀ x ∈ rows[i.1]?, bitsOK (((x.A - 1 : ℕ) / x.n) ^ (x.t - 1) + x.Lp * x.m / x.q)
      x.gp 13200 = decide (i.1 ∈ [0, 10, 18, 23, 27]) := by decide +kernel
  intro i x hx
  have := this i x hx
  exact ⟨fun hb => by_contra fun h => not_bits (this.trans (decide_eq_false h)) (pts_cast ..) hb,
    fun h => bits_of (this.trans (decide_eq_true h)) (pts_cast ..).le⟩

/-- An example: format 5, level 1. -/
theorem example_figures : cc (2 ^ 21) 304852 284 = 6289 ∧ 304852 + (4 - 1) * 284 = 305704 ∧
    2 ^ 128 * eta (2 ^ 128) (JJ (2 ^ 21) 44288 304852) 776 4 (((19 : ℕ) / (2 ^ 128 : ℕ)) ^ 7) < 1123 ∧
    776 + 6289 + 2 + 1123 < 2 ^ 13 ∧ Bits ((305703 / 2 ^ 21) ^ 40) 0 11112 := by
  refine ⟨by decide, by decide, ?_, by decide,
    bits_of (u := (305703 / 2 ^ 21) ^ 40) (by decide +kernel) (le_of_eq (by push_cast; rfl))⟩
  have := eta_le (q := 2 ^ 128) (J := JJ (2 ^ 21) 44288 304852) (D := 776) (R := 4) (l := 19) (τ := 7)
    (θ := fun i => ([1, 1, 1, 11222].getD i 0 : ℕ) / (10 * 2 ^ 128)) (fun i => by positivity)
    (by decide +kernel)
  generalize eta _ _ _ _ _ = e at this ⊢
  have h : (2 : ℝ) ^ 128 * e < 1123 := by
    simp only [sum_range_succ, sum_range_zero, List.getD_cons_succ, List.getD_cons_zero] at this
    push_cast at this
    linarith
  exact_mod_cast h

/-- Values and slopes: `τ (R + 1)` elements of 16 bytes; `τ = τ' + 3` at a top's level 0 (`R = 8`). -/
theorem rows_bytes : ∀ x ∈ rows, match x.wn with
    | .values _ τ' => if x.R = 8 then 16 * (τ' + 3) * (x.R + 1) = 2016 else 16 * τ' * (x.R + 1) ∈ [384, 560]
    | _ => True := by
  simp [rows]
end FoldTowerTests
