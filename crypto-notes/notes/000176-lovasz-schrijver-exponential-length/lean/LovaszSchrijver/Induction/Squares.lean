import Shared.Probability.Uniform

/-!
# Squares (Lemma 6.3)

The center `ξ` of a square `(ψ - ξ)²` depends on the row, so we write it as a mixture of the two nearest quantiles `lo` and
`hi` of `ψ`. The square becomes a nonnegative combination of `(ψ - lo)²`, `(ψ - hi)²` and `(ψ - lo)(ψ - hi)`. The last of
these is negative, but only on the thin slice between the two quantiles.
-/

namespace LSLowerBound
open Finset

/-- A number inside the range of `Q` is a mixture of two consecutive members. -/
theorem exists_consecutive {Q : Finset ℝ} {ξ : ℝ} (below : ∃ q ∈ Q, q ≤ ξ) (above : ∃ q ∈ Q, ξ < q) :
    ∃ lo ∈ Q, ∃ hi ∈ Q, lo < hi ∧ (∀ q ∈ Q, q ≤ lo ∨ hi ≤ q) ∧ ∃ α, 0 ≤ α ∧ α ≤ 1 ∧ ξ = α * lo + (1 - α) * hi := by
  obtain ⟨lo, hlo, greatest⟩ := exists_max_image _ id (filter_nonempty_iff.2 below)
  obtain ⟨hi, hhi, least⟩ := exists_min_image _ id (filter_nonempty_iff.2 above)
  simp only [mem_filter, id] at hlo hhi greatest least
  have : 0 < hi - lo := by linarith [hlo.2, hhi.2]
  exact ⟨lo, hlo.1, hi, hhi.1, sub_pos.1 this,
    fun q hq => (le_or_gt q ξ).imp (fun h => greatest q ⟨hq, h⟩) fun h => least q ⟨hq, h⟩,
    (hi - ξ) / (hi - lo), div_nonneg (by linarith [hhi.2]) this.le, (div_le_one this).2 (by linarith [hlo.2]),
    by field_simp; ring⟩

/-- If the slice between `lo` and `hi` has a small share of the weight `v`, then the negative part of `(ψ - lo)(ψ - hi)` is
much smaller than the Cauchy–Schwarz inequality allows. -/
theorem negative_part_sq_le {Y : Type} (C : Law Y) {v ψ : Y → ℝ} {lo hi ζ : ℝ} (nonneg : ∀ y, 0 ≤ v y) (ζ0 : 0 ≤ ζ)
    (lt : lo < hi) (thin : (C.ex fun y => if lo < ψ y ∧ ψ y < hi then v y else 0) ≤ ζ * C.ex v) :
    (C.ex fun y => v y * max (-((ψ y - lo) * (ψ y - hi))) 0) ^ 2 ≤
      4 * ζ * ((C.ex fun y => v y * (ψ y - lo) ^ 2) * C.ex fun y => v y * (ψ y - hi) ^ 2) := by
  let moment (t : ℝ) := C.ex fun y => v y * (ψ y - t) ^ 2
  have moment_nonneg (t) : 0 ≤ moment t := C.ex_nonneg _ fun y => mul_nonneg (nonneg y) (sq_nonneg _)
  -- The Cauchy–Schwarz inequality, with one factor confined to the slice.
  have confined (t t' : ℝ) (ends : t = lo ∧ t' = hi ∨ t = hi ∧ t' = lo) :
      (C.ex fun y => v y * max (-((ψ y - lo) * (ψ y - hi))) 0) ^ 2 ≤ moment t * (ζ * ((hi - lo) ^ 2 * C.ex v)) := by
    have cauchy := C.ex_mul_sq_le (fun y => √(v y) * (ψ y - t))
      fun y => √(v y) * if lo < ψ y ∧ ψ y < hi then t' - ψ y else 0
    simp only [mul_pow, Real.sq_sqrt (nonneg _)] at cauchy
    refine le_trans (le_of_eq (congrArg (· ^ 2) (C.ex_congr fun y => ?_)))
      (cauchy.trans (mul_le_mul_of_nonneg_left ?_ (moment_nonneg t)))
    · rw [mul_mul_mul_comm, Real.mul_self_sqrt (nonneg y)]
      split_ifs with inside
      · rw [max_eq_left (by nlinarith [inside.1, inside.2])]
        obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := ends <;> ring
      · rw [max_eq_right (by rcases not_and_or.1 inside with h | h <;> nlinarith [not_lt.1 h])]
        ring
    · rw [mul_left_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left thin (sq_nonneg _))
      rw [← C.ex_const_mul]
      refine C.ex_mono fun y => ?_
      split_ifs with inside
      · refine (mul_comm ..).trans_le (mul_le_mul_of_nonneg_right ?_ (nonneg y))
        obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ := ends <;> nlinarith [inside.1, inside.2]
      · simp
  -- No value is close to both ends.
  have spread : (hi - lo) ^ 2 * C.ex v ≤ 2 * (moment lo + moment hi) := by
    rw [← C.ex_add, ← C.ex_const_mul, ← C.ex_const_mul]
    exact C.ex_mono fun y => by linarith [mul_nonneg (nonneg y) (sq_nonneg (2 * ψ y - lo - hi))]
  change _ ≤ 4 * ζ * (moment lo * moment hi)
  have := moment_nonneg lo
  have := moment_nonneg hi
  rcases le_total (moment lo) (moment hi) with h | h
  · calc _ ≤ _ := confined lo hi (.inl ⟨rfl, rfl⟩)
      _ ≤ moment lo * (ζ * (4 * moment hi)) := by gcongr _ * (_ * ?_); linarith
      _ = _ := by ring
  · calc _ ≤ _ := confined hi lo (.inr ⟨rfl, rfl⟩)
      _ ≤ moment hi * (ζ * (4 * moment lo)) := by gcongr _ * (_ * ?_); linarith
      _ = _ := by ring

end LSLowerBound
