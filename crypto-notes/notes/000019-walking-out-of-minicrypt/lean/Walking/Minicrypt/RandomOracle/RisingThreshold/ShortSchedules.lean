import Walking.Minicrypt.RandomOracle.RisingThreshold.BuildingSchedules
/-! Proves that short schedules for the sequential attack exist: for a size parameter μ≥1 and 0<δ≤1, loss at most δ is
achieved by a schedule of length at most (16μ+δ)/δ², and by one of length at most 42μ/δ. -/
namespace HeavyQueries
open QueryModel Scheduling

theorem short_sq {μ δ : Rat} (hμ : 1 ≤ μ) (h0 : 0 < δ) (h1 : δ ≤ 1) :
    ∃ (N : Nat) (s : Numbers), N * (δ * δ) ≤ 16 * μ + δ ∧ Schedule μ N s ∧ s.W 0 ≤ δ ∧
      s.V N = 6 * (δ / 8) := by
  obtain ⟨N, s, hN, hs, a1, a2, a3, a4⟩ := second (μ := μ) (c := δ / 8) (by grind) (by grind) (by grind)
  refine ⟨N, s, ?_, hs, ?_, a4⟩
  · have dd := Rat.mul_pos h0 h0
    have p1 := Rat.mul_le_mul_of_nonneg_right hμ (Rat.le_of_lt dd)
    have p2 := Rat.mul_pos dd h0
    grind
  · unfold Numbers.W; grind

theorem short_lin {μ δ : Rat} (hμ : 1 ≤ μ) (h0 : 0 < δ) (h1 : δ ≤ 1) :
    ∃ (N : Nat) (s : Numbers), N * δ ≤ 42 * μ ∧ Schedule μ N s ∧ s.W 0 ≤ δ ∧
      (s.V N = 6 * (1 / 20) ∨ s.V N = 6 * (δ / 8)) := by
  have m0 : 0 < μ := by grind
  by_cases h : 2 / 5 ≤ δ
  · obtain ⟨N, s, hN, hs, a1, a2⟩ := short_sq hμ h0 h1
    refine ⟨N, s, le_of_mul h0 ?_, hs, a1, Or.inr a2⟩
    have p1 := Rat.mul_le_mul_of_nonneg_right hμ (Rat.le_of_lt h0)
    have p2 := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt m0)
    grind
  · obtain ⟨N, s, hN, hs, a1, a2, a3, a4⟩ := second (μ := μ) (c := 1 / 20) m0 (by grind) (by grind)
    obtain ⟨r, r0, er⟩ := exists_inv (show 0 < δ / 8 by grind)
    have r1 : 20 ≤ r := le_of_mul h0 (by grind)
    obtain ⟨n, n1, n2⟩ := exists_ceil (a := 5) (b := 26 * μ * (r - 20)) (by grind)
      (Rat.mul_nonneg (by grind) (by grind))
    obtain ⟨s', hs', f1, f2, f3, f4⟩ := phase1 m0 hs a1 a2 a3 a4 n (δ / 8) r (by grind) (by grind) r1 n1
    refine ⟨N + n, s', ?_, hs', ?_, Or.inl f4⟩
    · have p1 : (N : Rat) + n ≤ 26 / 5 * μ * r := by clear er; grind
      have p2 := Rat.mul_le_mul_of_nonneg_right p1 (Rat.le_of_lt h0)
      have e : 26 / 5 * μ * r * δ = 208 / 5 * μ := by grind
      rw [e] at p2
      rw [Rat.natCast_add]
      clear er e
      grind
    · unfold Numbers.W; rw [f1, f2, f3]; clear er; grind

end HeavyQueries
