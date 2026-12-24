import PlainMinRank.Relations.Parameters

/-!
# Noisy relations from the primitives (Sections 11.2 and 11.3)

The public tensors of a decomposition do not look uniform, but they are so few that the solution of a planted low-rank system can
cancel them all (`contracts`). What is left is a pseudorandom list with a secret combination of low rank. A second such list,
with the same secret, then makes one factor of the noise uniform (`Contracts.floodedRelation`).
-/

noncomputable section
namespace PlainMinRank

/-- The proportions of Step 1 of Lemma 11.2. The system must have an equation for each of about `4 ^ e` tensors, and `2 ^ e` must
exceed the rank of its solution times that of a cut. The margin `γ` leaves room for both. -/
theorem Relations.exists_proportions {μ γ : ℝ} (one : 1 < μ) (two : μ < 2) (pos : 0 < γ) :
    ∃ h d e : ℕ, 0 < h ∧ h + d + 1 = e ∧ (3 + 2 * e : ℝ) ≤ (h + e) * μ ∧ (μ - 1 - 2 * γ) * (h + e) ≤ d := by
  obtain ⟨L, large⟩ := exists_nat_ge (max (6 / γ) (6 / (μ - 1)))
  rw [max_le_iff, div_le_iff₀ pos, div_le_iff₀ (by linarith)] at large
  have hL : (0 : ℝ) ≤ L := L.cast_nonneg
  obtain ⟨e, low, high⟩ : ∃ e : ℕ, (e : ℝ) ≤ (L * μ - 3) / 2 ∧ (L * μ - 3) / 2 < e + 1 :=
    ⟨_, Nat.floor_le (by linarith [large.2]), Nat.lt_floor_add_one _⟩
  have lt : e < L := by exact_mod_cast (by nlinarith : (e : ℝ) < L)
  have gt : L < 2 * e := by exact_mod_cast (by linarith [large.2] : (L : ℝ) < 2 * e)
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le' lt.le
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (show h < e by omega)
  push_cast at low high large
  exact ⟨h, d, _, by omega, rfl, by push_cast; linarith, by push_cast; linarith [large.1]⟩

/-- **Lemma 11.4.** The overhead of the relations is a constant multiple of their gain. For each gain, they take one decomposition
and one planted system. -/
theorem hasRelations {μ γ : ℝ} (one : 1 < μ) (two : μ < 2) (pos : 0 < γ) :
    ∃ R L : ℕ, 0 < L ∧ L ≤ R ∧ ∀ (l : Filter Scale) [Regime l] (W g F : ℕ), 0 < g → 4 * W + R * g ≤ F * g →
      (∀ᶠ s in l, ∀ N, s.q = 2 ^ N → ∃ ρ lam c M z, s.tests.CanDecompose s.ε ρ lam c M F (N * g) z) →
      (∀ᶠ s in l, ∀ N, s.q = 2 ^ N → s.tests.PlantedSystem s.ε μ γ (L * (N * g))) →
      HasRelations l W (R * g) g := by
  obtain ⟨h, d, e, h_pos, moved, equations, rank⟩ := Relations.exists_proportions one two pos
  refine ⟨11 * e, h + e, by omega, by omega, fun l _ W g F g_pos fits can system p m b w hp hm hb low high rows members => ?_⟩
  refine Regime.absorb (6 * (e * g)) ?_
  filter_upwards [can, system, Regime.power_of_two (l := l), Regime.large (l := l) (2 ^ 3), Regime.small_of_le l, Regime.pos l]
    with s can system ⟨N, unit⟩ large rare ε_pos
  obtain ⟨ρ, lam, c, M, z, can⟩ := can N unit
  have hN : 3 ≤ N := (Nat.pow_le_pow_iff_right one_lt_two).1 (unit ▸ large)
  have hν : N ≤ N * g := Nat.le_mul_of_pos_right N g_pos
  have hh : N * g ≤ h * (N * g) := Nat.le_mul_of_pos_left _ h_pos
  have he : h * (N * g) + d * (N * g) + N * g = e * (N * g) := by rw [← moved]; ring
  have scale {a b : ℕ} (h : a ≤ b) := Nat.mul_le_mul_left N h
  have nonneg : (0 : ℝ) ≤ N * g := by positivity
  -- The gain is `N g` bits, and all the proportions are multiplied by that.
  have contracts := Relations.contracts (N := 7 * (e * (N * g)) + 4 * (N * W)) can (by rw [← Nat.add_mul]; exact system N unit)
    hh he (by linarith [scale fits, Nat.zero_le (d * (N * g))])
    (by push_cast; linarith [mul_le_mul_of_nonneg_right equations nonneg])
    (by push_cast; linarith [mul_le_mul_of_nonneg_right rank nonneg])
  simp only [unit, ← Nat.pow_mul]
  rw [Nat.mul_sub N p g]
  refine contracts.floodedRelation (by omega) (by omega) ?_ (by linarith [scale hp, scale hm, scale hb])
    (by linarith [scale rows, Nat.zero_le (e * (N * g))]) (by linarith [scale low, Nat.zero_le (e * (N * g))]) (scale high)
    (by linarith [scale members, Nat.zero_le (e * (N * g))]) (by linarith [scale (Nat.sub_add_cancel high).ge]) ?_
  · exact (rare _ (unit.trans_le (Exponents.le (by omega)))).trans (le_add_of_nonneg_right (by positivity))
  · have both : 1 + 2 ^ (3 * (h * (N * g))) ≤ 2 ^ (3 * (h * (N * g)) + 1) := by
      have := (3 * (h * (N * g))).two_pow_pos
      omega
    rw [show N * (6 * (e * g)) = 6 * (e * (N * g)) by ring]
    refine Exponents.loss_le ε_pos.le (Exponents.mul_le (a := e * (N * g) + 1) le_rfl both (by omega)) ?_
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc, one_add_mul]

end PlainMinRank
