import RefutingSat.Dense.Tests
import RefutingSat.Dense.Solver
import RefutingSat.Statements.PartTwo
import Shared.LinearAlgebra.GrowthTactic

/-!
# The hint problem from dense formulas (Section 10)

    formula ─ Tests ─→ quasirandom system ─ Walks ─→ reliable walks for most variables
            ─ Votes, Locks ─→ locks for all variables ─ Solver ─→ a solver for the hint problem refutes

This file chooses the sizes.
-/

noncomputable section
namespace RefutingSat
open Filter

/-- A hint problem with `2 ^ u` secret bits holds a formula with about `2 ^ (u / C)` variables. -/
theorem hintIsHard_of_dense : ∃ C > 0, ∃ C', ∀ᶠ v : ℕ in atTop, ∀ u L, C * v ≤ u → u ≤ 2 * C * v →
    L ≤ 2 ^ (v / 400 + 1) → Hard 3 (2 ^ v) ⌊dense (2 ^ v)⌋₊ (2 ^ (C' * (L + u))) → HintIsHard u L := by
  obtain ⟨d, system⟩ := Dense.exists_hard_system
  obtain ⟨K, e, solver⟩ := Dense.hintIsHard_of_hardToTell 401 d
  obtain ⟨c, poly⟩ := exists_budget_le_two_pow e
  obtain ⟨C, hC⟩ : ∃ C, C = c * (d + 1) + 1 := ⟨_, rfl⟩
  have grows : Tendsto (fun v : ℕ => 2 ^ (v / 380)) atTop atTop := by growth
  have short : ∀ᶠ v : ℕ in atTop, K * (2 ^ (v / 400 + 1) + 1 + 2 * C * v) ≤ 2 ^ (v / 380) := by growth
  refine ⟨C, by omega, 2 * c + d + 1, ?_⟩
  filter_upwards [system, grows.eventually solver, short, eventually_ge_atTop (400 * 400)]
    with v ⟨X, I, _, _, _, H, explicit, tell⟩ solver short large u L below above level hard
  have v_le : v ≤ u := (Nat.le_mul_of_pos_left v (by omega)).trans below
  have pow {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right two_pos h
  refine solver explicit ((pow (by omega)).trans explicit.few_variables) (by rw [← pow_mul]; exact pow (by omega))
    ((poly ((d + 1) * v) (Nat.mul_pos d.succ_pos (by omega)) _ (pow (by nlinarith))).trans (pow (by subst hC; nlinarith)))
    ((Nat.mul_le_mul_left K (by omega)).trans short) (tell _ (hard.mono le_rfl ?_))
  calc _ ≤ 2 ^ ((2 * c + d) * (L + u)) + 2 ^ ((2 * c + d) * (L + u)) :=
        Nat.add_le_add ((poly _ (by omega) _ le_rfl).trans
          (pow (by nlinarith [Nat.zero_le (d * (L + u)), Nat.zero_le (c * L)])))
          (pow (Nat.mul_le_mul (by omega) (by omega)))
    _ ≤ _ := by rw [← two_mul, ← pow_succ', Nat.succ_mul _ (L + u)]; exact pow (by omega)

/-- **Proposition 10.2.** -/
theorem hints_at_each_length : HintsAtEachLength := by
  obtain ⟨C, pos, C', reduction⟩ := hintIsHard_of_dense
  refine ⟨C, pos, C' * (2 * C + 1) + 1, Nat.succ_pos _, fun model => ?_⟩
  filter_upwards [reduction, eventually_ge_atTop 3] with v reduction large u L below above level hard
  refine reduction u L below above ?_ ((hard.hard (large.trans Nat.lt_two_pow_self.le)).mono le_rfl
    (Nat.pow_le_pow_right two_pos ?_))
  · refine (Nat.pow_le_pow_iff_left (n := 400) (by omega)).1 (level.trans ?_)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by omega)
  · have : L + u ≤ (2 * C + 1) * (L + v) := by nlinarith [Nat.zero_le (C * L)]
    nlinarith [Nat.mul_le_mul_left C' this]

/-- **Theorem 10.1.** -/
theorem hints_from_dense_formulas : HintsFromDenseFormulas := by
  obtain ⟨C, pos, C', reduction⟩ := hintIsHard_of_dense
  have scale : Tendsto (· / C) atTop atTop := Nat.tendsto_div_const_atTop pos.ne'
  -- It is enough to compare the two sides at the largest `u` that belongs to each `v`.
  have general {model size} {level : ℕ → ℕ} (mono : Monotone level) (hard : RefutationIsHard model 3 dense size)
      (fits : ∀ᶠ v : ℕ in atTop, level (C * (v + 1)) ≤ 2 ^ (v / 800) ∧
        (2 : ℝ) ^ (C' * (level (C * (v + 1)) + C * (v + 1))) ≤ size (2 ^ v)) : HintsAreHard level := by
    filter_upwards [scale.eventually reduction, scale.eventually hard.hard, scale.eventually fits,
      scale.eventually (eventually_ge_atTop 1)] with u reduction hard fits one
    have above := (Nat.lt_mul_div_succ u pos).le
    refine reduction u _ (Nat.mul_div_le u C) (above.trans (by nlinarith))
      (((mono above).trans fits.1).trans (Nat.pow_le_pow_right two_pos (by omega)))
      (hard _ _ (Nat.floor_le (by unfold dense; positivity)) (le_trans ?_ fits.2))
    exact_mod_cast Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left C' (Nat.add_le_add (mono above) above))
  refine fun model => ⟨fun hard j => ?_, fun δ δ_pos hard => ?_⟩
  · refine general (fun _ _ => Nat.mul_le_mul_left j) (hard (2 * (C' * (j + 1) * C))) (.and (by growth) ?_)
    filter_upwards [eventually_ge_atTop 1] with v large
    rw [← pow_mul]
    exact pow_le_pow_right₀ one_le_two (by nlinarith [Nat.mul_le_mul_left (C' * (j + 1) * C) large])
  · obtain ⟨r, large⟩ := exists_nat_gt (max 800 δ⁻¹)
    obtain ⟨big, inverse⟩ := max_lt_iff.1 large
    have r_pos : (0 : ℝ) < r := by linarith
    have smaller : (r : ℝ)⁻¹ < δ := inv_lt_of_inv_lt₀ δ_pos inverse
    have slower : (r : ℝ)⁻¹ < 800⁻¹ := inv_strictAnti₀ (by norm_num) big
    have r_pos' : 0 < r := Nat.cast_pos.1 r_pos
    refine ⟨C * r, Nat.mul_pos pos r_pos',
      general (fun _ _ h => Nat.pow_le_pow_right two_pos (Nat.div_le_div_right h)) hard ?_⟩
    simp only [Nat.mul_div_mul_left _ _ pos]
    have exponent : ∀ᶠ v : ℕ in atTop, ((C' * (2 ^ ((v + 1) / r) + C * (v + 1)) : ℕ) : ℝ) ≤ ((2 : ℝ) ^ v) ^ δ := by growth
    refine .and (by growth) (exponent.mono fun v h => ?_)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two h

end RefutingSat
