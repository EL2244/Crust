import Vrf.Lattice.Statement.Claims
/-! # The numbers of step 6 -/
namespace Vrf.Lattice.Claims

theorem tail_le {m N E b k : ℕ} {V : ℚ} (hV : 0 ≤ V) (hm : 2 * m ≤ 2 ^ k)
    (h : ((b + k : ℕ) : ℚ) * 0.6931471808 ≤ (E - 9 / 16) ^ 2 / (2 * (V + 2 / 3 * N * (9 / 16) ^ 2))) :
    Leftover.tail m N (2 / 3) V (9 / 16) E ≤ 1 / 2 ^ b := by
  have h' : ((b + k : ℕ) : ℝ) * 0.6931471808 ≤ (E - 9 / 16) ^ 2 / (2 * (V + 2 / 3 * N * (9 / 16) ^ 2)) := by
    have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this ⊢; convert this using 2
  have e : Real.exp (-(((b + k : ℕ) : ℝ) * Real.log 2)) = 1 / 2 ^ (b + k) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, one_div]
  have hm' : (2 * m : ℝ) ≤ 2 ^ k := by exact_mod_cast hm
  calc _ ≤ (2 : ℝ) ^ k * (1 / 2 ^ (b + k)) := by
        rw [Leftover.tail, ← e, neg_div]
        gcongr
        exact (mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (by positivity)).trans h'
    _ = _ := by rw [pow_add]; field_simp
/-- `Holds`, with the variance proxy V of the summed noise in place of M/3. -/
def Step6.HoldsWith (S : Step6) (V : ℝ) (lucky twice : ℕ) : Prop := Fits S.P ∧ S.Q' * S.g = S.P.Q * S.P.q ∧
  1 / 2 + (S.P.q / S.g : ℝ) ≤ 9 / 16 ∧ (1 ≤ S.E ∧ 0 < S.M) ∧ S.Q' ^ (256 * S.P.n6 + S.P.m) * 2 ^ (2 * (4 * S.P.T)) ≤ 2 ^ S.M ∧
  Leftover.tail S.P.m (S.P.n6 * 256) (2 / 3) V (9 / 16) S.E ≤ 1 / 2 ^ lucky ∧ fragile S.P S.B ^ 2 ≤ 1 / 2 ^ twice
/-- The checks, for V = c·M. -/
def Step6.Checks (S : Step6) (c : ℚ) (lucky twice k : ℕ) : Prop :=
  (S.P.m ∣ 8 ∧ 1 ≤ S.P.longest ∧ S.P.places S.P.longest ≤ S.P.logQ) ∧ S.logD ≤ S.P.logQ ∧ 16 * S.P.q ≤ S.g ∧ (1 ≤ S.E ∧ 0 < S.M) ∧
  S.P.q ≤ 2 ^ bits S.P.q ∧ 2 * S.P.m ≤ 2 ^ k ∧ ((lucky + k : ℕ) : ℚ) * 0.6931471808 ≤
    (S.E - 9 / 16) ^ 2 / (2 * (S.M * c + 2 / 3 * (S.P.n6 * 256 : ℕ) * (9 / 16) ^ 2)) ∧ fragile S.P S.B ^ 2 ≤ 1 / 2 ^ twice
instance (S : Step6) (c lucky twice k) : Decidable (S.Checks c lucky twice k) := by unfold Step6.Checks; infer_instance
theorem holdsWith (S : Step6) {lucky twice : ℕ} {c : ℚ} (c0 : 0 ≤ c) (k : ℕ) (h : S.Checks c lucky twice k) :
    S.HoldsWith (S.M * c) lucky twice := by
  obtain ⟨a, b, c, c', d, e, f, g⟩ := h
  refine ⟨a, ?_, ?_, c', ?_, by exact_mod_cast tail_le (by positivity) e f, g⟩
  · rw [Step6.Q', Step6.g, Params.Q, mul_right_comm, ← pow_add, Nat.add_sub_cancel' b]
  · have : (16 * S.P.q : ℝ) ≤ S.g := by exact_mod_cast c
    have p : (0 : ℝ) < S.g := by unfold Step6.g; positivity
    have : (S.P.q / S.g : ℝ) ≤ 1 / 16 := by rw [div_le_iff₀ p]; linarith
    linarith
  · rw [Step6.M, pow_add 2, mul_comm _ (S.logD + _), pow_mul 2 (S.logD + _), pow_add 2 S.logD, ← mul_assoc 2 4, show 2 * 4 = 8 from rfl]
    unfold Step6.Q'
    gcongr
theorem holds (S : Step6) {lucky twice : ℕ} (k : ℕ) (h : S.Checks (1 / 3) lucky twice k) : S.Holds lucky twice := by
  have := holdsWith S (by norm_num) k h
  rwa [show (S.M * (1 / 3 : ℚ) : ℝ) = S.M / 3 by push_cast; ring] at this
theorem numbers : Numbers :=
  ⟨holds _ 3 (by decide +kernel), holds _ 3 (by decide +kernel), holds _ 4 (by decide +kernel), holds _ 4 (by decide +kernel),
    holds _ 4 (by decide +kernel), holds _ 4 (by decide +kernel), holds _ 3 (by decide +kernel), holds _ 3 (by decide +kernel),
    by decide +kernel, by decide +kernel⟩
theorem noClaim : NoClaim := by unfold NoClaim; decide +kernel
end Vrf.Lattice.Claims
