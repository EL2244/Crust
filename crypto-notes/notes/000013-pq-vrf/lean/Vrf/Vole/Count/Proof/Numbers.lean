import Vrf.Vole.Count.Statement.Tree
/-! # The numbers of the parameter sets -/
noncomputable section
namespace Vrf.Vole.Count
open Finset

/-- Chernoff's bound at μ = a/E, from q/t ≤ e ≤ p/t and exp(μ) ≥ e^m (1 + μ - m) for the whole part m of μ. -/
theorem chernoff_le {p q t a E K x : ℕ} (hp : Real.exp 1 ≤ p / t) (hq : q / t ≤ Real.exp 1) (q0 : 0 < q) (t0 : 0 < t)
    (E0 : 0 < E) (K0 : 0 < K) (x0 : 0 < x)
    (h : p ^ x * a ^ x * t ^ (a / E) * E * K ≤ t ^ x * (x * E) ^ x * q ^ (a / E) * (E + a % E)) :
    chernoff (a / E) x ≤ 1 / K := by
  have ha : (a : ℝ) = E * (a / E : ℕ) + (a % E : ℕ) := by exact_mod_cast (Nat.div_add_mod a E).symm
  generalize a / E = m at *
  generalize a % E = r at *
  have low : (q / t : ℝ) ^ m * ((E + r) / E) ≤ Real.exp (a / E) := by
    rw [ha, show ((E : ℝ) * m + r) / E = m * 1 + r / E by field_simp, Real.exp_add, Real.exp_nat_mul]
    gcongr
    rw [add_div, div_self (by positivity), add_comm]; exact Real.add_one_le_exp _
  rw [chernoff, Real.rpow_natCast, Real.exp_neg]
  calc _ ≤ ((q / t : ℝ) ^ m * ((E + r) / E))⁻¹ * (p / t * (a / E) / x) ^ x := by gcongr
    _ = (p : ℝ) ^ x * a ^ x * t ^ m * E / (t ^ x * (x * E) ^ x * q ^ m * (E + r)) := by
        simp only [div_pow, mul_pow]; field_simp
    _ ≤ _ := by rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact_mod_cast h
/-- Cap in whole numbers, for 2^d leaves and e bits. -/
def capNat (d e x : ℕ) : Bool :=
  let a := 2 ^ d * 2 ^ 127; let m := a / 2 ^ e
  a < x * 2 ^ e && 27182818286 ^ x * a ^ x * (10 ^ 10) ^ m * 2 ^ e * (2 ^ 268 * (2 * 2 ^ d)) ≤
    (10 ^ 10) ^ x * (x * 2 ^ e) ^ x * 27182818283 ^ m * (2 ^ e + a % 2 ^ e)
theorem cap_of_nat {d e x : ℕ} (h : capNat d e x) : Cap (2 ^ d) (2 ^ e) x := by
  simp only [capNat, Bool.and_eq_true, decide_eq_true_eq] at h
  have k := chernoff_le (Real.exp_one_lt_d9.le.trans_eq (by norm_num)) (le_of_eq_of_le (by norm_num) Real.exp_one_gt_d9.le)
    (by norm_num) (by norm_num) (by positivity) (by positivity) (Nat.pos_of_mul_pos_right ((Nat.zero_le _).trans_lt h.1)) h.2
  have k' := (Nat.cast_lt (α := ℝ)).2 h.1
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at k k'
  exact ⟨(div_lt_iff₀ (by positivity)).2 k', k.trans_eq (by rw [zpow_neg, zpow_ofNat, inv_eq_one_div, div_div])⟩
theorem le_rpow {P a : ℕ} (h : P ^ 10 ≤ 2 ^ a) : (P : ℝ) ≤ 2 ^ (a / 10 : ℝ) := by
  refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) ?_
  rw [← Real.rpow_natCast (2 ^ _), ← Real.rpow_mul (by norm_num), show (a / 10 * (10 : ℕ) : ℝ) = a by simp, Real.rpow_natCast]
  exact_mod_cast h
/-- The depths and bytes that occur. -/
def levels : List (ℕ × ℕ) := [(17, 16), (18, 4), (19, 3), (20, 3), (21, 2), (22, 1), (23, 2), (26, 2)].flatMap
  fun (c, k) => (List.range' 7 k).map (·, c)
theorem sets_small : sets.length = 274 ∧ ∀ z ∈ sets, 17 ≤ z.2.2 ∧ 7 ≤ z.2.1 / z.1 ∧ z.2.1 / z.1 ≤ 22 := by decide +kernel
theorem listed : Listed := by unfold Listed; decide +kernel
theorem numbers : Numbers := by
  have good : ∀ y ∈ levels, capNat y.1 (8 * y.2) (least y.1 y.2) := by decide +kernel
  have caps : ∀ z ∈ sets, z.1 ≤ 32 ∧ ((z.2.1 / z.1, z.2.2) ∈ levels ∧ (0 < z.2.1 % z.1 → (z.2.1 / z.1 + 1, z.2.2) ∈ levels)) ∧
      points z.1 z.2.1 z.2.2 ^ 3 ≤ 6 * 2 ^ 384 := by decide +kernel
  refine ⟨fun z hz => ⟨(caps z hz).1, fun i => cap_of_nat (good (_, z.2.2) ?_), ?_⟩, ?_, ?_⟩
  · split_ifs with h
    exacts [(caps z hz).2.1.2 (by omega), (caps z hz).2.1.1]
  · have : (points z.1 z.2.1 z.2.2 : ℝ) ^ 3 ≤ 6 * 2 ^ 384 := by exact_mod_cast (caps z hz).2.2
    rw [div_le_iff₀ (by norm_num), zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat, show (512 : ℕ) = 384 + 128 from rfl, pow_add,
      ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact this.trans_eq (by field_simp)
  · exact (le_rpow (a := 1126) (by decide +kernel)).trans_eq (by norm_num)
  · exact (le_rpow (a := 1231) (by decide +kernel)).trans_eq (by norm_num)
/-- No smaller x passes the same test at the two sets for Ascon, and B is above 112.5 and 123. -/
theorem tight : ¬ capNat 12 136 113 ∧ ¬ capNat 13 136 147 ∧ ¬ capNat 8 136 52 ∧ ¬ capNat 9 136 61 ∧
    2 ^ 1125 < points 9 112 17 ^ 10 ∧ 2 ^ 123 < points 14 117 17 := by decide +kernel
end Vrf.Vole.Count
