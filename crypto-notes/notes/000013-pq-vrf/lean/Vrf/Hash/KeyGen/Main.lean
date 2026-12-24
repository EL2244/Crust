import Vrf.Hash.KeyGen.Proof.Sum
import Vrf.Hash.KeyGen.Proof.Bits
/-! # Theorem 8 of d-hash -/
noncomputable section
namespace Vrf.Hash.KeyGen.Main
open Classical Common Vrf.Core Vrf.Bounds
open scoped ENNReal

theorem general : General := by
  intro P D Y S x a ν M _ shows C hC dig β Q K E v σ _ h
  set N := total Q K E v M with hN
  have l2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have b0 := h.nonneg
  have n1 : 0 ≤ σ * Real.log 2 / Q := by positivity
  have n2 : 0 ≤ ((K : ℝ) + Q * E) / M := by positivity
  by_cases big : 1 / 2 < (N : ℝ) ^ 2 * β
  · have : 0 ≤ success S x a ν M shows C hC Q := ENNReal.toReal_nonneg
    linarith
  have e : (N : ℝ≥0∞) * (N * .ofReal β) = .ofReal (N ^ 2 * β) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]; ring
  have := lose_le (M := M) (hC := hC) (ε := .ofReal β) (N := N) h.complete h.bound h.counts h.sees h.fresh
    (fun z z' y n => by
      rw [mean_ind]; exact (ENNReal.le_ofReal_iff_toReal_le (event_ne_top _ _) b0).2 (h.spread z z' y n))
    (by rw [hN, total]; nlinarith [Nat.zero_le (M * E)])
    (by rw [e]; exact (ENNReal.ofReal_le_ofReal (not_lt.1 big)).trans (by rw [ENNReal.ofReal_div_of_pos two_pos]; simp))
  have Q0 : (Q : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne Q
  have M0 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne M
  have t1 := ENNReal.div_ne_top (ENNReal.ofReal_ne_top (r := σ * Real.log 2)) Q0
  have t2 := ENNReal.div_ne_top (ENNReal.natCast_ne_top (K + Q * E)) M0
  have t3 : 3 * ENNReal.ofReal (N ^ 2 * β) ≠ ⊤ := ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  rw [e] at this
  have := ENNReal.toReal_mono (by simp only [ne_eq, ENNReal.add_eq_top, t1, t2, t3]; simp) this
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨t1, t2⟩) t3, ENNReal.toReal_add t1 t2] at this
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at this
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at this
  rw [success, System.chance, pr_random]
  set G := ((owner S shows).game ((owner S shows).predicts 1)).run (attacker S x a ν M shows C hC Q) ()
  have s : ex ν G (fun _ => none) (fun b _ => ind b) + ex ν G (fun _ => none) (fun b _ => ind ¬b) = 1 := by
    rw [← ex_add]; simp only [ind_add_ind_not, ex_const]
  have s' := congrArg ENNReal.toReal s
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans s.le))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans s.le)), ENNReal.toReal_one] at s'
  push_cast at this
  linarith
theorem cost : Cost := by
  intro P Y S x a ν M _ shows C hC Q K E v _ h pk
  refine ⟨fun i => ((calls_learn h _ i).1.bind fun s => (calls_left (asks_predict h.guess)).1.bind (b := 0) fun _ => .pure _ _).mono ?_,
    fun i => ((calls_learn h _ i).2.bind fun s => (calls_left (asks_predict h.guess)).2.bind (b := 0) fun _ => .pure _ _).mono ?_⟩
  · have := Nat.mul_le_mul_right (M * E + v) (Nat.succ_le_of_lt i.2); rw [Nat.succ_mul] at this; omega
  · have := i.2; omega
theorem shares {K E σ : ℕ} (h1 : 2 * σ ≠ 0) (h2 : 10 * (K + 2 * σ * E) ≠ 0) : (0.553 : ℝ) ≤
    1 - σ * Real.log 2 / (2 * σ : ℕ) - (K + (2 * σ : ℕ) * E) / (10 * (K + 2 * σ * E) : ℕ) := by
  have a : (σ : ℝ) ≠ 0 := by exact_mod_cast (by omega : σ ≠ 0)
  have b : (K + 2 * σ * E : ℝ) ≠ 0 := by exact_mod_cast (by omega : K + 2 * σ * E ≠ 0)
  push_cast
  rw [show σ * Real.log 2 / (2 * σ) = Real.log 2 / 2 by field_simp,
    show ((K : ℝ) + 2 * σ * E) / (10 * (K + 2 * σ * E)) = 1 / 10 by field_simp]
  linarith [Real.log_two_lt_d9]
theorem claim : Claim := fun S x a ν shows C hC dig β K E v σ i j h => by
  linarith [general S x a ν (10 * (K + 2 * σ * E)) shows C hC dig β _ K E v σ h, shares i.ne j.ne]
theorem figures : Figures := fun S x a ν shows C hC dig h => by
  refine ⟨?_, fun pk => (cost S x a ν _ shows C hC _ _ _ _ h.counts pk).imp_left (·.mono (by norm_num))⟩
  have := general S x a ν (10 * (2 ^ 22 + 2 ^ 31 * 2 ^ 22)) shows C hC dig _ _ _ _ _ _ h
  have s := shares (K := 2 ^ 22) (E := 2 ^ 22) (σ := 2 ^ 30) (by norm_num) (by norm_num)
  refine le_trans ?_ this
  norm_num [total] at s ⊢
  linarith
theorem bits : Bits := KeyGen.bits
end Vrf.Hash.KeyGen.Main
