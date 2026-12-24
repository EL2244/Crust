import DecodingToLWE.Attackers
import DecodingToLWE.Statements
import DecodingToLWE.Tools.Enlarging
import DecodingToLWE.Translation.Stages

/-! # All-Rates-LPN, in both forms

The paper states All-Rates-LPN for circuits and the rates k ^ (-a). The proof uses it for programs and the rates t / k. Below
every rate of one kind lies one of the other kind, and noise can be added. So the two forms are equivalent. -/

noncomputable section
namespace DecodingToLWE
open Classical Filter
open Cryptography (lpn)
variable {𝒜 : Attackers}

theorem sparseEntry_two {η : ℝ} (nonneg : 0 ≤ η) (le : η ≤ 1) : sparseEntry (ZMod 2) η = bernoulliBit η :=
  ext_ex fun F => by rw [ex_bit nonneg le, ex_bernoulliBit nonneg le, add_comm]

/-- The working form of LPN is the problem of the shared library. -/
theorem LPN_eq {η : ℝ} (k m : ℕ) (nonneg : 0 ≤ η) (le : η ≤ 1) :
    LPN (Fin m) (Fin k) (ZMod 2) η = ⟨(lpn k m η).sample, (lpn k m η).matrix.prod (unif _)⟩ :=
  congrArg (fun ψ => uniformEquations (ZMod 2) (Fin m) (Fin k) (iid ψ (Fin m))) (sparseEntry_two nonneg le)

theorem AllRatesLPN.forPrograms (h : AllRatesLPN 𝒜) : @AllRatesLPNForPrograms 𝒜.subroutines := fun e a => by
  let _ := 𝒜.subroutines
  have two : (2 : ℝ) ≤ (e + 2 : ℕ) := by exact_mod_cast Nat.le_add_left 2 e
  have small : ((e + 2 : ℕ) : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have pos : 0 < ((e + 2 : ℕ) : ℝ)⁻¹ := inv_pos.2 (by linarith)
  refine eventually_atTop.1 ?_
  filter_upwards [h (1 - ((e + 2 : ℕ) : ℝ)⁻¹) ⟨by linarith, by linarith⟩ a ((a + 20) * 100), eventually_ge_atTop 2]
    with k h large t m lo hi hm
  have k0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have t0 : 0 < t := Nat.pos_of_ne_zero fun zero => by
    have := lo.trans (Nat.pow_le_pow_left (show t ≤ 1 by omega) e)
    rw [one_pow] at this; omega
  have lower : (k : ℝ) ^ (-(1 - ((e + 2 : ℕ) : ℝ)⁻¹)) ≤ t / k := by
    rw [neg_sub, Real.rpow_sub_one k0.ne']
    gcongr
    rw [Real.rpow_inv_le_iff_of_pos k0.le t.cast_nonneg (by linarith)]
    exact_mod_cast lo.trans (Nat.pow_le_pow_right t0 (by omega))
  have half : (t : ℝ) / k ≤ 1 / 2 := by rw [div_le_div_iff₀ k0 two_pos, one_mul, mul_comm]; exact_mod_cast hi
  have nonneg := Real.rpow_nonneg k0.le (-(1 - ((e + 2 : ℕ) : ℝ)⁻¹))
  generalize (k : ℝ) ^ (-(1 - ((e + 2 : ℕ) : ℝ)⁻¹)) = η at *
  have hard : ProgramHard (LPN (Fin (k ^ a)) (Fin k) (ZMod 2) η).adv (k ^ (a + 20)) := by
    rw [LPN_eq _ _ nonneg (by linarith)]
    rw [pow_mul] at h
    exact 𝒜.programHard_of_indist (UnarySize.f2.samples _ _) (by poly) (by poly) h
  exact (hard.noisier (L' := k ^ (a + 15)) nonneg lower half (Nat.pow_pos (by omega)) (by poly)).equations_mono
    (by simpa using hm) le_rfl (Nat.pow_pos (by omega)) (by poly)

/-- A real power of `k` is at least its `E`-th root, for large `E`. -/
theorem exists_root_le_rpow {x : ℝ} (pos : 0 < x) : ∃ E > 0, ∀ t k : ℕ, 1 ≤ k → t ^ E ≤ k → (t : ℝ) ≤ (k : ℝ) ^ x := by
  obtain ⟨E, large⟩ := exists_nat_gt (1 / x)
  have E0 : 0 < E := Nat.cast_pos.1 ((one_div_pos.2 pos).trans large)
  refine ⟨E, E0, fun t k one le => le_of_pow_le_pow_left₀ E0.ne' (Real.rpow_nonneg k.cast_nonneg x) ?_⟩
  rw [← Real.rpow_mul_natCast k.cast_nonneg]
  exact le_trans (by exact_mod_cast le) (Real.self_le_rpow_of_one_le (by exact_mod_cast one) ((div_lt_iff₀' pos).1 large).le)

theorem AllRatesLPN.ofPrograms (h : @AllRatesLPNForPrograms 𝒜.subroutines) : AllRatesLPN 𝒜 := fun a ⟨a0, a1⟩ c j => by
  let _ := 𝒜.subroutines
  obtain ⟨E, E0, belowRate⟩ := exists_root_le_rpow (sub_pos.2 a1)
  obtain ⟨F, -, belowInverse⟩ := exists_root_le_rpow a0
  show ∀ᶠ k in atTop, _
  filter_upwards [eventually_atTop.2 (h (E + 1 + 1) ((c + j + 10) * 100 + 5)), eventually_ge_atTop 2, eventually_ge_atTop (2 ^ F),
    Large.base (E := E + 1) (by omega) (eventually_ge_atTop 2)] with k h large larger ⟨t, two, lo, _, hi⟩
  have k0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have pos : ∀ a, 0 < k ^ a := fun _ => Nat.pow_pos (by omega)
  have lower : (t : ℝ) / k ≤ (k : ℝ) ^ (-a) := by
    rw [show -a = 1 - a - 1 by ring, Real.rpow_sub_one k0.ne']
    exact div_le_div_of_nonneg_right (belowRate t k (by omega) ((Nat.pow_le_pow_right (by omega) E.le_succ).trans lo)) k0.le
  have half : (k : ℝ) ^ (-a) ≤ 1 / 2 := by
    rw [Real.rpow_neg k0.le, one_div]
    exact inv_anti₀ two_pos (by exact_mod_cast belowInverse 2 k (by omega) larger)
  have few : 2 * t ≤ k :=
    ((Nat.mul_le_mul_right t two).trans ((sq t).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))).trans lo
  have hard := (h t (k ^ c) hi.le few (by poly)).noisier (L' := k ^ ((c + j + 10) * 100)) (by positivity) lower half (pos _)
    (by poly)
  rw [pow_mul] at hard
  replace hard : ProgramHard (LPN (Fin (k ^ c)) (Fin k) (ZMod 2) ((k : ℝ) ^ (-a))).adv _ := hard
  rw [LPN_eq _ _ (Real.rpow_nonneg k0.le _) (by linarith)] at hard
  have le : k ^ j ≤ k ^ (c + j + 10) := by poly
  exact (𝒜.indist_of_programHard (UnarySize.f2.samples _ _) (by poly) (by poly) hard).mono le (one_div_nat_le (pos j) le)

end DecodingToLWE
