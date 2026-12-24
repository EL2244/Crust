import Mathlib
import HybridGames

open scoped ENNReal NNReal Classical
open Matrix
namespace SoundnessGames
noncomputable section
section dom
open Real
variable {m n : Type} [Fintype m] [Fintype n]
def gw (Q : Matrix m m ℝ) (v : m → ℝ) : ℝ≥0∞ := ENNReal.ofReal (exp (-π * (v ⬝ᵥ Q *ᵥ v)))
theorem sym {Q : Matrix m m ℝ} (h : Qᵀ = Q) (x y : m → ℝ) : x ⬝ᵥ Q *ᵥ y = y ⬝ᵥ Q *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h, dotProduct_comm]
/-- Pythagoras for a linear image: precision Q = S⁻¹, image precision N = (T S Tᵀ)⁻¹. -/
theorem pyth (Q S : Matrix m m ℝ) (T : Matrix n m ℝ) (N : Matrix n n ℝ) (hQ : Qᵀ = Q) (hS : Q * S = 1)
    (hN : T * S * Tᵀ * N = 1) (x : m → ℝ) : ∃ p, T *ᵥ p = 0 ∧ ∀ k, T *ᵥ k = 0 → gw Q (k + x) = gw N (T *ᵥ x) * gw Q (k + p) := by
  set a := N *ᵥ (T *ᵥ x) with ha
  set u := S *ᵥ (Tᵀ *ᵥ a) with hu
  have Tu : T *ᵥ u = T *ᵥ x := by
    rw [hu, ha, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, hN, one_mulVec]
  have Qu : ∀ y, y ⬝ᵥ Q *ᵥ u = (T *ᵥ y) ⬝ᵥ a := fun y => by
    rw [hu, mulVec_mulVec, hS, one_mulVec, dotProduct_mulVec, vecMul_transpose]
  refine ⟨x - u, by rw [mulVec_sub, Tu, sub_self], fun k hk => ?_⟩
  rw [gw, gw, gw, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← add_sub_assoc]
  generalize hy : k + x = y
  have Ty : T *ᵥ y = T *ᵥ x := by rw [← hy, mulVec_add, hk, zero_add]
  rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, sym hQ u y, Qu, Qu, Tu, Ty, ← ha]; ring_nf
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
def fib (τ : X →+ Y) (h : Function.Surjective τ) : Y × τ.ker ≃ X where
  toFun z := z.2.1 + Function.surjInv h z.1
  invFun x := (τ x, ⟨x - Function.surjInv h (τ x), by simp [AddMonoidHom.mem_ker, Function.surjInv_eq]⟩)
  left_inv z := by
    have : τ (z.2.1 + Function.surjInv h z.1) = z.1 := by
      rw [map_add, AddMonoidHom.mem_ker.1 z.2.2, zero_add, Function.surjInv_eq h]
    ext <;> simp [this]
  right_inv x := by simp
/-- **Domination step.** W = coset Gaussian on ι X + c (precision Q), D = coset Gaussian on κ Y + d (precision (T S Tᵀ)⁻¹); the derived point is
T(ι x + c) - om = κ(τ x) + d. Kernel and target lattices smooth (all coset masses within the ratio R). -/
theorem dom (Q S : Matrix m m ℝ) (T : Matrix n m ℝ) (N : Matrix n n ℝ) (hQ : Qᵀ = Q) (hS : Q * S = 1)
    (hN : T * S * Tᵀ * N = 1) (Ns : Nᵀ = N) (ι : X →+ m → ℝ) (κ : Y →+ n → ℝ) (τ : X →+ Y) (su : Function.Surjective τ)
    (hc : ∀ x, T *ᵥ ι x = κ (τ x)) (c : m → ℝ) (d om : n → ℝ) (hd : T *ᵥ c = d + om)
    (R mK mY : ℝ≥0∞) (K0 : mK ≠ 0) (KK1 : mK ≠ ∞) (Y0 : mY ≠ 0) (Y1 : mY ≠ ∞) (R1 : R ≠ ∞)
    (sK : ∀ p, T *ᵥ p = 0 → mK ≤ ∑' k : τ.ker, gw Q (ι k + p) ∧ ∑' k : τ.ker, gw Q (ι k + p) ≤ R * mK)
    (sY : ∀ p, mY ≤ ∑' y, gw N (κ y + p) ∧ ∑' y, gw N (κ y + p) ≤ R * mY)
    (D : PMF Y) (hD : ∀ y, D y = gw N (κ y + d) * (∑' y, gw N (κ y + d))⁻¹)
    (W : PMF X) (hW : ∀ x, W x = gw Q (ι x + c) * (∑' x, gw Q (ι x + c))⁻¹)
    (o s lam : ℝ) (l0 : 0 ≤ lam) (ho : om ⬝ᵥ N *ᵥ om ≤ o) :
    Dom D W τ (ENNReal.ofReal (exp (π * s)) * R ^ 2) (ENNReal.ofReal (exp (-π * (lam * (s - o) - lam ^ 2 * o))) * R) := by
  intro φ φ1
  have key : ∀ ψ : Y → ℝ≥0∞, (∑' y, gw N (κ y + (d + om)) * ψ y) * mK ≤ ∑' x, gw Q (ι x + c) * ψ (τ x) ∧
      ∑' x, gw Q (ι x + c) * ψ (τ x) ≤ (∑' y, gw N (κ y + (d + om)) * ψ y) * (R * mK) := fun ψ => by
    rw [← (fib τ su).tsum_eq, ENNReal.tsum_prod', ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
    have : ∀ y, ∃ p, T *ᵥ p = 0 ∧ ∑' k : τ.ker, gw Q (ι (fib τ su (y, k)) + c) * ψ (τ (fib τ su (y, k))) =
        gw N (κ y + (d + om)) * ψ y * ∑' k : τ.ker, gw Q (ι k + p) := fun y => by
      obtain ⟨p, p0, hp⟩ := pyth Q S T N hQ hS hN (ι (Function.surjInv su y) + c)
      refine ⟨p, p0, ?_⟩
      rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun k => ?_
      have k0 := AddMonoidHom.mem_ker.1 k.2
      show gw Q (ι (k.1 + Function.surjInv su y) + c) * ψ (τ (k.1 + Function.surjInv su y)) = _
      rw [map_add, add_assoc, hp _ (by rw [hc, k0, map_zero]), map_add, k0, zero_add, mulVec_add, hc, hd, Function.surjInv_eq su]; ring
    constructor <;> refine ENNReal.tsum_le_tsum fun y => ?_ <;> obtain ⟨p, p0, hp⟩ := this y <;> rw [hp] <;> gcongr
    exacts [(sK p p0).1, (sK p p0).2]
  have ZW : ∑' x, gw Q (ι x + c) ≤ R * mY * (R * mK) := by
    have := (key fun _ => 1).2
    simp only [mul_one] at this
    exact this.trans (by gcongr; exact (sY _).2)
  have R0 : R ≠ 0 := fun z => Y0 (by simpa [z] using (sY 0).1.trans (sY 0).2)
  set A := ∑' y, gw N (κ y + (d + om)) * φ y
  have eW : A * mY⁻¹ ≤ R ^ 2 * Ex W fun x => φ (τ x) := by
    have : Ex W (fun x => φ (τ x)) = (∑' x, gw Q (ι x + c) * φ (τ x)) * (∑' x, gw Q (ι x + c))⁻¹ := by
      rw [Ex, ← ENNReal.tsum_mul_right]; exact tsum_congr fun x => by rw [hW]; ring
    rw [this]
    calc A * mY⁻¹ = R ^ 2 * (A * mK * (R * mY * (R * mK))⁻¹) := by
          rw [ENNReal.mul_inv (by simp [R0, Y0]) (by simp [R0, K0]), ENNReal.mul_inv (by simp [R0]) (by simp [R1]),
            ENNReal.mul_inv (by simp [R0]) (by simp [R1])]
          calc _ = A * mY⁻¹ * (R * R⁻¹) * (R * R⁻¹) * (mK * mK⁻¹) := by
                rw [ENNReal.mul_inv_cancel R0 R1, ENNReal.mul_inv_cancel K0 KK1]; simp
            _ = _ := by ring
      _ ≤ _ := by gcongr; exact (key φ).1
  have pt : ∀ y, gw N (κ y + d) * φ y ≤ ENNReal.ofReal (exp (π * s)) * (gw N (κ y + (d + om)) * φ y) +
      ENNReal.ofReal (exp (-π * (lam * (s - o) - lam ^ 2 * o))) * gw N (κ y + (d - lam • om)) := fun y => by
    rw [← add_assoc, ← add_sub_assoc]; generalize κ y + d = v
    by_cases h : 2 * (v ⬝ᵥ N *ᵥ om) + o ≤ s
    · refine le_add_right ?_
      rw [← mul_assoc]; gcongr
      rw [gw, gw, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; gcongr
      rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, sym Ns om v]
      nlinarith [pi_pos]
    · refine le_add_left ((mul_le_of_le_one_right' (φ1 y)).trans ?_)
      rw [gw, gw, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; gcongr
      rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, mulVec_smul, dotProduct_smul, dotProduct_smul,
        smul_dotProduct, smul_dotProduct, sym Ns om v]
      simp only [smul_eq_mul]
      have a := mul_le_mul_of_nonneg_left ho (sq_nonneg lam)
      have b := mul_le_mul_of_nonneg_left (not_le.1 h).le l0
      nlinarith [pi_pos]
  calc Ex D φ = (∑' y, gw N (κ y + d) * φ y) * (∑' y, gw N (κ y + d))⁻¹ := by
        rw [Ex, ← ENNReal.tsum_mul_right]; exact tsum_congr fun x => by rw [hD]; ring
    _ ≤ (ENNReal.ofReal (exp (π * s)) * A + ENNReal.ofReal (exp (-π * (lam * (s - o) - lam ^ 2 * o))) * (R * mY)) * mY⁻¹ := by
        gcongr
        · refine (ENNReal.tsum_le_tsum pt).trans ?_
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]; gcongr; exact (sY _).2
        · exact (sY _).1
    _ ≤ _ := by
        rw [add_mul, mul_assoc, mul_assoc, mul_assoc, mul_assoc, ENNReal.mul_inv_cancel Y0 Y1, mul_one]; gcongr
/-- constants: |om| ≤ 1/23, a ≥ 2^-22, R ≤ 1.002 give ρ ≤ 2.012, τ ≤ a/100 (s = .2212, lam = 58). -/
theorem consts (a R : ℝ) (ha : 1 / 2 ^ 22 ≤ a) (R0 : 0 ≤ R) (hR : R ≤ 1.002) :
    exp (π * 0.2212) * R ^ 2 ≤ 2.012 ∧ exp (-π * (58 * (0.2212 - 1 / 529) - 58 ^ 2 * (1 / 529))) * R ≤ a / 100 := by
  have p1 := pi_lt_d4; have p2 := pi_gt_d4; have l1 := log_two_gt_d9; have l2 := log_two_lt_d9
  constructor
  · have : exp (π * 0.2212) ≤ 2 * 1.00181 := by
      calc _ ≤ exp (log 2 + 0.0018) := exp_le_exp.2 (by nlinarith)
        _ ≤ _ := by
          rw [exp_add, exp_log two_pos]; gcongr
          have := add_one_le_exp (-0.0018 : ℝ)
          rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)] at this
          exact this.trans (by norm_num)
    calc _ ≤ (2 * 1.00181 * 1.002 ^ 2 : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  · have : exp (-π * (58 * (0.2212 - 1 / 529) - 58 ^ 2 * (1 / 529))) ≤ (2 ^ 28 * 1.57)⁻¹ := by
      calc _ ≤ exp (-((28:ℕ) * log 2 + 0.57)) := exp_le_exp.2 (by push_cast; nlinarith)
        _ ≤ _ := by
          rw [Real.exp_neg, Real.exp_add, exp_nat_mul, exp_log two_pos]; gcongr
          linarith [add_one_le_exp (0.57 : ℝ)]
    calc _ ≤ ((2 ^ 28 * 1.57)⁻¹ * 1.002 : ℝ) := by gcongr
      _ ≤ 1 / 2 ^ 22 / 100 := by norm_num
      _ ≤ _ := by gcongr
end dom
end
end SoundnessGames
#print axioms SoundnessGames.dom
#print axioms SoundnessGames.consts
