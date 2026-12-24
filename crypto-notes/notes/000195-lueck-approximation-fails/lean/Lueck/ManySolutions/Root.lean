import Lueck.Background.PolynomialFunctions
import Lueck.ManySolutions.TwoVariables

/-!
# A root lowers the degree

Let `P` be a power of the size of the field. Given the Taylor expansion of a function about a point at position
`(a, b)`, reduce it modulo `x ^ P` and `y ^ P` and substitute `(-a, -b)`. The result is the value at that point of the
Frobenius root `φ₀₀` of Section 2. The root keeps the values above the origin, and divides the degree along a line by
`P`.
-/

noncomputable section

open Polynomial Finset

namespace Lueck.Plane

variable {F : Type} [Field F] {P : ℕ}

/-- Reduces a polynomial in one variable modulo `X ^ P`, and substitutes `-a`. -/
def lineRoot (P : ℕ) (a : F) : F[X] →ₗ[F] F where
  toFun ψ := ∑ i ∈ range P, ψ.coeff i * (-a) ^ i
  map_add' _ _ := by simp [add_mul, sum_add_distrib]
  map_smul' _ _ := by simp [mul_sum, mul_assoc]

theorem lineRoot_apply (a : F) (ψ : F[X]) : lineRoot P a ψ = ∑ i ∈ range P, ψ.coeff i * (-a) ^ i := rfl

/-- Reduces a polynomial modulo `x ^ P` and `y ^ P`, and substitutes `(-a, -b)`. -/
def root (P : ℕ) (a b : F) (Φ : F[X][X]) : F := ∑ j ∈ range P, (-b) ^ j * lineRoot P a (Φ.coeff j)

theorem lineRoot_congr (a : F) {ψ ψ' : F[X]} (h : X ^ P ∣ ψ - ψ') : lineRoot P a ψ = lineRoot P a ψ' := by
  rw [← sub_eq_zero, ← map_sub]
  exact sum_eq_zero fun i hi => mul_eq_zero_of_left (X_pow_dvd_iff.1 h i (mem_range.1 hi)) _

theorem root_congr (a b : F) {Φ Ψ : F[X][X]} (h : x ^ P ∣ Φ - Ψ) : root P a b Φ = root P a b Ψ := by
  obtain ⟨Θ, h⟩ := h
  refine sum_congr rfl fun j _ => congrArg _ (lineRoot_congr a ⟨Θ.coeff j, ?_⟩)
  rw [← coeff_sub, h, x, ← map_pow, coeff_C_mul]

theorem root_swap (a b : F) (Φ : F[X][X]) : root P b a (Bivariate.swap Φ) = root P a b Φ := by
  simp only [root, lineRoot_apply, Bivariate.coeff_swap, mul_sum]
  exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

theorem root_origin (hP : 0 < P) (Φ : F[X][X]) : root P 0 0 Φ = aevalAeval 0 0 Φ := by
  obtain ⟨P, rfl⟩ := Nat.exists_eq_add_one.2 hP
  rw [coe_aevalAeval_eq_evalEval, evalEval, C_0]
  simp [root, lineRoot_apply, sum_range_succ', coeff_zero_eq_eval_zero]

variable [Fintype F] {k : ℕ} (hP : P = Fintype.card F ^ k)

include hP

/-- Along a line, the root keeps the powers whose exponents are multiples of `P`, and divides those exponents by `P`.
The reason is that `(X + t) ^ P = X ^ P + t`. -/
theorem lineRoot_pow (t : F) (e : ℕ) : lineRoot P t ((X + C t) ^ e) = 0 ^ (e % P) * t ^ (e / P) := by
  have pos : 0 < P := hP ▸ pow_pos Fintype.card_pos k
  have frobenius : (X + C t) ^ P - C t = X ^ P := by
    rw [hP, FiniteField.add_pow_card_pow, ← map_pow, FiniteField.pow_card_pow, add_sub_cancel_right]
  have reduce : X ^ P ∣ (X + C t) ^ e - t ^ (e / P) • (X + C t) ^ (e % P) := by
    have := (sub_dvd_pow_sub_pow ((X + C t) ^ P) (C t) (e / P)).mul_right ((X + C t) ^ (e % P))
    rwa [frobenius, sub_mul, ← pow_mul, ← pow_add, Nat.div_add_mod, ← map_pow, ← smul_eq_C_mul] at this
  rw [lineRoot_congr t reduce, map_smul, lineRoot_apply, ← eval_eq_sum_range' (by simpa using Nat.mod_lt e pos)]
  simp [mul_comm]

theorem lineRoot_mem {d : ℕ} {ψ : F[X]} (h : ψ.natDegree < P * (d + 1)) :
    (fun t => lineRoot P t (ψ.comp (X + C t))) ∈ degreeAtMost F d := by
  simp only [comp, eval₂_eq_sum_range' C h, ← smul_eq_C_mul, map_sum, map_smul, lineRoot_pow hP, smul_eq_mul,
    ← mul_assoc]
  exact degreeAtMost.sum fun e he =>
    degreeAtMost.monomial _ (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (mem_range.1 he)))

/-- **The root has degree at most `d` along a row,** however large the weight `D` is, once `P` exceeds it. The
coefficient of `yʲ`, for `j < P`, has degree at most `D + d j < (d + 1) P` in `x`. -/
theorem root_shift_mem {d D : ℕ} {Φ : F[X][X]} (h : WeightLE d D Φ) (hD : D < P) (b : F) :
    (fun t => root P t b (shift t Φ)) ∈ degreeAtMost F d := by
  simp only [root, coeff_shift]
  refine degreeAtMost.sum fun j hj => Submodule.smul_mem _ ((-b) ^ j) (lineRoot_mem hP ?_)
  calc (Φ.coeff j).natDegree ≤ D + d * j := natDegree_le_iff_coeff_eq_zero.2 fun i hi => h i j (mod_cast hi)
    _ < P + d * P := Nat.add_lt_add_of_lt_of_le hD (Nat.mul_le_mul_left d (mem_range.1 hj).le)
    _ = P * (d + 1) := by ring

end Lueck.Plane
