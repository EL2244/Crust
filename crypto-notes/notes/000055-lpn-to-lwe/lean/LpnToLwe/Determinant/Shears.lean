import Mathlib

/-!
# Functions of a matrix along a shear

A matrix is the sequence `z` of its columns. A *shear* adds to every other column a multiple of the next one. A
determinant does not see most of these changes, so a sum of products of minors of the columns `0, …, i` is a polynomial
in just one of the multipliers. `HasDerivative` collects what the reader needs to know about such a function and its
derivative in column `i`. The sum rule and the product rule reduce these facts to the case of a single minor.
-/

noncomputable section
namespace LpnToLwe.Determinant
open Finset Polynomial

variable {K M ι : Type} [Field K] [AddCommGroup M] [Module K M]

/-- Add `c a` times column `a + 1` to column `a`, for all `a` that have the parity of `p`. -/
def shear (p : ℕ) (c : ℕ → K) (z : ℕ → M) (a : ℕ) : M := if a % 2 = p % 2 then z a + c a • z (a + 1) else z a

@[simp] theorem shear_zero (p : ℕ) (z : ℕ → M) : shear p (fun _ => (0 : K)) z = z := by ext; simp [shear]

theorem shear_self (p : ℕ) (c : ℕ → K) (z : ℕ → M) : shear p c z p = z p + c p • z (p + 1) := ite_eq_left rfl

/-- The paper's `i*`: the one of `i - 1` and `i` that has the parity of `p`. -/
def moved (i p : ℕ) : ℕ := if i % 2 = p % 2 then i else i - 1

/-- Along each shear, `F` is a polynomial of degree at most `d` in the multiplier of column `i - 1` or `i`. -/
def DegreeAlong (i d : ℕ) (F : (ℕ → M) → K) : Prop :=
  ∀ p z, ∃ P : K[X], P.natDegree ≤ d ∧ ∀ c : ℕ → K, F (shear p c z) = P.eval (c (moved i p))

variable {i d d' : ℕ} {e e' : K} {v : M} {F F' G G' : (ℕ → M) → K}

namespace DegreeAlong

theorem const (a : K) : DegreeAlong i d fun _ : ℕ → M => a := fun _ _ => ⟨C a, by simp, by simp⟩

theorem add (hF : DegreeAlong i d F) (hG : DegreeAlong i d G) : DegreeAlong i d fun z => F z + G z := fun p z =>
  let ⟨P, degP, hP⟩ := hF p z
  let ⟨Q, degQ, hQ⟩ := hG p z
  ⟨P + Q, natDegree_add_le_of_degree_le degP degQ, by simp [hP, hQ]⟩

theorem mul (hF : DegreeAlong i d F) (hG : DegreeAlong i d' G) : DegreeAlong i (d + d') fun z => F z * G z :=
  fun p z =>
  let ⟨P, degP, hP⟩ := hF p z
  let ⟨Q, degQ, hQ⟩ := hG p z
  ⟨P * Q, natDegree_mul_le_of_le degP degQ, by simp [hP, hQ]⟩

end DegreeAlong

/-- `D z` is the derivative of `F` at `z` as column `i` moves. The function `F` has degree at most `d` in each column,
and is homogeneous of degree `e` in column `i`. -/
structure HasDerivative (i d : ℕ) (e : K) (F : (ℕ → M) → K) (D : (ℕ → M) → M →ₗ[K] K) : Prop where
  /-- Adding an earlier column to column `i` changes nothing. -/
  earlier : ∀ z, ∀ a < i, D z (z a) = 0
  /-- Euler's identity. -/
  euler : ∀ z, D z (z i) = e * F z
  /-- Along the shear that moves column `i`, the linear coefficient is the derivative towards the next column. -/
  slope : ∀ z, ∃ P : K[X], P.natDegree ≤ d ∧ P.coeff 1 = D z (z (i + 1)) ∧ ∀ c : ℕ → K, F (shear i c z) = P.eval (c i)
  degree : DegreeAlong i d F
  degree_derivative : ∀ v, DegreeAlong i d fun z => D z v

/-- `F'` is the derivative of `F` as column `i` moves in the direction `v`. -/
def Differentiates (i d : ℕ) (e : K) (v : M) (F F' : (ℕ → M) → K) : Prop :=
  ∃ D, HasDerivative i d e F D ∧ ∀ z, D z v = F' z

namespace Differentiates

theorem congr (h : Differentiates i d e v F F') (eq : ∀ z, F' z = G' z) : Differentiates i d e v F G' := funext eq ▸ h

theorem const (a : K) (homogeneous : e * a = 0) : Differentiates i d e v (fun _ => a) fun _ => 0 :=
  ⟨0, ⟨by simp, fun _ => homogeneous.symm, fun _ => ⟨C a, by simp⟩, .const a, fun _ => .const 0⟩, fun _ => rfl⟩

theorem add (hF : Differentiates i d e v F F') (hG : Differentiates i d e v G G') :
    Differentiates i d e v (fun z => F z + G z) fun z => F' z + G' z := by
  obtain ⟨D, hD, DF⟩ := hF
  obtain ⟨E, hE, EG⟩ := hG
  refine ⟨fun z => D z + E z, ⟨fun z a ha => by simp [hD.earlier z a ha, hE.earlier z a ha],
    fun z => by simp [hD.euler, hE.euler, mul_add], fun z => ?_, hD.degree.add hE.degree,
    fun v => (hD.degree_derivative v).add (hE.degree_derivative v)⟩, by simp [DF, EG]⟩
  obtain ⟨P, degP, slopeP, hP⟩ := hD.slope z
  obtain ⟨Q, degQ, slopeQ, hQ⟩ := hE.slope z
  exact ⟨P + Q, natDegree_add_le_of_degree_le degP degQ, by simp [slopeP, slopeQ], by simp [hP, hQ]⟩

theorem mul (hF : Differentiates i d e v F F') (hG : Differentiates i d' e' v G G') :
    Differentiates i (d + d') (e + e') v (fun z => F z * G z) fun z => F z * G' z + G z * F' z := by
  obtain ⟨D, hD, DF⟩ := hF
  obtain ⟨E, hE, EG⟩ := hG
  refine ⟨fun z => F z • E z + G z • D z, ⟨fun z a ha => by simp [hD.earlier z a ha, hE.earlier z a ha],
    fun z => by simp [hD.euler, hE.euler]; ring, fun z => ?_, hD.degree.mul hE.degree, fun v =>
      (hD.degree.mul (hE.degree_derivative v)).add (add_comm d' d ▸ hE.degree.mul (hD.degree_derivative v))⟩,
    by simp [DF, EG]⟩
  obtain ⟨P, degP, slopeP, hP⟩ := hD.slope z
  obtain ⟨Q, degQ, slopeQ, hQ⟩ := hE.slope z
  refine ⟨P * Q, natDegree_mul_le_of_le degP degQ, ?_, by simp [hP, hQ]⟩
  have P₀ : F z = P.eval 0 := by simpa using hP fun _ => 0
  have Q₀ : G z = Q.eval 0 := by simpa using hQ fun _ => 0
  rw [mul_coeff_one, slopeP, slopeQ, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, ← P₀, ← Q₀, mul_comm _ (G z)]
  rfl

theorem const_mul (h : Differentiates i d e v F F') (a : K) :
    Differentiates i d e v (fun z => a * F z) fun z => a * F' z := by
  simpa using (const (d := 0) a (zero_mul a)).mul h

theorem sum (s : Finset ι) {F F' : ι → (ℕ → M) → K} (h : ∀ t, Differentiates i d e v (F t) (F' t)) :
    Differentiates i d e v (fun z => ∑ t ∈ s, F t z) fun z => ∑ t ∈ s, F' t z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact const 0 (mul_zero e)
  | insert t s ht ih => simpa only [sum_insert ht] using (h t).add ih

/-- The product rule, when only the factor `t` has a non-zero derivative in the direction `v`. -/
theorem prod [Fintype ι] (t : ι) {e : ι → K} {F F' : ι → (ℕ → M) → K} (one : Differentiates i 1 (e t) v (F t) (F' t))
    (others : ∀ s ≠ t, Differentiates i 1 (e s) v (F s) (fun _ => 0) ∧ F s = F' s) :
    Differentiates i (Fintype.card ι) (∑ s, e s) v (fun z => ∏ s, F s z) fun z => ∏ s, F' s z := by
  classical
  have rest (S : Finset ι) (hS : t ∉ S) :
      Differentiates i #S (∑ s ∈ S, e s) v (fun z => ∏ s ∈ S, F s z) fun _ => 0 := by
    induction S using Finset.induction_on with
    | empty => exact const 1 (zero_mul 1)
    | insert s S hs ih =>
      rw [mem_insert, not_or] at hS
      simpa [hs, add_comm 1] using (others s (Ne.symm hS.1)).1.mul (ih hS.2)
  have all := (rest (univ.erase t) (by simp)).mul one
  simp only [card_erase_add_one, sum_erase_add, prod_erase_mul, mem_univ, mul_zero, add_zero] at all
  refine all.congr fun z => ?_
  rw [prod_congr rfl fun s hs => congrFun (others s (ne_of_mem_erase hs)).2 z, prod_erase_mul _ _ (mem_univ t)]

end Differentiates
end LpnToLwe.Determinant
