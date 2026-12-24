import Majority.Definitions.Formulas
import Shared.Algebra.MvPolynomial.Basic

/-!
# The weight of a polynomial

The weight is subadditive and submultiplicative. `HasPolynomial d w f` keeps track of the degree and the weight while a
function on the cube is built from sums and products.
-/

namespace Majority.Approximation
open Finset MvPolynomial

variable {ι κ : Type}

theorem weight_nonneg (a : MvPolynomial ι ℝ) : 0 ≤ weight a := sum_nonneg fun _ _ => abs_nonneg _

theorem weight_eq_sum {a : MvPolynomial ι ℝ} {S : Finset (ι →₀ ℕ)} (h : support a ⊆ S) : weight a = ∑ s ∈ S, |a.coeff s| :=
  sum_subset h fun s _ hs => by rw [notMem_support_iff.1 hs, abs_zero]

theorem weight_monomial (s : ι →₀ ℕ) (c : ℝ) : weight (monomial s c) = |c| := by
  classical
  rw [weight_eq_sum support_monomial_subset, sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem weight_add_le (a b : MvPolynomial ι ℝ) : weight (a + b) ≤ weight a + weight b := by
  classical
  rw [weight_eq_sum support_add, weight_eq_sum (a := a) (subset_union_left (s₂ := support b)),
    weight_eq_sum (a := b) (subset_union_right (s₁ := support a)), ← sum_add_distrib]
  exact sum_le_sum fun s _ => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact abs_add_le _ _

theorem weight_sum_le (S : Finset κ) (a : κ → MvPolynomial ι ℝ) : weight (∑ k ∈ S, a k) ≤ ∑ k ∈ S, weight (a k) :=
  le_sum_of_subadditive weight (by simp [weight]) weight_add_le S a

theorem weight_mul_le (a b : MvPolynomial ι ℝ) : weight (a * b) ≤ weight a * weight b := by
  conv_lhs => rw [as_sum a, as_sum b, sum_mul_sum]
  conv_rhs => rw [weight, weight, sum_mul_sum]
  refine (weight_sum_le _ _).trans (sum_le_sum fun s _ => (weight_sum_le _ _).trans (sum_le_sum fun t _ => ?_))
  rw [monomial_mul_monomial, weight_monomial, abs_mul]

/-- On the cube, `f` is a polynomial of degree at most `d` and weight at most `w`. -/
def HasPolynomial (d : ℕ) (w : ℝ) (f : (ι → Bool) → ℝ) : Prop :=
  ∃ a : MvPolynomial ι ℝ, totalDegree a ≤ d ∧ weight a ≤ w ∧ ∀ z, eval (cubePoint z) a = f z

namespace HasPolynomial
variable {d d' : ℕ} {w w' : ℝ} {f g : (ι → Bool) → ℝ}

theorem nonneg (h : HasPolynomial d w f) : 0 ≤ w := h.elim fun a ha => (weight_nonneg a).trans ha.2.1

theorem mono (h : HasPolynomial d w f) (hd : d ≤ d') (hw : w ≤ w') : HasPolynomial d' w' f :=
  h.imp fun _ ha => ⟨ha.1.trans hd, ha.2.1.trans hw, ha.2.2⟩

theorem const (c : ℝ) : HasPolynomial d |c| fun _ : ι → Bool => c :=
  ⟨C c, (totalDegree_C c).trans_le d.zero_le, by rw [C_apply, weight_monomial], fun _ => eval_C c⟩

theorem const_of_nonneg {c : ℝ} (hc : 0 ≤ c) : HasPolynomial d c fun _ : ι → Bool => c :=
  (const c).mono le_rfl (abs_of_nonneg hc).le

theorem bit (i : ι) : HasPolynomial 1 1 fun z => if z i then 1 else 0 :=
  ⟨X i, totalDegree_X_le i, by rw [X, weight_monomial, abs_one], fun _ => eval_X i⟩

theorem add (hf : HasPolynomial d w f) (hg : HasPolynomial d w' g) : HasPolynomial d (w + w') fun z => f z + g z := by
  obtain ⟨a, da, wa, ha⟩ := hf
  obtain ⟨b, db, wb, hb⟩ := hg
  exact ⟨a + b, (totalDegree_add a b).trans (max_le da db), (weight_add_le a b).trans (add_le_add wa wb),
    fun z => by rw [map_add, ha, hb]⟩

theorem mul (hf : HasPolynomial d w f) (hg : HasPolynomial d' w' g) : HasPolynomial (d + d') (w * w') fun z => f z * g z := by
  have hw := hf.nonneg
  obtain ⟨a, da, wa, ha⟩ := hf
  obtain ⟨b, db, wb, hb⟩ := hg
  exact ⟨a * b, totalDegree_mul_le da db, (weight_mul_le a b).trans (mul_le_mul wa wb (weight_nonneg b) hw),
    fun z => by rw [map_mul, ha, hb]⟩

theorem const_mul (hf : HasPolynomial d w f) (c : ℝ) : HasPolynomial d (|c| * w) fun z => c * f z :=
  ((const (d := 0) c).mul hf).mono (zero_add d).le le_rfl

theorem sum {S : Finset κ} {w : κ → ℝ} {f : κ → (ι → Bool) → ℝ} (h : ∀ k ∈ S, HasPolynomial d (w k) (f k)) :
    HasPolynomial d (∑ k ∈ S, w k) fun z => ∑ k ∈ S, f k z := by
  classical
  induction S using Finset.induction_on with
  | empty => exact const_of_nonneg le_rfl
  | insert k S hk ih =>
    simp only [sum_insert hk]
    exact (h k (mem_insert_self k S)).add (ih fun j hj => h j (mem_insert_of_mem hj))

end HasPolynomial
end Majority.Approximation
