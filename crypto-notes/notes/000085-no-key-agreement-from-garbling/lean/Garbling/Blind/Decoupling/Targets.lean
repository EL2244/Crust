import Garbling.Blind.Decoupling.Sparse

/-!
# Weighted families of light sets

The paper proves two inequalities, (8) and (9), one for each potential. Both potentials add up the same function `ψ`
over a family of sets of queries, so we prove one inequality for any such family.
-/

noncomputable section
namespace Garbling.Blind.Crowd
open Classical

/-- Finitely many sets of queries with weights, such that the sets that contain any one query weigh at most `ε`. For `Φ`
they are the sets that the views hold, and for `Ψ` they are single heavy queries. -/
structure Targets (ε : ℝ) where
  ι : Type
  index : Finset ι
  weight : ι → ℝ
  set : ι → Query → Prop
  nonneg : ∀ j, 0 ≤ weight j
  light : ∀ q, ∑ j ∈ index, weight j * indicator (set j q) ≤ ε

namespace Targets
variable {ε : ℝ} (L : Targets ε) {α : Type} {n : ℕ}

/-- The weighted sum of `f` over the targets. -/
def total (f : (Query → Prop) → ℝ) : ℝ := ∑ j ∈ L.index, L.weight j * f (L.set j)

/-- The targets can be placed inside the random set `X a`, in the sense that every increasing function has a smaller
total on them than its mean on that set. -/
def Dominated (μ : Law α) (X : α → Query → Prop) : Prop :=
  ∀ f : (Query → Prop) → ℝ, (∀ X, 0 ≤ f X) → Monotone f → L.total f ≤ μ.ex fun a => f (X a)

theorem total_mono {f g : (Query → Prop) → ℝ} (h : ∀ X, f X ≤ g X) : L.total f ≤ L.total g :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h _) (L.nonneg j)

theorem total_nonneg {f : (Query → Prop) → ℝ} (h : ∀ X, 0 ≤ f X) : 0 ≤ L.total f :=
  Finset.sum_nonneg fun j _ => mul_nonneg (L.nonneg j) (h _)

theorem total_add (f g : (Query → Prop) → ℝ) : (L.total fun X => f X + g X) = L.total f + L.total g := by
  simp only [total, mul_add, Finset.sum_add_distrib]

theorem total_sum (s : Finset α) (f : α → (Query → Prop) → ℝ) :
    (L.total fun X => ∑ a ∈ s, f a X) = ∑ a ∈ s, L.total (f a) := by
  simp only [total, Finset.mul_sum]
  exact Finset.sum_comm

theorem total_ex (μ : Law α) (f : α → (Query → Prop) → ℝ) :
    (L.total fun X => μ.ex (f · X)) = μ.ex fun a => L.total (f a) := by
  simp only [total, Law.ex_sum, Law.ex_const_mul]

include L in
theorem bound_nonneg : 0 ≤ ε := (L.total_nonneg fun X => indicator_nonneg (X (.hash []))).trans (L.light _)

/-- A set of `n` queries meets targets of weight at most `n ε`, and this remains so within any event `E`. -/
theorem total_meets_le (μ : Law α) (E : α → Prop) {A : α → Finset Query} (small : ∀ a, (A a).card ≤ n) :
    (L.total fun X => μ.pr fun a => E a ∧ Meets (A a) X) ≤ μ.pr E * (n * ε) := by
  simp only [← ex_indicator]
  rw [L.total_ex, ← Law.ex_mul_const]
  refine μ.ex_mono fun a => ?_
  by_cases e : E a
  · refine (L.total_mono fun X => (indicator_mono And.right).trans (indicator_exists_le (A a) X)).trans ?_
    rw [L.total_sum, indicator_pos e, one_mul]
    exact sum_few_le (small a) L.bound_nonneg fun q _ => L.light q
  · simp [total, indicator, e]

end Targets

end Garbling.Blind.Crowd
