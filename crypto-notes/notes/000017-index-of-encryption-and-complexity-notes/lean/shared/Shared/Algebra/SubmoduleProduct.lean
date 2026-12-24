import Mathlib

/-! Finite sums and products in the semiring of submodules of a commutative algebra. -/

namespace Submodule

variable {R A ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] {M N P Q : Submodule R A} {m n : A}

theorem one_mem_one : (1 : A) ∈ (1 : Submodule R A) := one_le.1 le_rfl

/-- To multiply a span by an element, it is enough to multiply the generators. -/
theorem mul_mem_of_mem_span {S : Set A} (hn : n ∈ span R S) (h : ∀ s ∈ S, m * s ∈ P) : m * n ∈ P :=
  (span_le (p := P.comap (LinearMap.mulLeft R m))).2 h hn

theorem span_mul_span_le {S T : Set A} : span R S * span R T ≤ P ↔ ∀ s ∈ S, ∀ t ∈ T, s * t ∈ P := by
  rw [span_mul_span, span_le, Set.mul_subset_iff]; rfl

theorem sum_le_iff {s : Finset ι} {M : ι → Submodule R A} : ∑ i ∈ s, M i ≤ P ↔ ∀ i ∈ s, M i ≤ P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_eq_bot]
  | insert i s hi ih => simp [Finset.sum_insert hi, add_eq_sup, ih]

theorem sum_eq_iSup [Fintype ι] (M : ι → Submodule R A) : ∑ i, M i = ⨆ i, M i :=
  eq_of_forall_ge_iff fun P => by simp [sum_le_iff]

theorem prod_mem_prod {s : Finset ι} {M : ι → Submodule R A} {x : ι → A} (h : ∀ i ∈ s, x i ∈ M i) :
    ∏ i ∈ s, x i ∈ ∏ i ∈ s, M i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using one_mem_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_mem_mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

/-- Multiplying out a product of sums. -/
theorem prod_iSup {κ : Type*} [Fintype ι] [Finite κ] (M : ι → κ → Submodule R A) :
    ∏ i, ⨆ k, M i k = ⨆ k : ι → κ, ∏ i, M i (k i) := by
  classical
  have := Fintype.ofFinite κ
  simp only [← sum_eq_iSup, Finset.prod_univ_sum, Fintype.piFinset_univ]

end Submodule
