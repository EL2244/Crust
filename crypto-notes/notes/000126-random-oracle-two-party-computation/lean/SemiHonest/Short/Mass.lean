import SemiHonest.Short.Weights

/-! # Elementary rules for weights -/

noncomputable section
namespace SemiHonest.Short.Side
open Classical Finset

variable {Z I S : Type} [Fintype Z] (A : Side Z I S) (σ : Table Z Bool)

theorem weight_nonneg (u : View Z I S) : 0 ≤ A.weight σ u := mul_nonneg (A.prior_nonneg u) (Law.pr_nonneg _ _)

positivity_lemma weight_nonneg

variable [Fintype I] [Fintype S]

theorem mass_nonneg (E : View Z I S → Prop) : 0 ≤ A.mass σ E := by unfold mass; positivity

theorem total_nonneg : 0 ≤ A.total σ := by unfold total; positivity

positivity_lemma mass_nonneg total_nonneg

theorem mass_true : (A.mass σ fun _ => True) = A.total σ := by simp [mass, total]

@[gcongr] theorem mass_mono {E F : View Z I S → Prop} (h : ∀ u, E u → F u) : A.mass σ E ≤ A.mass σ F :=
  sum_le_sum fun u _ => by have := A.weight_nonneg σ u; have := h u; grind

theorem mass_le_total (E : View Z I S → Prop) : A.mass σ E ≤ A.total σ :=
  (A.mass_mono σ fun _ _ => trivial).trans_eq (A.mass_true σ)

theorem mass_or_le (E F : View Z I S → Prop) : (A.mass σ fun u => E u ∨ F u) ≤ A.mass σ E + A.mass σ F := by
  simp only [mass, ← sum_add_distrib]
  exact sum_le_sum fun u _ => by by_cases E u <;> by_cases F u <;> simp [*, A.weight_nonneg σ u]

theorem mass_exists_le {ι : Type} (s : Finset ι) (E : ι → View Z I S → Prop) :
    (A.mass σ fun u => ∃ j ∈ s, E j u) ≤ ∑ j ∈ s, A.mass σ (E j) := by
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | insert j s new ih =>
    simp only [exists_mem_insert, sum_insert new]
    grw [mass_or_le, ih]

theorem sum_mass_input : ∑ y, A.mass σ (·.1.1 = y) = A.total σ := by
  simp only [mass, total]
  rw [sum_comm]
  simp

end SemiHonest.Short.Side
