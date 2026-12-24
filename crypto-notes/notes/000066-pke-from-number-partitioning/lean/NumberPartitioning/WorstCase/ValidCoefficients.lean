import NumberPartitioning.WorstCase.Basic
import NumberPartitioning.WorstCase.Scale

/-!
# Step 6: the coefficients are valid

A combined element is a signed sum of signed sums of entries of the list. So a relation among combined elements can be
written out as a relation among the entries that were drawn, and if no index was drawn twice, its coefficients are 0 and ±1.
-/

noncomputable section
namespace NumberPartitioning.WorstCase
open Finset Function

variable {α κ ι : Type} {q u K : ℕ}

/-- The coefficients of a signed sum of signed sums. -/
def substitute (σ : α → Coeff 1) (x : α → κ → Coeff 1) (p : α × κ) : Coeff 1 := .ofInt 1 ((σ p.1).val * (x p.1 p.2).val)

theorem val_substitute (σ : α → Coeff 1) (x : α → κ → Coeff 1) (p : α × κ) :
    (substitute σ x p).val = (σ p.1).val * (x p.1 p.2).val :=
  Coeff.val_ofInt (by rw [abs_mul]; exact mul_le_one₀ (σ p.1).abs_val_le (abs_nonneg _) (x p.1 p.2).abs_val_le)

/-- All the indices behind the combined elements, as one list. Sum `i` of element `o` has the indices `I o i`. -/
def drawn (I : α → κ → Fin u ⊕ Fin u → ι) (p : (α × κ) × (Fin u ⊕ Fin u)) : ι := I p.1.1 p.1.2 p.2

variable [Fintype α] [Fintype κ]

theorem isRelation_substitute {σ : α → Coeff 1} {x : α → κ → Coeff 1} {b : α → κ → ZMod q}
    (h : IsRelation (fun o => combination (x o) (b o)) σ) (nonzero : ∀ o, ∃ i, (x o i).val ≠ 0) :
    IsRelation (fun p : α × κ => b p.1 p.2) (substitute σ x) := by
  obtain ⟨⟨o, ho⟩, vanishes⟩ := h
  obtain ⟨i, hi⟩ := nonzero o
  refine ⟨⟨(o, i), by rw [val_substitute]; exact mul_ne_zero ho hi⟩, Eq.trans ?_ vanishes⟩
  simp only [combination, val_substitute, Fintype.sum_prod_type, Int.cast_mul, mul_sum, mul_assoc]

/-- A relation among some distinct entries of a list is a relation on the list. -/
theorem isRelation_extend [Fintype ι] {A : ι → ZMod q} {I : α → ι} {x : α → Coeff K} (distinct : Injective I)
    (h : IsRelation (fun p => A (I p)) x) : IsRelation A (extend I x fun _ => 0) := by
  obtain ⟨⟨p, hp⟩, vanishes⟩ := h
  refine ⟨⟨I p, by rwa [distinct.extend_apply]⟩, Eq.trans ?_ vanishes⟩
  exact (Fintype.sum_of_injective I distinct _ _ (fun t ht => by simp [extend_apply' _ _ _ ht]) fun p => by
    rw [distinct.extend_apply]).symm

variable [DecidableEq ι]

/-- Adds up the coefficients of each entry of the list. -/
def collect (I : α → ι) (x : α → Coeff 1) (t : ι) : Coeff 1 := .ofInt 1 (∑ p, if I p = t then (x p).val else 0)

theorem collect_eq_extend {I : α → ι} (distinct : Injective I) (x : α → Coeff 1) : collect I x = extend I x fun _ => 0 := by
  classical
  funext t
  by_cases hit : ∃ p, I p = t
  · obtain ⟨p, rfl⟩ := hit
    simp [collect, distinct.extend_apply, distinct.eq_iff]
  · rw [extend_apply' _ _ _ hit, collect, sum_eq_zero fun p _ => ite_eq_right fun h => hit ⟨p, h⟩]
    exact Coeff.ofInt_val 0

/-- Writes out the signed sum `σ` of combined elements, where the solver gave the signs `x o` for element `o`. -/
def writeOut (I : α → κ → Fin u ⊕ Fin u → ι) (x : α → κ → Coeff 1) (σ : α → Coeff 1) : ι → Coeff 1 :=
  collect (drawn I) (substitute (substitute σ x) fun _ p => sign p.isRight)

/-- **Step 6.** If the drawn indices are distinct, a relation among the combined elements gives a relation on the list. -/
theorem coefficients_are_valid [Fintype ι] {A : ι → ZMod q} {I : α → κ → Fin u ⊕ Fin u → ι} {x : α → κ → Coeff 1}
    {σ : α → Coeff 1} (hu : 0 < u) (distinct : Injective (drawn I)) (nonzero : ∀ o, ∃ i, (x o i).val ≠ 0)
    (h : IsRelation (fun o => combination (x o) fun i => signedSum A (I o i)) σ) : IsRelation A (writeOut I x σ) := by
  have signs (J : Fin u ⊕ Fin u → ι) : signedSum A J = combination (fun p => sign p.isRight) fun p => A (J p) := by
    simp [signedSum, combination, Fintype.sum_sum_type, sub_eq_add_neg]
  have sums := isRelation_substitute h nonzero
  simp only [signs] at sums
  rw [writeOut, collect_eq_extend distinct]
  exact isRelation_extend distinct (isRelation_substitute sums fun _ => ⟨.inl ⟨0, hu⟩, val_sign_ne_zero _⟩)

end NumberPartitioning.WorstCase
