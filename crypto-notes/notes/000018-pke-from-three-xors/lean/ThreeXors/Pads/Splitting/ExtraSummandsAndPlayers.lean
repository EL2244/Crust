import Mathlib
import ThreeXors.Pads.Splitting.ProductsOfComputedFactors
import Foundations.Circuit.Boolean

/-! # Extra summands and factors

A sum of products of blind tables (`HasForm`) can be filled up with summands that are 0 (`HasForm.pad`) and with factors
that are 1 (`HasForm.extend`). So Theorem 18.17 also covers fewer products and fewer windows. -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Forehead

variable {X Y P P' I I' : Type} [Fintype X] [Bits Y] [Fintype P] [Fintype P'] [Fintype I] [Fintype I']
  {f : Y → Table X} {B : P → Finset X} {S S' : ℕ}

theorem HasForm.mono (h : HasForm f B I S) (hS : S ≤ S') : HasForm f B I S' :=
  let ⟨g, mem, circ, eq⟩ := h
  ⟨g, mem, fun ι v => (circ ι v).mono hS, eq⟩

theorem HasForm.congr {f' : Y → Table X} (h : HasForm f B I S) (e : f' = f) : HasForm f' B I S := e ▸ h

/-- The index set can be enlarged by taking the additional summands to be zero. -/
theorem HasForm.pad [Nonempty P] (h : HasForm f B I S) (hI : Fintype.card I ≤ Fintype.card I') : HasForm f B I' S := by
  obtain ⟨g, mem, circ, eq⟩ := h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hI
  refine ⟨Function.extend e g 0, fun ι => ?_, fun ι => ?_, fun y => (eq y).trans ?_⟩
  · by_cases hι : ∃ i, e i = ι
    · obtain ⟨i, rfl⟩ := hι
      simpa only [e.injective.extend_apply] using mem i
    · simp [Function.extend_apply' _ _ _ hι]
  · by_cases hι : ∃ i, e i = ι
    · obtain ⟨i, rfl⟩ := hι
      simpa only [e.injective.extend_apply] using circ i
    · rw [Function.extend_apply' _ _ _ hι]
      exact fun v => (IsProj.const 0).hasCirc
  · refine Finset.sum_of_injOn e e.injective.injOn (by simp) (fun ι _ hι => ?_) fun i _ => ?_
    · rw [Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hι ⟨i, by simp, hi⟩]
      simp
    · rw [e.injective.extend_apply]

/-- More windows can be added, each with the factor 1. -/
theorem HasForm.extend (e : P' ↪ P) (h : HasForm f (fun v => B (e v)) I S) : HasForm f B I S := by
  obtain ⟨g, mem, circ, eq⟩ := h
  refine ⟨fun ι => Function.extend e (g ι) 1, fun ι v => ?_, fun ι v => ?_, fun y => (eq y).trans ?_⟩ <;> beta_reduce
  · by_cases hv : ∃ i, e i = v
    · obtain ⟨i, rfl⟩ := hv
      simpa only [e.injective.extend_apply] using mem ι i
    · rw [Function.extend_apply' _ _ _ hv]
      exact fun _ => one_mem_Bl
  · by_cases hv : ∃ i, e i = v
    · obtain ⟨i, rfl⟩ := hv
      simpa only [e.injective.extend_apply] using circ ι i
    · rw [Function.extend_apply' _ _ _ hv]
      exact (IsProj.const 1).hasCirc
  · refine Finset.sum_congr rfl fun ι _ => ?_
    refine Finset.prod_of_injOn e e.injective.injOn (by simp) (fun v _ hv => ?_) fun i _ => ?_ <;> beta_reduce
    · rw [Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hv ⟨i, by simp, hi⟩]
      rfl
    · rw [e.injective.extend_apply]

end Pke.Keys.Forehead
