import Mathlib

/-!
# Promises and matrices in Mathlib's theory of computability

Mathlib's `Computable` and `ComputablePred` ask for an algorithm that halts on every element of a numbered (`Primcodable`)
type. Here are the variants in which it has to work only on some inputs, and the numberings of matrices.
-/

noncomputable section

namespace Complexity

variable {ι α β : Type*} [Primcodable α] [Primcodable β]

/-- One algorithm turns `x i` into `y i`, for every `i`. On other inputs it may do anything, or run for ever. This
fails trivially if `x i` does not determine `y i`. -/
def ComputableFrom (x : ι → α) (y : ι → β) : Prop := ∃ F : α →. β, Partrec F ∧ ∀ i, y i ∈ F (x i)

open Classical in
/-- An algorithm decides `p` under the promise that its input lies in `S`. -/
def ComputablePredOn (S : Set α) (p : α → Prop) : Prop := ComputableFrom (fun a : S => a.val) fun a => decide (p a)

open Classical in
/-- Giving `i` the number of `φ i`. -/
@[reducible] def _root_.Primcodable.comap (φ : ι → α) (inj : φ.Injective) (range : PrimrecPred (· ∈ Set.range φ)) :
    Primcodable ι := @Primcodable.ofEquiv {a // a ∈ Set.range φ} ι (.subtype range) (Equiv.ofInjective φ inj)

/-- A matrix of a fixed size has the number of the table of its entries. -/
instance {m n : ℕ} : Primcodable (Matrix (Fin m) (Fin n) α) := .ofEquiv _ Matrix.of.symm

/-- A square matrix of any size has the number of the list of its rows. -/
instance : Primcodable (Σ n, Matrix (Fin n) (Fin n) α) := by
  refine .comap (fun A => List.ofFn fun i => List.ofFn fun j => A.2 i j) ?_ ?_
  · rintro ⟨m, A⟩ ⟨n, B⟩ h
    obtain rfl : m = n := by simpa using congrArg List.length h
    exact congrArg _ (Matrix.ext (by simpa [funext_iff] using h))
  · have square : PrimrecPred fun l : List (List α) => ∀ r ∈ l, r.length = l.length :=
      (PrimrecRel.forall_mem_list (Primrec.eq.comp₂ (Primrec.list_length.comp₂ .left) .right)).comp .id .list_length
    refine square.of_eq fun l => ⟨fun h => ?_, by rintro ⟨A, rfl⟩; simp⟩
    have row (i : ℕ) (hi : i < l.length) : l[i].length = l.length := h _ (l.getElem_mem hi)
    exact ⟨⟨l.length, .of fun i j => l[i.val][j.val]'(by simp [row])⟩,
      List.ext_getElem (by simp) fun i _ _ => List.ext_getElem (by simp [row]) (by simp)⟩

end Complexity
