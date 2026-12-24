import MALowerBound.Family
import MALowerBound.Background.CircuitCodes

/-!
# Descriptions of functions on a field (Definition 6.1)

Every string describes a function `(𝔽 κ) ^ M → 𝔽 κ`, namely the one that the circuit it encodes computes on the bits
of a point. The proof uses two facts about descriptions: they are easy to evaluate, and a function with a small circuit
has a short one.
-/

noncomputable section

namespace MALowerBound

open Complexity

variable {A O : Lang} {𝔽 : BinaryFields} {M κ s t : ℕ} {f : (Fin M → 𝔽 κ) → 𝔽 κ}

/-- The function `C_τ` that the string `τ` describes. -/
def described (A : Lang) (τ : List Bool) (p : Fin M → 𝔽 κ) : 𝔽 κ :=
  𝔽.bits.symm fun b =>
    (evalDescription A τ ((allOf (Fin M × Fin (κ + 1))).map fun i => 𝔽.bits (p i.1) i.2)).getD b false

/-- `f` has a description of length `S`. -/
def HasDescription (A : Lang) (S : ℕ) (f : (Fin M → 𝔽 κ) → 𝔽 κ) : Prop :=
  ∃ τ : List Bool, τ.length = S ∧ described A τ = f

theorem HasCircuit.mono (h : HasCircuit A f s) (le : s ≤ t) : HasCircuit A f t := mapInSizeWith_mono h le

/-- A function with a small circuit has a short description. -/
theorem HasCircuit.hasDescription (h : HasCircuit A f s) (inputs : M * (κ + 1) ≤ s) (outputs : κ + 1 ≤ s) :
    HasDescription A (descriptionLength s) f := by
  obtain ⟨τ, length, eval⟩ := exists_description h (allOf (Fin M × Fin (κ + 1))) mem_allOf
    (by simpa using inputs) outputs
  refine ⟨τ, length, funext fun p => 𝔽.bits.symm_apply_eq.2 (funext fun b => ?_)⟩
  rw [eval, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [onBits, b.is_le]

/-- Descriptions are evaluated in polynomial time, with any oracle from which `A` can be computed. -/
theorem ptimeWith_described {α : Type} {e : α → Tree} {M κ : α → ℕ} {τ : α → List Bool}
    {p : ∀ a, Fin (M a) → 𝔽 (κ a)} (hA : A ∈ PWith {O}) (hM : PTime e M) (hκ : PTime e κ) (hτ : PTime e τ)
    (hp : PTime e p) : PTimeWith O e fun a => described A (τ a) (p a) :=
  OTime.apply (ptimeWith_evalDescription hA hτ
    (x := fun a => (allOf (Fin (M a) × Fin (κ a + 1))).map fun i => 𝔽.bits (p a i.1) i.2) (by polytime))
    (fun a y => 𝔽.bits.symm fun b : Fin (κ a + 1) => y.getD b false) (by polytime)

end MALowerBound
