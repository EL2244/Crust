import UnconditionalEncryption.Definitions
import Shared.Complexity.Circuit.Gates

/-!
# A circuit reads every input that matters

An input that can change an output is read by a gate, or is that output. So the number of such inputs bounds the number of gates
from below.
-/

namespace UnconditionalEncryption
open Complexity Function

/-- Two values agree in every bit, except possibly bit number `i`. -/
def AgreeExcept {X : Type} [Bits X] (i : Idx X) (x x' : X) : Prop := ∀ i' ≠ i, bit i' x = bit i' x'

namespace AgreeExcept
variable {X Y : Type} [Bits X] [Bits Y]

theorem single (b b' : F2) : AgreeExcept (X := F2) () b b' := fun _ ne => absurd rfl ne

theorem left {i : Idx X} {x x' : X} (h : AgreeExcept i x x') (y : Y) : AgreeExcept (X := X × Y) (Sum.inl i) (x, y) (x', y)
  | Sum.inl i', ne => h i' fun same => ne (congrArg Sum.inl same)
  | Sum.inr _, _ => rfl

theorem right {i : Idx Y} {y y' : Y} (h : AgreeExcept i y y') (x : X) : AgreeExcept (X := X × Y) (Sum.inr i) (x, y) (x, y')
  | Sum.inl _, _ => rfl
  | Sum.inr i', ne => h i' fun same => ne (congrArg Sum.inr same)

theorem update {J : Type} [Finite J] [DecidableEq J] {X : J → Type} [∀ j, Bits (X j)] (f : ∀ j, X j) (j : J) {i : Idx (X j)}
    {x : X j} (h : AgreeExcept i (f j) x) : AgreeExcept (X := ∀ j, X j) (Sigma.mk j i) f (Function.update f j x) := by
  rintro ⟨j', i'⟩ ne
  change bit i' (f j') = bit i' (Function.update f j x j')
  by_cases here : j' = j
  · subst here
    rw [update_self]
    exact h i' fun same => ne (congrArg (Sigma.mk j') same)
  · rw [update_of_ne here]

end AgreeExcept

/-- If each of the inputs `Q` can change one of the outputs `O`, then there are at least `(|Q| - |O|) / 2` gates. -/
theorem card_le_of_sensitive {ι κ Q O : Type} [Fintype Q] [Fintype O] (E : Netlist ι κ) {input : Q → ι}
    (distinct : Injective input) (output : O → κ)
    (matters : ∀ q, ∃ x x' o, (∀ i ≠ input q, x i = x' i) ∧ E.run x (output o) ≠ E.run x' (output o)) :
    Fintype.card Q ≤ 2 * gates E + Fintype.card O := by
  obtain ⟨s, C⟩ := E
  let wire : Fin s ⊕ Fin s ⊕ O → ι ⊕ F2 ⊕ Fin s := Sum.elim C.left (Sum.elim C.right fun o => C.out (output o))
  have used (q : Q) : ∃ w, wire w = .inl (input q) := by
    obtain ⟨x, x', o, agree, differ⟩ := matters q
    by_contra unused
    have same (w) (rest : F2 ⊕ Fin s → F2) : (wire w).elim x rest = (wire w).elim x' rest := by
      cases here : wire w with
      | inl i => exact agree i fun eq => unused ⟨w, eq ▸ here⟩
      | inr _ => rfl
    have values : C.value x' = C.value x := C.value_unique x' fun g =>
      (C.value_eq x g).trans (congrArg₂ (C.op g) (same (.inl g) _) (same (.inr (.inl g)) _))
    exact differ ((same (.inr (.inr o)) _).trans (by rw [← values]; rfl))
  choose use spec using used
  calc Fintype.card Q ≤ Fintype.card (Fin s ⊕ Fin s ⊕ O) :=
        Fintype.card_le_of_injective use fun q q' eq => distinct (Sum.inl_injective (by rw [← spec, eq, spec]))
    _ = 2 * s + Fintype.card O := by simp only [Fintype.card_sum, Fintype.card_fin]; omega

end UnconditionalEncryption
