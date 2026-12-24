import Mathlib
import Shared.ProofSystems.Derivation.Cost
/-!
# Two facts about derivations in any proof system
-/
namespace DepthHierarchy.Upper
open ProofSystems
variable {L : Type} {R : List L → L → Prop} {weight : L → ℕ} {given ps lines : List L} {l : L} {a b : ℕ}

/-- Derive all the lines `ps`, and then use them. -/
theorem derive_all (each : ∀ p ∈ ps, DerivableAtCost R weight given p a) (rest : DerivableAtCost R weight (ps ++ given) l b) :
    DerivableAtCost R weight given l (ps.length * a + b) := by
  induction ps generalizing b with
  | nil => simpa using rest
  | cons p ps ih =>
    rw [List.forall_mem_cons] at each
    exact (ih each.2 ((each.1.weaken (by simp)).cut rest)).mono (by rw [List.length_cons, Nat.succ_mul]; omega)

/-- A derivation uses only the inferences among its own lines. -/
theorem derivation_within (h : Derivation R lines) {all : List L} (sub : lines ⊆ all) :
    Derivation (fun ps l => R ps l ∧ l ∈ all ∧ ps ⊆ all) lines := by
  induction h with
  | nil => exact .nil
  | cons _ rule earlier ih =>
    rw [List.cons_subset] at sub
    exact (ih sub.2).cons ⟨rule, sub.1, List.Subset.trans earlier sub.2⟩ earlier

end DepthHierarchy.Upper
