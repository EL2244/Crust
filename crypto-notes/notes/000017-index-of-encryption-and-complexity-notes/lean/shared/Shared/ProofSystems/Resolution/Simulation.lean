import Shared.ProofSystems.Resolution.Basic
import Shared.ProofSystems.Derivation.Cost
/-!
# Simulating resolution

A system simulates resolution if it can add one literal to a clause, and can infer `C` from `C ∨ v` and `C ∨ ¬v`.
-/
namespace ProofSystems.Resolution
variable {V Line : Type}

/-- The system `R` imitates the elementary steps of resolution on `Φ`, with the clause `C` written as the line `f C`. Adding
a literal costs `a`, and the other steps cost `b`. -/
structure Imitation (Φ : CNF V) (R : List Line → Line → Prop) (weight : Line → Nat) (f : Clause V → Line) (a b : Nat) :
    Prop where
  congr : ∀ A C : Clause V, (∀ l, l ∈ A ↔ l ∈ C) → f A = f C
  clause : ∀ C ∈ Φ, DerivableAtCost R weight [] (f C) b
  add_literal : ∀ (C : Clause V) l, l ∉ C → DerivableAtCost R weight [f C] (f (l :: C)) a
  cut : ∀ (C : Clause V) v, (v, true) ∉ C → (v, false) ∉ C →
    DerivableAtCost R weight [f ((v, true) :: C), f ((v, false) :: C)] (f C) b

namespace Imitation
variable {Φ lines : CNF V} {R : List Line → Line → Prop} {weight : Line → Nat} {f : Clause V → Line} {a b : Nat}
  {literals : List (Literal V)}

theorem append (I : Imitation Φ R weight f a b) (B A : Clause V) :
    DerivableAtCost R weight [f A] (f (B ++ A)) (a * B.length) := by
  induction B with
  | nil => exact .of_mem (.head _)
  | cons l B ih =>
    rw [List.length_cons, Nat.mul_succ, List.cons_append]
    by_cases h : l ∈ B ++ A
    · rw [I.congr (l :: (B ++ A)) (B ++ A) fun _ => by grind]
      exact ih.mono (Nat.le_add_right ..)
    · exact ih.cut ((I.add_literal _ l h).weaken (by simp))

theorem weaken (I : Imitation Φ R weight f a b) (all : ∀ l, l ∈ literals) {A C : Clause V} (h : A ⊆ C) :
    DerivableAtCost R weight [f A] (f C) (a * literals.length) := by
  classical
  rw [I.congr C (literals.filter (· ∈ C) ++ A) fun l => by have := @h l; simp [all]; grind]
  exact (I.append _ A).mono (Nat.mul_le_mul_left _ (List.length_filter_le ..))

/-- Each line of a resolution refutation costs a multiple of the number of literals. -/
theorem refutation (I : Imitation Φ R weight f a b) (all : ∀ l, l ∈ literals) (h : Refutation Φ lines) :
    ∃ new, Derivation R new ∧ f [] ∈ new ∧ (new.map weight).sum ≤ (2 * (a * literals.length) + b) * lines.length := by
  suffices step : ∀ ps C, Infers Φ ps C → DerivableAtCost R weight (ps.map f) (f C) (2 * (a * literals.length) + b) from
    (h.1.simulate_cost f step).imp fun _ ⟨hd, hs, hw⟩ => ⟨hd, hs (List.mem_map_of_mem h.2), hw⟩
  intro ps C hr
  cases hr with
  | clause h hs => exact ((I.clause _ h).cut (I.weaken all hs)).mono (by omega)
  | weaken h => exact (I.weaken all h).mono (by omega)
  | resolve v hA hB =>
    by_cases ht : (v, true) ∈ C
    · exact ((I.weaken all (hA.trans (by simp [ht]))).weaken (by simp)).mono (by omega)
    by_cases hf : (v, false) ∈ C
    · exact ((I.weaken all (hB.trans (by simp [hf]))).weaken (by simp)).mono (by omega)
    exact (((I.weaken all hA).weaken (by simp)).cut
      (((I.weaken all hB).weaken (by simp)).cut ((I.cut C v ht hf).weaken (by simp)))).mono (by omega)

end Imitation
end ProofSystems.Resolution
