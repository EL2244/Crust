import Shared.Complexity.Boolean.DecisionTree
import Shared.ProofSystems.CNF
/-!
# Functions that are determined by a few adaptive queries
-/
namespace CircuitBounds.Switching
open Complexity ProofSystems
variable {I Y Z : Type} {f : (I → Bool) → Y} {a b : ℕ}

theorem queries_rename {J : Type} (h : HasDecisionTree f a) (e : I → J) :
    HasDecisionTree (fun s : J → Bool => f fun i => s (e i)) a :=
  (h.comp (G := fun s i => s (e i)) fun i => .input (e i)).mono (by omega)

/-- Queries that find `p` also find anything that `p` determines. -/
theorem queries_of_factorsThrough {p : (I → Bool) → Z} (h : HasDecisionTree p a) (determines : f.FactorsThrough p) :
    HasDecisionTree f a :=
  (h.map (Function.extend p f fun _ => f default)).congr fun s => (determines.extend_apply _ s).symm

/-- Find each of a few functions in turn. This gives anything that they determine. -/
theorem queries_each {J : Type} {part : J → (I → Bool) → Z} (each : ∀ j, HasDecisionTree (part j) a) (S : Finset J)
    (determine : ∀ s s', (∀ j ∈ S, part j s = part j s') → f s = f s') : HasDecisionTree f (S.card * a) := by
  have all (l : List J) : HasDecisionTree (fun s => l.map (part · s)) (l.length * a) := by
    induction l with
    | nil => exact HasDecisionTree.const []
    | cons j l ih =>
      exact (ih.bind (g := fun rest s => part j s :: rest) fun rest => (each j).map (· :: rest)).mono (by simp [Nat.succ_mul])
  exact queries_of_factorsThrough (S.length_toList ▸ all S.toList) fun s s' e => determine s s' (by simpa using e)

/-- Query the bits in `S`, which determine `p`, and then the bits in `S' p`. -/
theorem queries_two_stages (p : (I → Bool) → Z) (S : Finset I) (S' : Z → Finset I) (few : ∀ z, (S' z).card ≤ b)
    (first : DependsOn p S) (second : ∀ s s', p s = p s' → (∀ i ∈ S' (p s), s i = s' i) → f s = f s') :
    HasDecisionTree f (S.card + b) := by
  have both := (HasDecisionTree.of_dependsOn S first).bind (g := fun z s => (z, (S' z).toList.map s)) fun z =>
    (HasDecisionTree.of_dependsOn (S' z) (by simp)).mono (few z)
  refine queries_of_factorsThrough both fun s s' e => ?_
  obtain ⟨same, bits⟩ := Prod.mk.inj e
  exact second s s' same (by simpa [same] using bits)

/-- A condition that `a` queries decide is a CNF, with a clause for each rejecting branch. -/
theorem cnf_of_queries {P : (I → Bool) → Prop} (h : HasDecisionTree P a) :
    ∃ Φ : CNF I, Φ.length ≤ 2 ^ a ∧ ∀ s, Φ.Holds s ↔ P s := by
  classical
  obtain ⟨F, -, short, rejects⟩ := (h.map fun accepts => decide ¬accepts).exists_dnf
  refine ⟨F.map (List.map fun l => (l.1, !l.2)), by rwa [List.length_map], fun s => ?_⟩
  calc _ ↔ F.eval s = false := by simp [CNF.Holds, Clause.Holds, DNF.eval, Bool.eq_not, -Prod.exists, -Prod.forall]
    _ ↔ P s := by simp [rejects]

end CircuitBounds.Switching
