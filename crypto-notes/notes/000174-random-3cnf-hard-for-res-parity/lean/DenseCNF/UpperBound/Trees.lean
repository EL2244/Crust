import DenseCNF.Definitions
import Shared.ProofSystems.Resolution.Basic
/-!
# Tree-like refutations as decision trees

Read from its root, a tree-like refutation asks for one variable after another until the answers falsify a clause.
-/
namespace DenseCNF
open ProofSystems Finset Function
variable {V : Type} {Φ : CNF V} {S S' : Set (Literal V)} {s s' : ℕ}

theorem TreeLike.derivation {lines : List (Clause V)} (h : TreeLike Φ lines) :
    Derivation (Resolution.Infers Φ) lines := by
  induction h with
  | leaf step => exact .cons .nil step (by simp)
  | node step _ _ left right => exact (left.append right).cons step (by simp)

namespace Easy

/-- Once the literals of `S` are known to be false, a tree with `s` nodes finds a false clause. Read from its leaves, it
derives any clause that has these literals. -/
def Refutes (Φ : CNF V) (S : Set (Literal V)) (s : ℕ) : Prop :=
  ∀ C : Clause V, (∀ l ∈ S, l ∈ C) → ∃ lines, TreeLike Φ (C :: lines) ∧ lines.length < s

theorem Refutes.mono (h : Refutes Φ S s) (more : S ⊆ S') (le : s ≤ s') : Refutes Φ S' s' := fun C hC =>
  (h C fun l hl => hC l (more hl)).imp fun _ h => ⟨h.1, h.2.trans_le le⟩

theorem Refutes.refutation (h : Refutes Φ ∅ s) : HasTreeLikeRefutation Φ s :=
  have ⟨_, tree, size⟩ := h [] (by simp)
  ⟨_, ⟨tree.derivation, .head _⟩, tree, Nat.cast_le.2 size⟩

/-- The tree stops at a clause that is known to be false. -/
theorem Refutes.leaf {A : Clause V} (hA : A ∈ Φ) (known : ∀ l ∈ A, l ∈ S) : Refutes Φ S 1 := fun _ hC =>
  ⟨[], .leaf (.clause hA fun l hl => hC l (known l hl)), one_pos⟩

/-- Asking for a variable is resolving on it. -/
theorem Refutes.ask (v : V) (b : Bool) (h : Refutes Φ (insert (v, b) S) s) (h' : Refutes Φ (insert (v, !b) S) s') :
    Refutes Φ S (s + s' + 1) := by
  intro C hC
  obtain ⟨_, tree, size⟩ := h ((v, b) :: C) (by grind)
  obtain ⟨_, tree', size'⟩ := h' ((v, !b) :: C) (by grind)
  have step : Resolution.Infers Φ [(v, true) :: C, (v, false) :: C] C := .resolve v (.refl _) (.refl _)
  cases b
  exacts [⟨_, .node step tree' tree, by grind⟩, ⟨_, .node step tree tree', by grind⟩]

/-- The literals on the variables of `T` that are false at `x`. -/
def falseOn (T : Finset V) (x : V → Bool) : Set (Literal V) := {l | l.1 ∈ T ∧ x l.1 ≠ l.2}

/-- The tree may begin by asking for all the variables of `T`. -/
theorem Refutes.ask_all (T : Finset V) (h : ∀ x, Refutes Φ (falseOn T x) s) : Refutes Φ ∅ (2 ^ #T * (s + 1)) := by
  classical
  induction T using Finset.induction_on generalizing s with
  | empty => exact (h default).mono (by simp [falseOn]) (by simp)
  | insert v T new ih =>
    have answered (x b) : Refutes Φ (insert (v, b) (falseOn T x)) s :=
      (h (update x v !b)).mono (fun ⟨u, _⟩ => by by_cases e : u = v <;> simp +contextual [falseOn, e]) le_rfl
    refine (ih fun x => .ask v true (answered x _) (answered x _)).mono subset_rfl (le_of_eq ?_)
    rw [card_insert_of_notMem new]; ring

end Easy
end DenseCNF
