import SymmetricActions.Definitions
import Shared.Cryptography.Spaces
import Shared.Complexity.PolyTime.Bridge

/-! # Objects and permutations in polynomial time

A machine can pass between an object or a permutation and its bits, so that an algorithm on them gives a circuit. -/

noncomputable section
namespace SymmetricActions
open Equiv Complexity Cryptography

variable {A : Action}

instance {n : ℕ} : Coded (Idx (A.Object n)) := inferInstanceAs (Coded (Fin (A.length n)))
instance {n : ℕ} : Coded (Idx (Perm (Fin n))) := inferInstanceAs (Coded (Idx (Fin n → Fin n)))

variable {α : Type} {e : α → Tree} {n : α → ℕ}

@[ptime] theorem pspace_perm (hn : PTime e n) : PSpace e fun a => Perm (Fin (n a)) :=
  have tables : PSpace e fun a => Fin (n a) → Fin (n a) := .arrow (.fin hn) (pspace_fin hn)
  ⟨tables.idx,
    PTime.pull tables.read (fun p : Σ a, Perm (Fin (n a)) × Idx (Perm (Fin (n a))) => ⟨p.1, ⇑p.2.1, p.2.2⟩) .self,
    PTime.pull tables.write (fun p : Σ a, Perm (Fin (n a)) => ⟨p.1, ⇑p.2⟩) .self⟩

@[ptime] theorem pspace_object (length : PTime e fun a => A.length (n a)) : PSpace e fun a => A.Object (n a) :=
  ⟨Listed.fin length,
    PTime.app (fun p : Σ a, A.Object (n a) × Fin (A.length (n a)) => p.2.1.1) (fun p => p.2.2)
      PTree.self.snd.fst PTree.self.snd.snd,
    PTree.self.snd⟩

theorem Action.IsEfficient.ptime_smul (hA : A.IsEfficient) {g : ∀ a, Perm (Fin (n a))} {x : ∀ a, A.Object (n a)}
    (hn : PTime e n) (hg : PTime e g) (hx : PTime e x) : PTime e fun a => g a • x a :=
  (PolyTime.ptime hA.relabel).pull (fun a => ⟨n a, g a, x a⟩) (PTree.node hn (PTree.node hg hx))

end SymmetricActions
