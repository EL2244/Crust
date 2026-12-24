import TensorIsomorphism.Codes.Ladder
import TensorIsomorphism.Moves.Feasible

/-! # The ladder of codes has an exact preimage sampler, and all its maps take polynomial time -/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography Matrix

namespace ReplaceColumn
variable {F : GF} {k n : ℕ}

/-- A parent together with the two public columns. -/
abbrev Parent (F : GF) (k n : ℕ) : Type := Mat F k n × (Fin k → F) × (Fin k → F)

/-- What must be added to the parent and the coins in order to add `z` to the child `(u, p)`. -/
def lift (u : ℕ) (p : Ratio F) (z : Mat F k n) : Parent F k n :=
  (of fun i j => if j.val = u then 0 else z i j, if p = none then (0, column z u) else (column z u, 0))

def child (u : ℕ) (p : Ratio F) (y : Parent F k n) : Mat F k n :=
  of fun i j => if j.val = u then combine p y.2.1 y.2.2 i else y.1 i j

theorem lifts (u : ℕ) (p : Ratio F) : Move.Lifts (child (k := k) (n := n) u p) fun _ => lift u p := by
  refine ⟨fun y z => ?_, fun _ z => ?_⟩
  · ext i j
    by_cases h : j.val = u
    · subst h
      cases p <;> simp [child, lift, combine, column, add_right_comm]
    · simp [child, lift, h]
  · refine Prod.ext (Matrix.ext fun i j => ?_) ?_
    · by_cases h : j.val = u <;> simp [lift, h]
    · cases p <;> simp [lift, ← mulVec_unitVector, neg_mulVec]

end ReplaceColumn

variable {α : Type} {e : α → Tree} {F : α → GF} {k n : α → ℕ}

@[ptime] theorem Monomial.ptime_matrix {Q : ∀ a, Monomial (F a) (n a)} (hF : PTime e F) (hn : PTime e n)
    (hQ : PTime e Q) : PTime e fun a => (Q a).matrix :=
  .congr (f := fun a => of fun i j => if (Q a).1 i = j then ((Q a).2 j).val else 0) (by polytime) fun a =>
    Matrix.ext (Q a).matrix_apply

@[ptime] theorem ReplaceColumn.ptime_child {u : α → ℕ} {p : ∀ a, Ratio (F a)} {y : ∀ a, Parent (F a) (k a) (n a)}
    (hF : PTime e F) (hk : PTime e k) (hn : PTime e n) (hu : PTime e u) (hp : PTime e p) (hy : PTime e y) :
    PTime e fun a => child (u a) (p a) (y a) := by
  have new : PTime e fun a => combine (p a) (y a).2.1 (y a).2.2 := by polytime
  polytime

@[ptime] theorem ReplaceColumn.ptime_lift {u : α → ℕ} {p : ∀ a, Ratio (F a)} {z : ∀ a, Mat (F a) (k a) (n a)}
    (hF : PTime e F) (hk : PTime e k) (hn : PTime e n) (hu : PTime e u) (hp : PTime e p) (hz : PTime e z) :
    PTime e fun a => lift (u a) (p a) (z a) := by
  polytime

variable [Coded α] (hF : PTime enc F) (hk : PTime enc k) (hn : PTime enc n)
include hF hk hn

open ReplaceColumn in
theorem replaceColumn_feasible : Move.Feasible (fun a => replaceColumn (F a) (k a) (n a)) fun _ => 0 := by
  have matrices : Written fun a => Mat (F a) (k a) (n a) := ⟨inferInstance, by polytime⟩
  have columns : Written fun a => (Fin (k a) → F a) × (Fin (k a) → F a) := ⟨inferInstance, by polytime⟩
  refine .of_sampler (Seed := fun a => Parent (F a) (k a) (n a))
    (fun a (u : Position (n a) × Ratio (F a)) y x => (y + lift u.1 u.2 (x - child u.1 u.2 y) : Parent _ _ _))
    (fun a u => .of_eq ((lifts (k := k a) (n := n a) u.1 u.2).law_eq.trans (law_prod _)) le_rfl) ?_ (by efficiently)
    ⟨?_, ?_, columns, ?_, ?_, ?child, ?_⟩ matrices matrices
  case child =>
    show Efficient fun a (p : (Position (n a) × Ratio (F a)) × Parent (F a) (k a) (n a)) => child p.1.1 p.1.2 p.2
    efficiently
  all_goals dsimp +instances only [replaceColumn]; efficiently

theorem codeLadder_efficient : Ladder.IsEfficient fun a => codeLadder (F a) (k a) (n a) := by
  have basis : PTime (ext enc fun a => Mat (F a) (k a) (n a)) fun p =>
      orthogonalTo (fun u : Fin (k p.1 - 1) => column p.2 u) 1 := by polytime
  have top : NearlySamplable fun a =>
      law fun M : Mat (F a) (k a) (n a) => (M, orthogonalTo (fun u : Fin (k a - 1) => column M u) 1 0) :=
    nearlySamplable_iff.2 (.law (by polytime) (PTime.var.pair (PTime.app _ (fun _ => 0) basis.rows (.const 0))))
  have hF' : PTime enc fun l : α × ℕ => F l.1 := hF.pull _ PTree.self.fst
  have hk' : PTime enc fun l : α × ℕ => k l.1 := hk.pull _ PTree.self.fst
  have hn' : PTime enc fun l : α × ℕ => n l.1 := hn.pull _ PTree.self.fst
  have matrices : Written fun l : α × ℕ => Mat (F l.1) (k l.1) (n l.1) := ⟨inferInstance, by polytime⟩
  refine ⟨?_, top, ?_, matrices, ?_, ?_, ?_, ?_, ?_, (replaceColumn_feasible hF' hk' hn').toIsEfficient, ?_⟩
  all_goals dsimp +instances only [codeLadder]; efficiently

end TensorIsomorphism
