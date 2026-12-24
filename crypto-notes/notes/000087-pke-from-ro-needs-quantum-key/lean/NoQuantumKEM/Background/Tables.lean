import NoQuantumKEM.Background.Algorithms
import Shared.Cryptography.Ideal.Basic
import Shared.Probability.Basic

/-!
# Partial tables and decision trees

The conventions of Section 6.1. A decision tree is a deterministic classical algorithm, and its leaf is the table of its
queries and answers. The one fact of substance is that a tree learns nothing about the points that it does not read.
-/

noncomputable section
namespace NoQuantumKEM
open Shared.Quantum
open Cryptography (QueryAlg)

variable {X Y : Register} {α : Type}

/-- A partial table. The points at which it is `none` are free. -/
abbrev Table (X Y : Register) : Type := X → Option Y

/-- The paper's `G[D]`. For a uniform `G` it is a uniform extension of `D`. -/
def reprogram (D : Table X Y) (G : X → Y) : X → Y := fun x => (D x).getD (G x)

/-! ## One query to `G` implements one query to `G[D]` -/

section
variable [AddCommGroup Y] {In Out : Type} [Fintype In] [DecidableEq In] [Nonempty In] [Fintype Out] {q : ℕ}

/-- Reprogramming puts known values on a known set. -/
theorem splice_eq_reprogram (D : Table X Y) (G : X → Y) :
    (fun x => if (D x).isSome then reprogram D 0 x else G x) = reprogram D G :=
  funext fun x => by unfold reprogram; cases D x <;> rfl

protected theorem Costs.reprogram {Φ : (X → Y) → Op In → Op Out} (h : Costs Φ q) (D : Table X Y) :
    Costs (fun G => Φ (reprogram D G)) q := by
  simpa only [splice_eq_reprogram] using h.splice (fun x => (D x).isSome) (reprogram D 0)

protected theorem StateCosts.reprogram {ρ : (X → Y) → Op Out} (h : StateCosts ρ q) (D : Table X Y) :
    StateCosts (fun G => ρ (reprogram D G)) q := by
  simpa only [splice_eq_reprogram] using h.splice (fun x => (D x).isSome) (reprogram D 0)

protected theorem IsAcceptance.reprogram {f : (X → Y) → ℝ} (h : IsAcceptance f q) (D : Table X Y) :
    IsAcceptance (fun G => f (reprogram D G)) q := by
  simpa only [splice_eq_reprogram] using h.splice (fun x => (D x).isSome) (reprogram D 0)

end

/-! ## Leaves -/

/-- A decision tree, of which only the queries matter. -/
abbrev DecisionTree (X Y : Register) : Type := QueryAlg X Y Unit

/-- The leaf that the tree reaches with the oracle `H`, as the table of its queries and answers. -/
def leaf (T : DecisionTree X Y) (H : X → Y) : Table X Y := fun x => if x ∈ T.asked H then some (H x) else none

variable {T T' T'' : DecisionTree X Y} {f : (X → Y) → α} {d e : ℕ}

theorem leaf_eq_none {H : X → Y} {x : X} : leaf T H x = none ↔ x ∉ T.asked H := by simp [leaf]

theorem reprogram_leaf (T : DecisionTree X Y) (H G : X → Y) (x : X) :
    reprogram (leaf T H) G x = if x ∈ T.asked H then H x else G x := by
  by_cases asked : x ∈ T.asked H <;> simp [reprogram, leaf, asked]

/-- The algorithm that makes the queries of a tree and outputs the leaf. -/
def withLeaf : QueryAlg X Y Unit → QueryAlg X Y (Table X Y)
  | .ret _ => .ret fun _ => none
  | .ask x next => .ask x fun y => (withLeaf (next y)).map fun D => Function.update D x (some y)

theorem run_withLeaf (T : DecisionTree X Y) (H : X → Y) : (withLeaf T).run H = leaf T H := by
  funext z
  induction T with
  | ret _ => simp [withLeaf, leaf]
  | ask x next ih => by_cases same : z = x <;> simp [withLeaf, ih, leaf, same]

theorem asked_withLeaf (T : DecisionTree X Y) (H : X → Y) : (withLeaf T).asked H = T.asked H := by
  induction T <;> simp [withLeaf, *]

theorem atMost_withLeaf (depth : T.AtMost d) : (withLeaf T).AtMost d := by
  induction T generalizing d with
  | ret _ => exact QueryAlg.atMost_ret _
  | ask x next ih =>
    cases d with
    | zero => exact False.elim depth
    | succ d => exact fun y => (ih y (depth y)).map _

/-- The value of `f` is known at each leaf of `T`. -/
def Determines (T : DecisionTree X Y) (f : (X → Y) → α) : Prop := ∀ H G, (∀ x ∈ T.asked H, G x = H x) → f G = f H

theorem Determines.resample (h : Determines T f) (H U : X → Y) : f (reprogram (leaf T H) U) = f H :=
  h H _ fun x asked => by rw [reprogram_leaf, ite_eq_left asked]

theorem determines_asked (T : DecisionTree X Y) : Determines T fun H => T.asked H :=
  fun _ _ same => QueryAlg.asked_congr same

theorem determines_leaf (T : DecisionTree X Y) : Determines T (leaf T) := fun H G same => funext fun x => by
  by_cases asked : x ∈ T.asked H <;> simp [leaf, QueryAlg.asked_congr same, asked, same]

/-! ## Given the leaf, a uniform oracle is a uniform extension of it -/

theorem ex_given_leaf (T : DecisionTree X Y) (F : Table X Y → (X → Y) → ℝ) :
    (unif (X → Y)).ex (fun H => F (leaf T H) H) =
      (unif (X → Y)).ex fun H => (unif (X → Y)).ex fun U => F (leaf T H) (reprogram (leaf T H) U) := by
  -- Exchange the unread values of one oracle for those of another. Doing this twice restores both.
  let exchange (p : (X → Y) × (X → Y)) : (X → Y) × (X → Y) :=
    (reprogram (leaf T p.1) p.2, fun x => if x ∈ T.asked p.1 then p.2 x else p.1 x)
  have twice : Function.Involutive exchange := fun p => by
    have same : T.asked (reprogram (leaf T p.1) p.2) = T.asked p.1 := (determines_asked T).resample _ _
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_) <;>
      by_cases asked : x ∈ T.asked p.1 <;> simp [exchange, reprogram_leaf, same, asked]
  simpa only [ex_unif_pair, exchange, (determines_leaf T).resample, Law.ex_const] using
    (ex_unif_comp (law_bijective twice.bijective) fun p => F (leaf T p.1) p.1).symm

theorem pr_given_leaf (T : DecisionTree X Y) (E : Table X Y → (X → Y) → Prop) :
    (unif (X → Y)).pr (fun H => E (leaf T H) H) =
      (unif (X → Y)).ex fun H => (unif (X → Y)).pr fun U => E (leaf T H) (reprogram (leaf T H) U) := by
  classical
  simpa only [Law.pr_eq] using ex_given_leaf T fun D H => if E D H then 1 else 0

/-! ## Going on from a leaf -/

/-- Run `T`, and then make the queries of an algorithm that depends on the leaf. -/
def graft (T : DecisionTree X Y) (next : Table X Y → QueryAlg X Y α) : DecisionTree X Y :=
  (withLeaf T).bind fun D => (next D).map fun _ => ()

theorem asked_graft (T : DecisionTree X Y) (next : Table X Y → QueryAlg X Y α) (H : X → Y) :
    (graft T next).asked H = T.asked H ++ (next (leaf T H)).asked H := by
  rw [graft, QueryAlg.asked_bind, QueryAlg.asked_map, asked_withLeaf, run_withLeaf]

theorem atMost_graft {next : Table X Y → QueryAlg X Y α} (depth : T.AtMost d) (more : ∀ D, (next D).AtMost e) :
    (graft T next).AtMost (d + e) :=
  (atMost_withLeaf depth).bind fun D => (more D).map _

/-- With every oracle, `T'` reads all that `T` reads. -/
def Refines (T' T : DecisionTree X Y) : Prop := ∀ H, ∀ x ∈ T.asked H, x ∈ T'.asked H

theorem Refines.refl (T : DecisionTree X Y) : Refines T T := fun _ _ asked => asked

theorem Refines.trans (h' : Refines T'' T') (h : Refines T' T) : Refines T'' T :=
  fun H x asked => h' H x (h H x asked)

theorem refines_graft (T : DecisionTree X Y) (next : Table X Y → QueryAlg X Y α) : Refines (graft T next) T :=
  fun H x asked => by simp [asked_graft, asked]

theorem Determines.of_refines (h : Determines T f) (finer : Refines T' T) : Determines T' f :=
  fun H G same => h H G fun x asked => same x (finer H x asked)

end NoQuantumKEM
