import Shared.Complexity.Machines.Space
import Shared.Complexity.PolyTime

/-!
# Evaluating a tree in polynomial space

A binary tree of polynomial depth, with short values at its nodes, is evaluated by depth-first search. The search keeps
one frame for each level of the current path: nothing on the way down to a left child, and the value of the left child
on the way down to a right one.
-/

noncomputable section

namespace NikeParties.Space

open Complexity

section Search
variable {V : Type} (n : ℕ) (leaf : List Bool → V) (op : List Bool → V → V → V)

/-- The path that the frames describe, last step first. -/
def path (frames : List (Option V)) : List Bool := frames.map Option.isSome

/-- A step of the search. The state consists of the frames, and the value of the current node if it is known. -/
def searchStep : List (Option V) × Option V → List (Option V) × Option V
  | (frames, none) => if frames.length < n then (none :: frames, none) else (frames, some (leaf (path frames)))
  | ([], some v) => ([], some v)
  | (none :: frames, some v) => (some v :: frames, none)
  | (some u :: frames, some v) => (frames, some (op (path frames) u v))

variable {n leaf op}

theorem length_searchStep_le {s : List (Option V) × Option V} (h : s.1.length ≤ n) :
    (searchStep n leaf op s).1.length ≤ n := by
  fun_cases searchStep n leaf op s <;> simp_all <;> omega

/-- The search returns to a node of height `j` with its value `f j`. -/
theorem searchStep_iterate {f : ℕ → List Bool → V}
    (eq : ∀ j w, f (j + 1) w = op w (f j (false :: w)) (f j (true :: w))) (j : ℕ) (frames : List (Option V))
    (h : frames.length + j = n) :
    ∃ t, t + 3 ≤ 2 ^ (j + 2) ∧ (searchStep n (f 0) op)^[t] (frames, none) = (frames, some (f j (path frames))) := by
  induction j generalizing frames with
  | zero => exact ⟨1, le_rfl, by simp [searchStep, ← h]⟩
  | succ j ih =>
    obtain ⟨t₀, h₀, left⟩ := ih (none :: frames) (by rw [List.length_cons]; omega)
    obtain ⟨t₁, h₁, right⟩ := ih (some (f j (path (none :: frames))) :: frames) (by rw [List.length_cons]; omega)
    refine ⟨t₁ + (t₀ + 1 + 1) + 1, by rw [pow_succ]; omega, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_add_apply, Function.iterate_succ_apply',
      Function.iterate_succ_apply, searchStep.eq_1, ite_eq_left (by omega), left, searchStep.eq_3, right, eq]
    rfl

end Search

/-- The value at the root can be computed in polynomial space, if the values at the leaves can. -/
theorem spaceFun_root {α : Type} {e : α → Complexity.Tree} {V : α → Type} [∀ a, Coded (V a)] {n : α → ℕ}
    (f : ∀ a, ℕ → List Bool → V a) (op : ∀ a, List Bool → V a → V a → V a)
    (eq : ∀ a j w, f a (j + 1) w = op a w (f a j (false :: w)) (f a j (true :: w))) (hV : Bounded e V) (hn : PTime e n)
    (leaves : SpaceFun (ext e fun _ => List Bool) fun p => f p.1 0 p.2)
    (hop : PTime (ext e fun a => List Bool × V a × V a) fun p => op p.1 p.2.1 p.2.2.1 p.2.2.2) :
    SpaceFun e fun a => f a (n a) [] := by
  let next (a : α) := searchStep (n a) (f a 0) (op a)
  have leaf : SpaceFun (ext e fun a => List (Option (V a)) × Option (V a)) fun p => f p.1 0 (path p.2.1) :=
    leaves.pull (fun p : Σ a, List (Option (V a)) × Option (V a) => ⟨p.1, path p.2.1⟩)
      (ptree_ext.node (show PTime _ fun p : Σ a, List (Option (V a)) × Option (V a) => path p.2.1 by polytime))
  have step : SpaceFun (ext e fun a => List (Option (V a)) × Option (V a)) fun p => next p.1 p.2 :=
    (leaf.map (fun p v => searchStep (n p.1) (fun _ => v) (op p.1) p.2) (by polytime)).congr <| by
      rintro ⟨a, _ | ⟨_ | _, _⟩, _ | _⟩ <;> rfl
  obtain ⟨b, hb, small⟩ := (hV.option.list hn.pbound).prod hV.option
  have short (a i) : ((next a)^[i] ([], none)).1.length ≤ n a := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Function.iterate_succ_apply' (next a) i _ ▸ length_searchStep_le ih
  have run := SpaceFun.iterate_two_pow step (hn.addNat (.const 2)) (PTime.nil.pair .none).space hb
    fun a i => small a (⟨_, short a i⟩, _)
  have result : SpaceFun e fun a => some (f a (n a) []) := by
    refine (run.map (fun _ s => s.2) PTime.var.snd).congr fun a => ?_
    obtain ⟨t, le, done⟩ := searchStep_iterate (n := n a) (eq a) (n a) [] (Nat.zero_add _)
    obtain ⟨rest, split⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_left le)
    rw [split, Function.iterate_add_apply, done, Function.iterate_fixed rfl]
    rfl
  exact SpaceTree.pull (PTree.self (e := fun a => enc (some (f a (n a) [])))).fst.space id result

end NikeParties.Space
