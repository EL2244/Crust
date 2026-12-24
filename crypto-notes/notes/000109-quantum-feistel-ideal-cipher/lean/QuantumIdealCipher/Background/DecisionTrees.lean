import QuantumIdealCipher.Definitions.TestCircuits

/-! # Decision trees

Renaming a tree, the tree that makes a list of tests, and the tests that a tree makes on its way to a leaf. -/

noncomputable section
namespace Complexity.DecisionTree
variable {A A' L L' I : Type}

@[simp] theorem leafAt_leaf (passes : A → Prop) (label : L) : (leaf label).leafAt passes = label := rfl

@[simp] theorem depth_leaf (label : L) : (leaf label : DecisionTree A L).depth = 0 := rfl

theorem leafAt_query (passes : A → Prop) (a : A) [Decidable (passes a)] (next : Bool → DecisionTree A L) :
    (query a next).leafAt passes = (next (passes a)).leafAt passes := by
  by_cases h : passes a <;> simp [leafAt, eval, h]

/-! ## Renaming -/

/-- Renames the tests and the leaves. -/
def relabel (f : A → A') (g : L → L') : DecisionTree A L → DecisionTree A' L'
  | leaf label => leaf (g label)
  | query a next => query (f a) fun b => (next b).relabel f g

@[simp] theorem leafAt_relabel (f : A → A') (g : L → L') (passes : A' → Prop) (t : DecisionTree A L) :
    (t.relabel f g).leafAt passes = g (t.leafAt fun a => passes (f a)) := by
  induction t with
  | leaf => rfl
  | query a next ih => exact ih _

@[simp] theorem depth_relabel (f : A → A') (g : L → L') (t : DecisionTree A L) : (t.relabel f g).depth = t.depth := by
  induction t with
  | leaf => rfl
  | query a next ih => simp only [relabel, depth, ih]

/-! ## A list of tests -/

open Classical in
/-- Makes all the tests in a list. The tests outside the list count as failed. -/
def testAll (test : I → A) : List I → ((I → Bool) → L) → DecisionTree A L
  | [], f => leaf (f fun _ => false)
  | i :: l, f => query (test i) fun passed => testAll test l fun o => f (if passed then Function.update o i true else o)

open Classical in
theorem leafAt_testAll (test : I → A) (passes : A → Prop) (l : List I) (f : (I → Bool) → L) :
    (testAll test l f).leafAt passes = f fun i => i ∈ l ∧ passes (test i) := by
  induction l generalizing f with
  | nil => simp [testAll]
  | cons i l ih =>
    rw [testAll, leafAt_query, ih]
    refine congrArg f (funext fun j => ?_)
    by_cases outcome : passes (test i) <;> by_cases same : j = i <;> simp [same, outcome]

theorem depth_testAll (test : I → A) (l : List I) (f : (I → Bool) → L) : (testAll test l f).depth = l.length := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih => simp [testAll, depth, ih]

/-! ## The path through a tree -/

open Classical in
/-- The tests that a tree makes, if these are their outcomes. -/
def testsMade (passes : A → Prop) : DecisionTree A L → List A
  | leaf _ => []
  | query a next => a :: (next (passes a)).testsMade passes

theorem length_testsMade_le (passes : A → Prop) (t : DecisionTree A L) : (t.testsMade passes).length ≤ t.depth := by
  induction t with
  | leaf => exact le_rfl
  | query a next ih => by_cases h : passes a <;> simp [testsMade, depth, h, ih]

/-- Two rules that agree along the path of the first lead the same way. -/
theorem testsMade_congr {passes passes' : A → Prop} {t : DecisionTree A L}
    (h : ∀ a ∈ t.testsMade passes, passes' a ↔ passes a) :
    t.testsMade passes' = t.testsMade passes ∧ t.leafAt passes' = t.leafAt passes := by
  classical
  induction t with
  | leaf => exact ⟨rfl, rfl⟩
  | query a next ih =>
    obtain ⟨here, later⟩ := List.forall_mem_cons.1 h
    simpa only [testsMade, leafAt_query, here, List.cons.injEq, true_and] using ih _ later

end Complexity.DecisionTree

namespace QuantumIdealCipher
export Complexity.DecisionTree (leafAt_query leafAt_relabel depth_relabel leafAt_testAll depth_testAll testsMade_congr)
end QuantumIdealCipher
