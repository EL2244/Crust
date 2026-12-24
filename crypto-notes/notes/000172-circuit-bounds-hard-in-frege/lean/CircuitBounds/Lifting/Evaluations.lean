import CircuitBounds.Basics.Strategies
import CircuitBounds.Lifting.Layers
import CircuitBounds.Lifting.Reasons
/-!
# A tree for each subformula

Step 1 of the proof of Theorem 10.3. As the layers are removed from the circuit, the subformulas of a short refutation get
shallow decision trees, one level of depth after another.
-/
noncomputable section
namespace CircuitBounds
open ProofSystems Frege
variable {V V' W : Type}

/-! ## Negating the result of a tree -/

/-- The tree that tests whether the result of `T` is `b`. -/
def Tree.is (T : Tree V) (b : Bool) : Tree V := T.bind fun c => .leaf (c == b)

@[simp] theorem Tree.height_is (T : Tree V) (b : Bool) : (T.is b).height = T.height := by
  unfold is
  induction T <;> simp [bind, height, *]

@[simp] theorem Tree.is_is (T : Tree V) (b : Bool) : (T.is b).is b = T := by
  unfold is
  induction T <;> simp [bind, *]

theorem Tree.project_is (ρ : Projection V' V) (T : Tree V') (b : Bool) : (T.is b).project ρ = (T.project ρ).is b := by
  unfold is
  induction T <;> simp [bind, project, *]

@[simp] theorem Tree.branch_is {T : Tree V} {β : Term V} {b c : Bool} : (T.is b).Branch β c ↔ T.Branch β (c == b) := by
  refine branch_bind.trans ⟨?_, fun branch => ⟨β, _, [], branch, by simpa using .leaf c, by simp⟩⟩
  rintro ⟨γ, d, _, branch, ⟨⟩, rfl⟩
  simpa using branch

/-! ## Evaluations -/

/-- The DNF which says that the tree of some reason gives `A` the value `b`. -/
def reasonTerms (tree : Formula W → Tree V) (A : Formula W) (b : Bool) : DNF V :=
  {β | ∃ p ∈ reasons A b, (tree p.1).Branch β p.2}

theorem project_reasonTerms (ρ : Projection V' V) (tree : Formula W → Tree V') (A : Formula W) (b : Bool) :
    (reasonTerms tree A b).project ρ = reasonTerms (fun B => (tree B).project ρ) A b := by
  ext β
  constructor
  · rintro ⟨γ, ⟨p, mem, branch⟩, e⟩
    exact ⟨p, mem, Tree.branch_project.2 ⟨γ, branch, e⟩⟩
  · rintro ⟨p, mem, branch⟩
    obtain ⟨γ, branch, e⟩ := Tree.branch_project.1 branch
    exact ⟨γ, ⟨p, mem, branch⟩, e⟩

/-- A reduction of `Φ` to `Ψ`, and for each formula a tree of height `k` in the variables of `Ψ`. The trees follow the
connectives of those formulas of `subs` that have depth at most `d`, in the sense of `Tree.Represents` with `r` further
questions. -/
structure Evaluation (Φ : CNF W) (subs : Finset (Formula W)) (Ψ : Constraints V) (r k d : ℕ) where
  ρ : Projection W V
  tree : Formula W → Tree V
  reduces : ρ.Reduces (.ofCNF Φ) Ψ
  height_le : ∀ A, (tree A).height ≤ k
  tree_var : ∀ v, tree (.var v) = .ask (ρ v)
  tree_const : ∀ b, tree (.const b) = .leaf b
  tree_not : ∀ A, tree (.not A) = (tree A).is false
  tree_wide : ∀ A ∈ subs, A.depth ≤ d → ∀ b, IsWide A b → ((tree A).is b).Represents Ψ r (reasonTerms tree A b)

/-- The trees of variables, constants and negations are prescribed. The others are taken from `T`. -/
def treesFrom (ρ : Projection W V) (T : Formula W → Tree V) : Formula W → Tree V
  | .var v => .ask (ρ v)
  | .const b => .leaf b
  | .not A => (treesFrom ρ T A).is false
  | A => T A

theorem height_treesFrom {k : ℕ} (pos : 0 < k) (ρ : Projection W V) {T : Formula W → Tree V} (h : ∀ A, (T A).height ≤ k)
    (A : Formula W) : (treesFrom ρ T A).height ≤ k := by
  induction A with
  | var => exact pos
  | const => exact Nat.zero_le _
  | not A ih => rwa [treesFrom, Tree.height_is]
  | _ => exact h _

namespace Evaluation
variable {Φ : CNF W} {subs : Finset (Formula W)} {Ψ : Constraints V} {Ψ' : Constraints V'} {r k d h : ℕ}

/-- Formulas of depth 0 have trees of height 1. -/
def start {ρ : Projection W V} (reduces : ρ.Reduces (.ofCNF Φ) Ψ) : Evaluation Φ subs Ψ r 1 0 where
  ρ := ρ
  tree := treesFrom ρ fun _ => .leaf true
  reduces := reduces
  height_le := height_treesFrom Nat.one_pos ρ fun _ => Nat.zero_le _
  tree_var _ := rfl
  tree_const _ := rfl
  tree_not _ := rfl
  tree_wide A _ depth b wide := by
    obtain ⟨p, mem⟩ := exists_reason A b
    have := (depth_reason mem).2 wide
    omega

/-- A further projection is applied to all the trees. -/
def project (E : Evaluation Φ subs Ψ' r k d) {ρ : Projection V' V} (reduces : ρ.Reduces Ψ' Ψ) :
    Evaluation Φ subs Ψ r k d where
  ρ := E.ρ.trans ρ
  tree A := (E.tree A).project ρ
  reduces := E.reduces.trans reduces
  height_le A := by simpa using E.height_le A
  tree_var v := by rw [E.tree_var]; rfl
  tree_const b := by rw [E.tree_const]; rfl
  tree_not A := by rw [E.tree_not, Tree.project_is]
  tree_wide A mem depth b wide := by
    rw [← Tree.project_is, ← project_reasonTerms]
    exact (E.tree_wide A mem depth b wide).project reduces

theorem treesFrom_eq (E : Evaluation Φ subs Ψ r k d) {T : Formula W → Tree V} (same : ∀ A, A.depth ≤ d → T A = E.tree A)
    {A : Formula W} (depth : A.depth ≤ d) : treesFrom E.ρ T A = E.tree A := by
  induction A with
  | var v => exact (E.tree_var v).symm
  | const b => exact (E.tree_const b).symm
  | not A ih => rw [treesFrom, ih depth, E.tree_not]
  | _ => exact same _ depth

/-- **One more level.** A formula of the next level is a DNF in the branches of the trees of its reasons. Simplify all these
DNFs at once, and give their trees to the formulas. -/
theorem deepen (E : Evaluation Φ subs Ψ' (3 * h) k d) (simplifies : Simplifies Ψ' Ψ k h) (pos : 0 < h) (le : k ≤ 21 * h ^ 2)
    (few : subs.card * (43 * h ^ 2) < 2 ^ h) : Nonempty (Evaluation Φ subs Ψ (3 * h) (21 * h ^ 2) (d + 1)) := by
  classical
  obtain ⟨ρ, reduces, all⟩ := simplifies subs few (fun A => reasonTerms E.tree A A.isOr)
    fun _ _ ⟨p, _, branch⟩ => branch.length_le.trans (E.height_le _)
  choose new height represents using all
  let old := E.project reduces
  let T (A : Formula W) := if next : A ∈ subs ∧ d < A.depth then (new A next.1).is A.isOr else old.tree A
  have kept {A : Formula W} : A.depth ≤ d → treesFrom old.ρ T A = old.tree A :=
    old.treesFrom_eq fun A depth => dite_eq_right fun next => by omega
  refine ⟨old.ρ, treesFrom old.ρ T, old.reduces, height_treesFrom (by positivity) _ fun A => ?_,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun A mem depth b wide => ?_⟩
  · unfold T
    split
    exacts [(Tree.height_is ..).trans_le (height ..), (old.height_le A).trans le]
  -- The reasons lie on lower levels, so their trees are the old ones.
  have terms : reasonTerms (treesFrom old.ρ T) A b = reasonTerms old.tree A b :=
    Set.ext fun β => exists_congr fun p => and_congr_right fun reason => by
      rw [kept (by have := (depth_reason reason).2 wide; omega)]
  rw [terms]
  obtain lower | next := Nat.lt_or_ge d A.depth |>.symm
  · rw [kept lower]
    exact old.tree_wide A mem lower b wide
  · have own : treesFrom old.ρ T A = T A := by cases A <;> first | rfl | cases b <;> cases wide
    rw [own, show T A = _ from dite_eq_left ⟨mem, next⟩, eq_isOr_of_isWide wide, Tree.is_is]
    exact project_reasonTerms ρ E.tree A _ ▸ represents A mem

end Evaluation
end CircuitBounds
