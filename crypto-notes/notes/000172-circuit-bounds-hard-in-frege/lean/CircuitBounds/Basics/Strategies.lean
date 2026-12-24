import CircuitBounds.Basics.Trees
import Shared.ProofSystems.Consistency
/-!
# Strategies for bluffing

An examiner asks for the values of variables and remembers at most `t` answers. A formula is `t`-consistent if she can be
answered so that what she remembers never contradicts a constraint.
-/
namespace CircuitBounds
open ProofSystems
variable {V : Type} {π π' : PartialAssignment V} {P Q : (V → Bool) → Prop}

def Extends (y : V → Bool) (π : PartialAssignment V) : Prop := ∀ l ∈ π, y l.1 = l.2

/-- The answers `π` make `P` true, whatever the other variables are. -/
def Satisfies (π : PartialAssignment V) (P : (V → Bool) → Prop) : Prop := ∀ y, Extends y π → P y

theorem Satisfies.mono (h : Satisfies π P) (more : π ⊆ π') : Satisfies π' P := fun y hy => h y fun l hl => hy l (more hl)

/-- **Definition 8.1.** The answers that the examiner may hold are those in `H`. -/
structure Constraints.Strategy (Ψ : Constraints V) (t : ℕ) (H : PartialAssignment V → Prop) : Prop where
  empty : H []
  forget : ∀ {π π'}, H π → π' ⊆ π → H π'
  extend : ∀ {π}, H π → π.length < t → ∀ v, ∃ b, H ((v, b) :: π)
  /-- The answers can be reconciled with any one constraint. The paper asks this only when all variables of the constraint
  have been answered. For τ_f(U) the difference is at most 3 in `t`. -/
  safe : ∀ {π P}, H π → Ψ.OneImplies P → ∃ y, Extends y π ∧ P y

def Constraints.Consistent (Ψ : Constraints V) (t : ℕ) : Prop := ∃ H, Ψ.Strategy t H

/-- Each constraint depends on at most `w` variables. -/
def Constraints.WidthAtMost (Ψ : Constraints V) (w : ℕ) : Prop :=
  ∀ Γ ∈ Ψ, ∃ scope : List (Atom V), scope.length ≤ w ∧ ∀ y y', (∀ a ∈ scope, a.eval y = a.eval y') → Γ y → Γ y'

/-- The tree that asks one question. -/
def Tree.ask (a : Atom V) : Tree V := .query a .leaf

theorem Tree.branch_ask {a : Atom V} {β : Term V} {b : Bool} : (Tree.ask a).Branch β b ↔ β = [a.is b] := by
  refine ⟨fun h => ?_, fun e => e ▸ .query b (.leaf b)⟩
  cases h with
  | query _ h => cases h; rfl

namespace Constraints.Strategy
variable {Ψ : Constraints V} {t k w : ℕ} {H : PartialAssignment V → Prop} (S : Ψ.Strategy t H)
include S

theorem exists_extension (h : H π) : ∃ y, Extends y π :=
  (S.safe (P := fun _ => True) h (.inl fun _ => trivial)).imp fun _ => And.left

/-- The questions of a tree can be answered. -/
theorem follow (T : Tree V) (h : H π) (room : π.length + T.height ≤ t) :
    ∃ π', H π' ∧ π ⊆ π' ∧ π'.length ≤ π.length + T.height ∧ ∃ b β, T.Branch β b ∧ Satisfies π' β.Holds := by
  induction T generalizing π with
  | leaf b => exact ⟨π, h, List.Subset.refl _, le_rfl, b, [], .leaf b, fun y _ => Term.holds_nil y⟩
  | query a next ih =>
    obtain ⟨π₁, c, h₁, more, _, answer⟩ :
        ∃ π₁ c, H π₁ ∧ π ⊆ π₁ ∧ π₁.length ≤ π.length + 1 ∧ Satisfies π₁ fun y => a.eval y = c := by
      cases a with
      | const b => exact ⟨π, b, h, List.Subset.refl _, by omega, fun _ _ => rfl⟩
      | lit v b =>
        obtain ⟨c, hc⟩ := S.extend h (by simp only [Tree.height] at room; omega) v
        exact ⟨_, c == b, hc, by simp, le_rfl, fun y hy => congrArg (· == b) (hy _ List.mem_cons_self)⟩
    have := Tree.height_next_lt a next c
    obtain ⟨π₂, h₂, more₂, _, b, β, branch, satisfies⟩ := ih c h₁ (by omega)
    refine ⟨π₂, h₂, List.Subset.trans more more₂, by omega, b, _, .query c branch, fun y hy => ?_⟩
    simp [answer.mono more₂ y hy, satisfies y hy]

/-- So can those of several trees. -/
theorem follow_all {I : Type} (T : I → Tree V) (height : ∀ i, (T i).height ≤ k) (l : List I) (h : H π)
    (room : π.length + l.length * k ≤ t) :
    ∃ π', H π' ∧ π ⊆ π' ∧ π'.length ≤ π.length + l.length * k ∧
      ∀ i ∈ l, ∃ b β, (T i).Branch β b ∧ Satisfies π' β.Holds := by
  induction l with
  | nil => exact ⟨π, h, by simp⟩
  | cons i l ih =>
    rw [List.length_cons, Nat.succ_mul] at room ⊢
    have := height i
    obtain ⟨π₁, h₁, more₁, _, others⟩ := ih (by omega)
    obtain ⟨π₂, h₂, more₂, _, first⟩ := S.follow (T i) h₁ (by omega)
    refine ⟨π₂, h₂, List.Subset.trans more₁ more₂, by omega, List.forall_mem_cons.2 ⟨first, fun j hj => ?_⟩⟩
    obtain ⟨b, β, branch, satisfies⟩ := others j hj
    exact ⟨b, β, branch, satisfies.mono more₂⟩

/-- To remember that a term is true, one answer for each of its atoms is enough. -/
theorem forget_all_but (θ : Term V) (h : H π) (satisfies : Satisfies π θ.Holds) :
    ∃ π' ⊆ π, π'.length ≤ θ.length ∧ Satisfies π' θ.Holds := by
  classical
  induction θ with
  | nil => exact ⟨[], by simp [Satisfies]⟩
  | cons a θ ih =>
    simp only [Satisfies, Term.holds_cons] at satisfies ⊢
    obtain ⟨π', fewer, length, rest⟩ := ih fun y hy => (satisfies y hy).2
    obtain ⟨y, hy⟩ := S.exists_extension h
    cases a with
    | const b => exact ⟨π', fewer, Nat.le_succ_of_le length, fun y' hy' => ⟨(satisfies y hy).1, rest y' hy'⟩⟩
    | lit v b =>
      -- The answer for v is in π, since otherwise v could be flipped.
      have mem : (v, b) ∈ π := by
        by_contra missing
        have value : y v = b := by simpa using (satisfies y hy).1
        have flipped : Extends (Function.update y v (!b)) π := fun l hl => by
          have : l.1 ≠ v := fun e => missing (by rwa [← value, ← e, hy l hl])
          simpa [this] using hy l hl
        simpa using (satisfies _ flipped).1
      refine ⟨(v, b) :: π', List.cons_subset.2 ⟨mem, fewer⟩, Nat.succ_le_succ length, fun y' hy' => ?_⟩
      obtain ⟨value, others⟩ := List.forall_mem_cons.1 hy'
      exact ⟨by simpa using value, rest y' others⟩

/-- After the variables of a constraint have been asked for, the answers satisfy it. -/
theorem satisfy_constraint (narrow : Ψ.WidthAtMost w) (implied : Ψ.OneImplies P) (h : H π) (room : π.length + w ≤ t) :
    ∃ π', H π' ∧ π ⊆ π' ∧ π'.length ≤ π.length + w ∧ Satisfies π' P := by
  obtain always | ⟨Γ, mem, implies⟩ := implied
  · exact ⟨π, h, List.Subset.refl _, by omega, fun y _ => always y⟩
  obtain ⟨scope, _, depends⟩ := narrow Γ mem
  obtain ⟨π', h', more, _, answered⟩ := S.follow_all (k := 1) Tree.ask (fun _ => le_rfl) scope h (by omega)
  obtain ⟨y, hy, holds⟩ := S.safe h' (.inr ⟨Γ, mem, fun _ => id⟩)
  refine ⟨π', h', more, by omega, fun y' hy' => implies y' (depends y y' (fun a ha => ?_) holds)⟩
  obtain ⟨b, β, branch, satisfies⟩ := answered a ha
  obtain rfl := Tree.branch_ask.1 branch
  have value (y) (hy : Extends y π') : a.eval y = b := by simpa using satisfies y hy
  rw [value y hy, value y' hy']

/-- If the answers imply a clause, then after one more question they make one of its atoms true. The question is needed for
a clause that contains a variable and its negation. -/
theorem satisfy_atom {C : Set (Atom V)} (implies : Satisfies π fun y => ∃ a ∈ C, a.eval y = true) (h : H π)
    (room : π.length < t) :
    ∃ π', H π' ∧ π ⊆ π' ∧ π'.length ≤ π.length + 1 ∧ ∃ a ∈ C, Satisfies π' fun y => a.eval y = true := by
  classical
  by_cases both : ∃ v, ∀ b, Atom.lit v b ∈ C
  · obtain ⟨v, mem⟩ := both
    obtain ⟨b, hb⟩ := S.extend h room v
    exact ⟨_, hb, by simp, le_rfl, _, mem b, fun y hy => by simpa using hy _ List.mem_cons_self⟩
  -- Set the variables outside π so as to falsify the clause. An atom that is still true is made true by π.
  obtain ⟨y, hy⟩ := S.exists_extension h
  obtain ⟨a, mem, value⟩ := implies (fun v => if (v, y v) ∈ π then y v else Atom.lit v true ∉ C) fun l hl => by
    simp [hy l hl, hl]
  refine ⟨π, h, List.Subset.refl _, by omega, a, mem, fun y' hy' => ?_⟩
  cases a with
  | const b => exact value
  | lit v b =>
    by_cases answered : (v, y v) ∈ π
    · have same : y' v = y v := hy' _ answered
      simpa [answered, same] using value
    · exact (both ⟨v, by cases b <;> simp_all⟩).elim

end Constraints.Strategy
end CircuitBounds
