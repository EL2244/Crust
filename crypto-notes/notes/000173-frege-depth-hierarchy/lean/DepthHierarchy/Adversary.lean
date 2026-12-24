import DepthHierarchy.Trees
import Shared.ProofSystems.Consistency
/-!
# Questioning an adversary (Section 10)

A `Strategy` for `τ` (Definition 10.1) answers questions about the variables, and never shows a false clause to a questioner who
remembers at most `t` answers. So it can be asked the questions of a shallow decision tree.
-/
namespace DepthHierarchy
open ProofSystems Complexity
variable {V β : Type} {τ : CNF V} {t : ℕ} {H : PartialAssignment V → Prop} {π π' : PartialAssignment V}

/-- A list of answers, as a set. -/
def answers (π : PartialAssignment V) : Set (Literal V) := {l | l ∈ π}

@[simp] theorem mem_answers {l : Literal V} : l ∈ answers π ↔ l ∈ π := Iff.rfl

theorem answers_mono (h : π ⊆ π') : answers π ⊆ answers π' := fun _ hl => h hl

theorem consistent_answers (S : τ.Strategy t H) (h : H π) : LocallyConsistent τ (answers π) where
  one_value := by
    rintro ⟨v, b⟩ h₁ h₂
    cases b
    · exact S.one_value π h v ⟨h₂, h₁⟩
    · exact S.one_value π h v ⟨h₁, h₂⟩
  safe C hC := by
    by_contra! falsified
    exact S.safe π h C hC falsified

/-- Ask the questions of the tree `T`. -/
theorem ask (S : τ.Strategy t H) (T : DecisionTree V β) (h : H π) (room : π.length + T.depth ≤ t) :
    ∃ π' b, H π' ∧ π ⊆ π' ∧ π'.length ≤ π.length + T.depth ∧ Reaches T (answers π') b := by
  induction T generalizing π with
  | leaf b => exact ⟨π, b, h, List.Subset.refl _, le_rfl, rfl⟩
  | query y next ih =>
    have lower := DecisionTree.depth_next_lt y next
    obtain ⟨c, hc⟩ := S.extend π h (by have := lower true; omega) y
    have := lower c
    obtain ⟨π', b, h', sub, short, reaches⟩ := ih c hc (by rw [List.length_cons]; omega)
    rw [List.length_cons] at short
    exact ⟨π', b, h', fun l hl => sub (.tail _ hl), by omega, c, sub (.head _), reaches⟩

/-- Forget every answer that the tree `T` did not need. -/
theorem forget (S : τ.Strategy t H) {T : DecisionTree V β} {b : β} (h : H π) (reaches : Reaches T (answers π) b) :
    ∃ π', H π' ∧ π'.length ≤ T.depth ∧ Reaches T (answers π') b := by
  obtain ⟨branch, short, sub, enough⟩ := narrow_reaches T b _ reaches
  exact ⟨branch, S.forget π branch h sub, short, enough _ fun _ hl => hl⟩

end DepthHierarchy
