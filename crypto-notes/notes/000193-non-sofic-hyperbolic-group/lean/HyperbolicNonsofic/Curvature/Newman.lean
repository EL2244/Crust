import Mathlib

/-! # Newman's lemma -/

namespace HyperbolicNonsofic

open Relation

/-- If rewriting always lowers a weight, and any two single steps can be brought back together, then every element has
a normal form that rewriting does not change. -/
theorem exists_normalForm {α : Type} {r : α → α → Prop} (weight : α → ℕ) (lowers : ∀ a b, r a b → weight b < weight a)
    (joins : ∀ a b c, r a b → r a c → Join (ReflTransGen r) b c) :
    ∃ normal : α → α, (∀ a, ReflTransGen r a (normal a)) ∧ (∀ a b, ¬ r (normal a) b) ∧
      ∀ a b, r a b → normal a = normal b := by
  have wf : WellFounded fun b a => r a b := Subrelation.wf (lowers _ _) (measure weight).wf
  have stops (a) : ∃ n, ReflTransGen r a n ∧ ∀ b, ¬ r n b := by
    induction a using wf.induction with | _ a ih
    by_cases h : ∃ b, r a b
    · obtain ⟨b, hb⟩ := h
      obtain ⟨n, hn, stop⟩ := ih b hb
      exact ⟨n, hn.head hb, stop⟩
    · exact ⟨a, .refl, not_exists.1 h⟩
  choose normal reaches stop using stops
  suffices ∀ a b, ReflTransGen r a b → normal a = normal b from
    ⟨normal, reaches, stop, fun a b h => this a b (.single h)⟩
  intro a
  induction a using wf.induction with | _ a ih
  intro b hab
  obtain rfl | ⟨a₁, h₁, hb⟩ := hab.cases_head
  · rfl
  obtain e | ⟨a₂, h₂, hn⟩ := (reaches a).cases_head
  · exact (stop a a₁ (e ▸ h₁)).elim
  obtain ⟨d, hd₁, hd₂⟩ := joins a a₁ a₂ h₁ h₂
  calc normal a = normal (normal a) := ((reflTransGen_iff_eq (stop a)).1 (reaches _)).symm
    _ = normal d := by rw [← ih a₂ h₂ _ hn, ih a₂ h₂ _ hd₂]
    _ = normal b := by rw [← ih a₁ h₁ _ hd₁, ih a₁ h₁ _ hb]

end HyperbolicNonsofic
