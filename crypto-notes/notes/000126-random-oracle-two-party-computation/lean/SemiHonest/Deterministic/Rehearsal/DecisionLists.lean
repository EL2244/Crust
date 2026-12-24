import SemiHonest.Deterministic.Rehearsal.Goal

/-!
# Decision lists

In a decision list (Definition 8.12), the sender of each round says in one bit whether it objects, and the first objection ends
the protocol. Each chance to object cuts a strip off the table.
-/

noncomputable section
namespace SemiHonest.Deterministic
open Classical

variable {X Y : Type}

/-- For each round, the cells on which its sender objects. -/
abbrev DecisionList (X Y : Type) := ℕ → X × Y → Prop

namespace DecisionList

/-- Somebody objects in one of the first `R` rounds. -/
def Stops (R : ℕ) (I : DecisionList X Y) (e : X × Y) : Prop := ∃ t < R, I t e

/-- The first objection on either of the two cells comes on only one of them. -/
def Separates (R : ℕ) (I : DecisionList X Y) (e e' : X × Y) : Prop :=
  ∃ t < R, ¬(I t e ↔ I t e') ∧ ∀ j < t, ¬I j e ∧ ¬I j e'

variable {R : ℕ} {I : DecisionList X Y} {e e' : X × Y}

theorem stops_succ : Stops (R + 1) I e ↔ Stops R I e ∨ I R e := Nat.exists_lt_succ_right

theorem separates_succ :
    Separates (R + 1) I e e' ↔ Separates R I e e' ∨ ¬(I R e ↔ I R e') ∧ ¬Stops R I e ∧ ¬Stops R I e' := by
  refine Nat.exists_lt_succ_right.trans (or_congr .rfl (and_congr .rfl ?_))
  simp only [Stops, not_exists, not_and, ← forall_and]

theorem stops_iff_of_not_separates (h : ¬Separates R I e e') : Stops R I e ↔ Stops R I e' := by
  induction R with
  | zero => simp [Stops]
  | succ R ih =>
    rw [separates_succ] at h
    rw [stops_succ, stops_succ]
    grind

/-- A decision list is a protocol with one bit a round, provided that each objection depends on the input of one party. -/
theorem exists_protocol [Nonempty X] [Nonempty Y] (R : ℕ) (I : DecisionList X Y)
    (own : ∀ t, ∃ i, ∀ e e', SameInput i e e' → (I t e ↔ I t e')) :
    ∃ T : Communication.Protocol X Y Unit, T.cost ≤ R ∧
      ∀ e e', T.transcript e.1 e.2 ≠ T.transcript e'.1 e'.2 ↔ Separates R I e e' := by
  induction R generalizing I with
  | zero => exact ⟨.output (), le_rfl, by simp [Communication.Protocol.transcript, Separates]⟩
  | succ R ih =>
    obtain ⟨rest, cost, separates⟩ := ih (fun t => I (t + 1)) fun t => own (t + 1)
    obtain ⟨T, cost', bits⟩ : ∃ T : Communication.Protocol X Y Unit, T.cost = rest.cost + 1 ∧
        ∀ e : X × Y, T.transcript e.1 e.2 = if I 0 e then [true] else false :: rest.transcript e.1 e.2 := by
      let next (objects : Bool) := if objects then .output () else rest
      obtain ⟨x₀, y₀⟩ := Classical.arbitrary (X × Y)
      obtain ⟨_ | _, own⟩ := own 0
      · refine ⟨.alice (fun x => I 0 (x, y₀)) next, by simp [Communication.Protocol.cost, next], fun e => ?_⟩
        by_cases h : I 0 e <;> simp [Communication.Protocol.transcript, next, own (e.1, y₀) e rfl, h]
      · refine ⟨.bob (fun y => I 0 (x₀, y)) next, by simp [Communication.Protocol.cost, next], fun e => ?_⟩
        by_cases h : I 0 e <;> simp [Communication.Protocol.transcript, next, own (x₀, e.2) e rfl, h]
    refine ⟨T, by omega, fun e e' => ?_⟩
    have later := separates e e'
    rw [bits, bits, Separates, Nat.exists_lt_succ_left]
    simp only [Nat.forall_lt_succ_left]
    by_cases h : I 0 e <;> by_cases h' : I 0 e'
    iterate 3 simp [h, h']
    simpa [h, h', Separates] using later

end DecisionList

/-- Add small events one at a time, until their union first has probability at least `τ`. -/
theorem exists_subfamily {α ι : Type} (ρ : Law α) (E : ι → α → Prop) {τ b : ℝ} (pos : 0 < τ) (small : ∀ j, ρ.pr (E j) ≤ b)
    (s : Finset ι) (enough : τ ≤ ρ.pr fun a => ∃ j ∈ s, E j a) :
    ∃ s' : Finset ι, τ ≤ (ρ.pr fun a => ∃ j ∈ s', E j a) ∧ (ρ.pr fun a => ∃ j ∈ s', E j a) ≤ τ + b := by
  induction s using Finset.induction_on with
  | empty => simp at enough; linarith
  | insert j s _ ih =>
    by_cases! h : τ ≤ ρ.pr fun a => ∃ j ∈ s, E j a
    · exact ih h
    · exact ⟨_, enough, (ρ.pr_le_add (F := E j) (G := fun a => ∃ j ∈ s, E j a) (by simp)).trans (by linarith [small j])⟩

end SemiHonest.Deterministic
