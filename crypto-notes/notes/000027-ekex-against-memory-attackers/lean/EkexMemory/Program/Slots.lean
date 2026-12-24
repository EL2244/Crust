import EkexMemory.Program.Walk
import EKEX.Size.Turns

/-! # The time slots of the short messages

Who begins a dialogue depends on its topic, and so on the run. To let all runs speak at the same time, each number gets one slot for
Alice and one for Bob, and the party who does not send it leaves its slot at 0. Bob speaks at even times and Alice at odd ones. -/

noncomputable section
namespace EkexMemory
open Complexity EKEX Dialogue
variable {last : ℕ}

/-- One dialogue. `number true` are Alice's numbers, and `number false` Bob's. -/
structure Slots (last : ℕ) : Type where
  (held g : Bool)
  number : Bool → Fin (last + 3) → 𝔽
  (opened asked discard : Bool)

namespace Slots

instance : Bits (Slots last) := writtenAs fun x => ((x.held, x.g), x.number, x.opened, x.asked, x.discard)

def silent : Slots last := ⟨false, false, 0, false, false, false⟩

def of (f : Form) (v : Bool) (d : (Bool × (Fin (last + 3) → 𝔽)) × Ending) : Slots last :=
  ⟨true, d.1.1, fun alice k => if aliceSends f v k = alice then d.1.2 k else 0, d.2 ≠ .closed, d.2 = .opened true, d.2 = .discard⟩

def ending (x : Slots last) : Ending :=
  if x.discard then .discard else if x.asked then .opened true else if x.opened then .opened false else .closed

theorem ending_of (f v) : ∀ d, (of (last := last) f v d).ending = d.2 := by rintro ⟨_, _ | (_ | _) | _⟩ <;> rfl

theorem circuit_ending : HasCirc (fun x : Slots last => x.ending) 100 := by circuit [ending]

def numberTime (alice : Bool) (k : ℕ) : ℕ := if alice then 2 * (k / 2) + 1 else 2 * ((k + 1) / 2)

/-- The time at which Alice says whether the dialogue is open. -/
def endTime (last : ℕ) : ℕ := 2 * ((last + 3) / 2) + 1

def time (j : Idx (Slots last)) : ℕ :=
  match (j : Idx ((Bool × Bool) × (Bool → Fin (last + 3) → 𝔽) × Bool × Bool × Bool)) with
  | .inl _heldAndG => 0
  | .inr (.inl number) => numberTime number.1 number.2.1
  | .inr (.inr (.inl _opened)) => endTime last
  | .inr (.inr (.inr (.inl _asked))) => endTime last + 1
  | .inr (.inr (.inr (.inr _discard))) => endTime last + 2

theorem time_lt (j : Idx (Slots last)) : time j < endTime last + 3 := by
  rcases j with _ | ⟨_ | _, k, _⟩ | _ | _ | _ <;> simp [time, numberTime, endTime] <;> omega

end Slots

/-- The dialogues of a run, in their slots. -/
def Strategy.slots (S : Strategy 8) (d : Spoken last) (i : Fin 8) : Slots last :=
  (d i).elim .silent (Slots.of (form (last + 1) i) ((S.topics (endings d) i).elim false (·.v)))

/-- One dialogue follows the other. -/
def shortTime (j : Idx (Fin 8 → Slots last)) : ℕ := j.1.val * (Slots.endTime last + 3) + Slots.time j.2

/-- The same values as `Spoken last`, with the bits of their slots. -/
def Slotted (_ : Strategy 8) (last : ℕ) : Type := Spoken last

instance (S : Strategy 8) : Bits (Slotted S last) := writtenAs (S.slots (last := last))

theorem Strategy.circuit_slots (S : Strategy 8) (few : last ≤ 127) : HasCirc (β := Slotted S last) (fun d : Spoken last => d) (2 ^ 40) := by
  have := S.circuit_topics
  show HasCirc (fun d : Spoken last => S.slots d) _
  circuit [slots.eq_unfold, endings.eq_unfold, Slots.of.eq_unfold]

/-- The dialogues can be read back from their slots. -/
theorem Strategy.circuit_spoken (S : Strategy 8) (few : last ≤ 127) : HasCirc (β := Spoken last) (fun d : Slotted S last => d) (2 ^ 40) := by
  have := Slots.circuit_ending (last := last)
  have read : HasCirc (fun (x : Fin 8 → Slots last) i =>
    if (x i).held then some (((x i).g, fun k => (x i).number true k + (x i).number false k), (x i).ending) else none) (2 ^ 40) := by circuit
  have both (b : Bool) (z : 𝔽) : (if b = true then z else 0) + (if b = false then z else 0) = z := by cases b <;> simp
  refine (read.comp_proj (f := fun d : Slotted S last => S.slots d) (IsProj.id (α := Slotted S last))).congr fun d => funext fun i => ?_
  obtain e | ⟨m, e⟩ := (d i).eq_none_or_eq_some
  · simp [slots, e, Slots.silent]
  · simp only [slots, e, Option.elim_some, Slots.ending_of]
    simp only [Slots.of, both, ite_true]

namespace Parameters
variable (P : Parameters)

/-- The messages of a run, with the dialogues in their slots. -/
abbrev Sent : Type := P.schedule.Past 53 P.last × P.schedule.Offer P.last 53 × Commitment 53 (P.schedule.Coord P.last) ×
  Cosets (P.n P.last) × (Fin P.samples → Sample (P.n P.last)) × Slotted P.strategy P.last × Bool

set_option synthInstance.maxSize 512 in
instance : Bits P.Sent := inferInstance

def spell : P.protocol.Messages ≃ (Fin P.runs → P.Sent) := .refl _

/-- Circuits convert between the two ways of writing a batch. -/
theorem circuit_spell (short : P.last ≤ 127) (few : P.runs ≤ 400) : HasCirc P.spell (400 * 2 ^ 40) ∧ HasCirc P.spell.symm (400 * 2 ^ 40) :=
  have keep {α β γ : Type} {_ : Bits α} {_ : Bits β} {_ : Bits γ} {f : β → γ} {s} (h : HasCirc f s) : HasCirc (fun x : α × β => (x.1, f x.2)) s :=
    (Circuit.pair Circuit.fst (Circuit.after h _ Circuit.snd)).mono (by omega)
  have first {β γ : Type} {_ : Bits β} {_ : Bits γ} {f : β → γ} {s} (h : HasCirc f s) : HasCirc (fun x : β × Bool => (f x.1, x.2)) s :=
    (Circuit.pair (Circuit.after h _ Circuit.fst) Circuit.snd).mono (by omega)
  have there : HasCirc (β := P.Sent) (fun x : P.View => x) _ := keep <| keep <| keep <| keep <| keep <| first (P.strategy.circuit_slots short)
  have back : HasCirc (β := P.View) (fun x : P.Sent => x) _ := keep <| keep <| keep <| keep <| keep <| first (P.strategy.circuit_spoken short)
  ⟨Circuit.table _ ((Fintype.card_fin _).trans_le few) fun i => there.comp_proj (.apply i),
    Circuit.table _ ((Fintype.card_fin _).trans_le few) fun i => back.comp_proj (.apply i)⟩

/-- The number of messages in a batch. -/
def turns : ℕ := 2 * P.last + 5 + 8 * (Slots.endTime P.last + 3) + 1

/-- The message to which a bit belongs. Alice uses the turn after the samples to decode, and says nothing. -/
def turn : Idx P.Sent → ℕ
  | .inl past => P.schedule.turn 53 P.last past
  | .inr (.inl _offer) => 2 * P.last
  | .inr (.inr (.inl _answer)) => 2 * P.last + 1
  | .inr (.inr (.inr (.inl _cosets))) => 2 * P.last + 2
  | .inr (.inr (.inr (.inr (.inl _samples)))) => 2 * P.last + 3
  | .inr (.inr (.inr (.inr (.inr (.inl short))))) => 2 * P.last + 5 + shortTime short
  | .inr (.inr (.inr (.inr (.inr (.inr _kept))))) => 2 * P.last + 5 + 8 * (Slots.endTime P.last + 3)

end Parameters
end EkexMemory
