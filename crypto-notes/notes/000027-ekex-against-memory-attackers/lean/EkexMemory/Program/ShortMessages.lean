import EkexMemory.Program.OneDialogue
import EkexMemory.Program.Conversation

/-! # What each party does in the eight dialogues

A party reads the endings so far off the slots, finds the next topic in the strategy, and makes its moves. -/

noncomputable section
namespace EkexMemory
open Complexity EKEX EKEX.Program
open Slots (time time_lt endTime silent upTo)
set_option synthInstance.maxSize 4000
variable {last : ℕ}

/-- Alice's secrets, the vector that she has decoded, and her coins. -/
abbrev AliceMemory (last : ℕ) : Type := AliceSecrets last × (Fin 4 → 𝔽) × (Fin 8 → AliceCoins)

/-- Bob's secrets, his coins for asking, and his first numbers. -/
abbrev BobMemory (last : ℕ) : Type := BobSecrets last × (Fin 8 → Dice) × (Fin 8 → 𝔽)

/-- The slots of all dialogues that are filled before the time `t`. -/
def heard (t : ℕ) (x : Fin 8 → Slots last) (i : Fin 8) : Slots last := (x i).upTo (t - i.val * (endTime last + 3))

theorem from_heard (t : ℕ) : From (part (shortTime (last := last) · < t)) (heard t) 0 := by
  refine ((From.wires (.refl _)).pair ((From.wires (.refl _)).apply (Circuit.const (silent : Slots last)))).rewire id (.refl _) ?_
  rintro ⟨i, j⟩
  have masked (t) (x : Slots last) : bit j (x.upTo t) = if time j < t then bit j x else bit j (silent : Slots last) := by
    rcases j with (j | j) | ⟨_, _, j⟩ | j | j | j <;> exact apply_ite (bit j) _ _ _
  by_cases early : time j < t - i.val * (endTime last + 3)
  · exact ⟨.inl ⟨⟨⟨i, j⟩, Nat.add_lt_of_lt_sub' early⟩, ()⟩, fun _ => (masked ..).trans (ite_eq_left early)⟩
  · exact ⟨.inr j, fun _ => (masked ..).trans (ite_eq_right early)⟩

/-- During dialogue `i`, all earlier ones have been heard to their end. -/
theorem ending_heard (x : Fin 8 → Slots last) {i k : Fin 8} (j : Idx (Slots last)) (lt : k < i) :
    (heard (shortTime ⟨i, j⟩) x k).ending = (x k).ending := by
  have := Nat.mul_le_mul_right (endTime last + 3) (show k.val + 1 ≤ i.val from lt)
  rw [Nat.succ_mul] at this
  have ended : endTime last + 2 < shortTime (last := last) ⟨i, j⟩ - k.val * (endTime last + 3) := by dsimp only [shortTime]; omega
  simp only [heard, upTo, Slots.ending, ite_eq_left ended, ite_eq_left (Nat.lt_of_succ_lt ended), ite_eq_left (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt ended))]

theorem shortTime_lt (j : Idx (Fin 8 → Slots last)) : shortTime j < 8 * (endTime last + 3) := by
  have := time_lt j.2
  have := Nat.mul_le_mul_right (endTime last + 3) (Nat.le_of_lt_succ j.1.2)
  rw [shortTime]; omega

namespace Strategy
variable (S : Strategy 8)

/-- The dialogues, as a function of both memories. -/
def spoken (m : BobMemory last × AliceMemory last) : Spoken last :=
  S.walk .nothing m.1.2.1 fun i => held last (form (last + 1) i) m.2.1.bit (m.2.1.knows m.2.2.1 i) (m.1.1.knows i) (m.1.2.2 i, m.2.2.2 i)

def aliceProgram (m : AliceMemory last) (x : Fin 8 → Slots last) (i : Fin 8) : Slots last :=
  (S.topics (fun k => (x k).ending) i).elim silent fun Q => aliceMoves (form (last + 1) i) m.1.bit (m.1.knows m.2.1 i) (m.2.2 i) Q (x i)

def bobProgram (m : BobMemory last) (x : Fin 8 → Slots last) (i : Fin 8) : Slots last :=
  (S.topics (fun k => (x k).ending) i).elim silent fun Q =>
    bobMoves (form (last + 1) i) (m.1.knows i) (m.2.2 i) Q (S.asks .nothing m.2.1 (fun k => (x k).ending) i) (x i)

def bobDecides (m : BobMemory last) (x : Fin 8 → Slots last) : Law (Option Bool) :=
  S.decision (1 / Fintype.card 𝔽) .initial .nothing (S.asks .nothing m.2.1 fun k => (x k).ending) fun k => (x k).ending

theorem slots_spoken (m : BobMemory last × AliceMemory last) (i : Fin 8) : S.slots (S.spoken m) i =
    (S.topics (endings (S.spoken m)) i).elim silent fun Q => .of (form (last + 1) i) Q.v
      (held last (form (last + 1) i) m.2.1.bit (m.2.1.knows m.2.2.1 i) (m.1.1.knows i) (m.1.2.2 i, m.2.2.2 i) Q
        (S.asks .nothing m.1.2.1 (endings (S.spoken m)) i)) := by
  rw [slots, show S.spoken m i = (S.topics (endings (S.spoken m)) i).map _ from S.walk_apply ..]
  cases S.topics _ i <;> rfl

theorem ending_slots (m : BobMemory last × AliceMemory last) (i : Fin 8) : (S.slots (S.spoken m) i).ending = endings (S.spoken m) i := by
  rw [slots, endings, show S.spoken m i = (S.topics (endings (S.spoken m)) i).map _ from S.walk_apply ..]
  cases S.topics _ i
  exacts [rfl, Slots.ending_of ..]

/-- **The two programs make the dialogues.** -/
theorem programs_eq (m : BobMemory last × AliceMemory last) (j : Idx (Fin 8 → Slots last)) :
    letI x := S.slots (S.spoken m)
    if shortTime j % 2 = 0 then bit j x = bit j (S.bobProgram m.1 (heard (shortTime j) x))
    else bit j x = bit j (S.aliceProgram m.2 (heard (shortTime j) x)) := by
  obtain ⟨i, j⟩ := j
  obtain ⟨topic, asking⟩ := S.along_congr (i := i) fun k lt => (ending_heard (S.slots (S.spoken m)) j lt).trans (S.ending_slots m k)
  have parity : shortTime (last := last) ⟨i, j⟩ % 2 = time j % 2 := by
    rw [shortTime, show endTime last + 3 = 2 * ((last + 3) / 2 + 2) by rw [endTime]; omega, Nat.mul_left_comm]
    exact Nat.mul_add_mod ..
  have now (x : Fin 8 → Slots last) : heard (shortTime (last := last) ⟨i, j⟩) x i = (x i).upTo (time j) :=
    congrArg (upTo · _) (Nat.add_sub_cancel_left ..)
  have entry (x : Fin 8 → Slots last) : bit (show Idx (Fin 8 → Slots last) from ⟨i, j⟩) x = bit j (x i) := rfl
  simp only [entry, parity, aliceProgram, bobProgram, topic, asking, now, slots_spoken]
  cases S.topics _ i
  · simp
  · exact moves_eq _ _ _ _ (form_time last i).2 (m.1.2.2 i, m.2.2.2 i) _ _ j

/-- With fresh coins, this is the law of the short messages. -/
theorem shortMessages_eq_spoken (few : last ≤ 127) (alice : AliceSecrets last) (bob : BobSecrets last) (decoded) :
    ((shortMessages S (last + 1) alice.bit (alice.knows decoded) bob.knows).map fun r => (inSlots last r.1, r.2)) =
      (Law.pi fun _ => dice).bind fun u => (Law.pi fun _ => unif 𝔽).bind fun first =>
        (Law.pi fun i => AliceCoins.draw (form (last + 1) i)).bind fun c =>
          (S.bobDecides (bob, u, first) (S.slots (S.spoken ((bob, u, first), alice, decoded, c)))).map
            (S.spoken ((bob, u, first), alice, decoded, c), ·) := by
  refine (S.play_map _ (fun _ (d : Bool × List 𝔽) => (d.1, fun k : Fin (last + 3) => d.2.getD k 0)) _ _).symm.trans ?_
  have each (i) := dialogue_eq_held last (form (last + 1) i) alice.bit (alice.knows decoded i) (bob.knows i) (by have := form_time last i; omega)
  simp only [each, bobDecides, ending_slots]
  rw [play_eq_walk, Law.pi_prod]
  rfl

theorem bob_speaks (few : last ≤ 127) : Speaks (shortTime (last := last)) 0 Prod.fst (fun m => S.slots (S.spoken m)) (2 ^ 78) := by
  refine .of_program from_heard (program := fun x => S.bobProgram x.1 x.2) ?_ fun m j even => (ite_eq_left even).mp (S.programs_eq m j)
  have := circuit_bobMoves few
  have := Slots.circuit_ending (last := last)
  have := S.circuit_topics
  have := S.circuit_asks .nothing
  circuit [bobProgram.eq_unfold]

theorem alice_speaks (few : last ≤ 127) : Speaks (shortTime (last := last)) 1 Prod.snd (fun m => S.slots (S.spoken m)) (2 ^ 78) := by
  refine .of_program from_heard (program := fun x => S.aliceProgram x.1 x.2) ?_ fun m j odd => (ite_eq_right (by omega)).mp (S.programs_eq m j)
  have := circuit_aliceMoves few
  have := Slots.circuit_ending (last := last)
  have := S.circuit_topics
  circuit [aliceProgram.eq_unfold]

theorem samples_bobDecides (few : last ≤ 127) : Samples (fun x : BobMemory last × Slotted S last => S.bobDecides x.1 (S.slots x.2)) (2 ^ 62) := by
  have := Slots.circuit_ending (last := last)
  have := S.circuit_asks .nothing
  have := S.samples_decision (1 / Fintype.card 𝔽) .initial .nothing
  have decides : Samples (fun x : BobMemory last × _ => S.bobDecides x.1 x.2) (2 ^ 61) := by circuit [bobDecides]
  exact (decides.after (fun x : BobMemory last × Slotted S last => (x.1, S.slots x.2))
    (Circuit.recode Circuit.input fun j => ⟨j, fun _ => by cases j <;> rfl⟩)).mono (by norm_num)

end Strategy
end EkexMemory
