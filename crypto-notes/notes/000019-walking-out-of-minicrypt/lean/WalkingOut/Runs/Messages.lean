import WalkingOut.Runs.Layouts
import WalkingOut.Runs.MajorityVote
import Shared.Complexity.Circuit.Bool

/-!
# The `2r + 1` messages of a session

A session is defined run by run, which suits the analysis. Here we check that it is what two separate parties get by
carrying out the `N` runs in parallel. Message `2t` holds the requests of round `t`, message `2t + 1` holds the answers,
and message `2r` holds the bits `κ ⊕ s`.
-/

noncomputable section
namespace WalkingOut
open Complexity Cryptography
open scoped Finset
variable {r N : ℕ} {A B I Q R : Type}

/-- What a message says about one run. It has a place for the opening and a request, a place for an answer, and a place
for the last bit. Each message uses one of the three. -/
abbrev Packet (I Q R : Type) : Type := Option (I × Q) × Option R × Bool

/-- What the last message said about run `i`. -/
def lastPacket (sent : List (Fin N → Packet I Q R)) (i : Fin N) : Packet I Q R :=
  sent.getLast?.elim (none, none, false) fun message => message i

/-- The part of the transcript of a run that message `j` carries. -/
def packet (j : ℕ) (v : Transcript r I Q R × Bool) : Packet I Q R :=
  if h : j / 2 < r then
    if Even j then (some (v.1.1, (v.1.2 ⟨j / 2, h⟩).1), none, false) else (none, some (v.1.2 ⟨j / 2, h⟩).2, false)
  else (none, none, v.2)

/-- The transcript of a session, cut into messages. -/
def inMessages (v : Fin N → Transcript r I Q R × Bool) (j : Fin (2 * r + 1)) (i : Fin N) : Packet I Q R :=
  packet j (v i)

theorem packet_even (t : Fin r) (v : Transcript r I Q R × Bool) :
    packet (2 * t) v = (some (v.1.1, (v.1.2 t).1), none, false) := by
  simp [packet]

theorem packet_odd (t : Fin r) (v : Transcript r I Q R × Bool) :
    packet (2 * t + 1) v = (none, some (v.1.2 t).2, false) := by
  simp [packet, show (2 * t.val + 1) / 2 = t by omega]

theorem packet_last (v : Transcript r I Q R × Bool) : packet (2 * r) v = (none, none, v.2) := by
  simp [packet]

open Sum in
/-- Every bit of the transcript is in some message. The four cases are the opening, a request, an answer and the last
bit. -/
theorem isLayout_inMessages [Bits I] [Bits Q] [Bits R] (rounds : 1 ≤ r) :
    IsLayout (inMessages : (Fin N → Transcript r I Q R × Bool) → _) where
  wires := .pi fun j => .pi fun i => by
    unfold inMessages packet
    split_ifs <;> fun_prop
  places
    | ⟨i, inl (inl p)⟩ => ⟨⟨⟨2 * 0, by omega⟩, i, inl (inr (inl p))⟩, fun v =>
      congrArg (bit _) (packet_even ⟨0, rounds⟩ (v i))⟩
    | ⟨i, inl (inr ⟨t, inl p⟩)⟩ => ⟨⟨⟨2 * t, by omega⟩, i, inl (inr (inr p))⟩, fun v =>
      congrArg (bit _) (packet_even t (v i))⟩
    | ⟨i, inl (inr ⟨t, inr p⟩)⟩ => ⟨⟨⟨2 * t + 1, by omega⟩, i, inr (inl (inr p))⟩, fun v =>
      congrArg (bit _) (packet_odd t (v i))⟩
    | ⟨i, inr p⟩ => ⟨⟨.last (2 * r), i, inr (inr p)⟩, fun v => congrArg (bit _) (packet_last (v i))⟩

namespace Conversation
variable (C : Conversation r A B I Q R)

/-- What Bob sends after `t` rounds: a request, or the last bit if the rounds are over. -/
def bobSends (t : ℕ) (κ : Bool) (b : B) (answer : Option R) : Packet I Q R :=
  if h : t < r then (some (C.opening b, C.request ⟨t, h⟩ (b, answer)), none, false)
  else (none, none, κ ^^ C.guess (b, answer))

/-- What Alice sends in round `t`. -/
def aliceSends (t : ℕ) (a : Bool × A) (request : Option (I × Q)) : Packet I Q R :=
  (none, if h : t < r then request.map fun y => C.answer ⟨t, h⟩ (a, y) else none, false)

/-- **The protocol** for `N` runs in parallel. Bob speaks first, so he is the library's party A. -/
def protocol [Finite A] [Nonempty A] [Finite B] [Nonempty B] (N : ℕ) :
    Protocol (Bool × (Fin N → B)) (Fin N → Bool × A) (Fin N → Packet I Q R) F2 where
  secretA := unif _
  secretB := unif _
  messages := 2 * r + 1
  sayA bob sent i := C.bobSends (sent.length / 2) bob.1 (bob.2 i) (lastPacket sent i).2.1
  sayB alice sent i := C.aliceSends (sent.length / 2) (alice i) (lastPacket sent i).1
  keyA bob _ := F2.ofBool bob.1
  keyB alice sent := F2.ofBool (N < 2 * #{i | (lastPacket sent i).2.2 ^^ (alice i).1})

/-! ## Each party sends its part of the transcript -/

section
variable (κ : Bool) (a : Bool × A) (b : B)

/-- Everything that is sent about a run with these coins. -/
abbrev record : Transcript r I Q R × Bool := ((C.play a b).view, κ ^^ (C.play a b).bob)

theorem bobSends_eq {t : ℕ} (le : t ≤ r) :
    C.bobSends t κ b (C.lastAnswer a b t) = packet (2 * t) (C.record κ a b) := by
  obtain lt | rfl := le.lt_or_eq
  · exact (dite_eq_left lt).trans (packet_even ⟨t, lt⟩ (C.record κ a b)).symm
  · exact (dite_eq_right t.lt_irrefl).trans (packet_last (C.record κ a b)).symm

theorem aliceSends_eq (t : Fin r) :
    C.aliceSends t a (packet (2 * t) (C.record κ a b)).1 = packet (2 * t + 1) (C.record κ a b) := by
  rw [packet_even, packet_odd, aliceSends, dite_eq_left t.isLt]
  rfl

theorem bob_hears (t : Fin r) : (packet (2 * t + 1) (C.record κ a b)).2.1 = C.lastAnswer a b (t + 1) := by
  rw [packet_odd, lastAnswer, dite_eq_left t.isLt]
  rfl

end

variable [Finite A] [Nonempty A] [Finite B] [Nonempty B] (bob : Bool × (Fin N → B)) (alice : Fin N → Bool × A)

/-- Message `j` is as it should be, because the one before it was. -/
theorem protocol_message {j : ℕ} (le : j ≤ 2 * r) (i : Fin N) :
    lastPacket ((C.protocol N).history bob alice (j + 1)) i = packet j (C.record bob.1 (alice i) (bob.2 i)) := by
  have turn (j : ℕ) : lastPacket ((C.protocol N).history bob alice (j + 1)) i =
      if j % 2 = 0 then C.bobSends (j / 2) bob.1 (bob.2 i) (lastPacket ((C.protocol N).history bob alice j) i).2.1
      else C.aliceSends (j / 2) (alice i) (lastPacket ((C.protocol N).history bob alice j) i).1 := by
    have length := (C.protocol N).history_length bob alice j
    rw [Protocol.history, lastPacket, List.getLast?_concat, Option.elim, Protocol.next, ite_apply]
    generalize (C.protocol N).history bob alice j = sent at length
    subst length
    rfl
  induction j with
  | zero => exact (turn 0).trans (C.bobSends_eq _ (alice i) _ r.zero_le)
  | succ j ih =>
    rw [turn, ih (by omega)]
    obtain ⟨t, rfl | rfl⟩ := j.even_or_odd'
    · rw [ite_eq_right (by omega), show (2 * t + 1) / 2 = t by omega]
      exact C.aliceSends_eq _ _ _ ⟨t, by omega⟩
    · rw [ite_eq_left (by omega), show (2 * t + 1 + 1) / 2 = t + 1 by omega, C.bob_hears _ _ _ ⟨t, by omega⟩]
      exact C.bobSends_eq _ _ _ (t := t + 1) (by omega)

/-- **The protocol carries out the session.** -/
theorem protocol_implements [Bits I] [Bits Q] [Bits R] (rounds : 1 ≤ r) (N : ℕ) :
    Implements (execution (C.protocol N)) (majorityVote C.run N) 0 := by
  refine (isLayout_inMessages rounds).implements (.of_eq ?_ le_rfl)
  -- For fixed coins, the two have the same messages and the same keys.
  let outcome (κ : Bool) (coins : Fin N → (Bool × A) × B) : Outcome (Fin (2 * r + 1) → Fin N → Packet I Q R) :=
    let o := tally κ fun i => C.play (coins i).1 (coins i).2
    ⟨inMessages o.view, o.alice, o.bob⟩
  have same : execution (C.protocol N) = (unif (Bool × (Fin N → B))).bind fun bob =>
      law fun alice : Fin N → Bool × A => outcome bob.1 fun i => (alice i, bob.2 i) := by
    refine Law.bind_congr _ fun bob => law_congr fun alice => Outcome.ext (funext₂ fun j i => ?_) ?_ ?_
    · simpa [Protocol.history, lastPacket] using! C.protocol_message bob alice (Nat.le_of_lt_succ j.isLt) i
    · refine (F2.toBool_ofBool _).trans (congrArg (fun s => decide (N < 2 * #s)) (Finset.filter_congr fun i _ => ?_))
      rw [show lastPacket ((C.protocol N).transcript bob alice) i = _ from C.protocol_message bob alice le_rfl i,
        packet_last]
      rfl
    · exact F2.toBool_ofBool _
  -- And the coins of all the runs are uniform.
  have coins : (law fun (c : (Fin N → B) × (Fin N → Bool × A)) i => (c.2 i, c.1 i)) = unif _ :=
    law_bijective ((Equiv.prodComm ..).trans (Equiv.arrowProdEquivProdArrow ..).symm).bijective
  rw [same, run, majorityVote_law, ← unif_prod_unif, Law.prod_bind]
  exact Law.bind_congr _ fun κ => (law_prod _).symm.trans (law_comp coins (outcome κ))

end Conversation
end WalkingOut
