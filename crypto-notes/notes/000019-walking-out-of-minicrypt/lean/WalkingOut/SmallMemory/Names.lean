import WalkingOut.SmallMemory.Parties

/-!
# Few states need few bits

A party with at most `2 ^ m` states can keep a name of `m` bits in place of its state, however wastefully the state
itself is written. If `2 ^ m` is polynomial, a circuit can afford a table of all the names.
-/

noncomputable section
namespace WalkingOut.InSequence
open Complexity Cryptography
variable {C M S SB SA X Y : Type} [Bits C] [Bits M] [Bits S] [Bits SB] [Bits SA] [Bits X] [Bits Y] {m w T U : ℕ}

/-- A function with few arguments is looked up in a table. -/
theorem hasCirc_of_few [Finite X] [Faithful X] (f : X → Y) (few : Nat.card X ≤ T) (input : len X ≤ T)
    (output : len Y ≤ T) : HasCirc f (3 * T ^ 2) := by
  have := Fintype.ofFinite X
  refine (HasCirc.table f).mono ?_
  calc Fintype.card X * (len X + 2 * len Y)
    _ ≤ T * (T + 2 * T) := by rw [Fintype.card_eq_nat_card]; gcongr
    _ = 3 * T ^ 2 := by ring

/-- So is any function of a name. -/
theorem hasCirc_on_names (f : Str m → Y) (few : 2 ^ m ≤ T) (output : len Y ≤ T) : HasCirc f (3 * T ^ 2) :=
  hasCirc_of_few f (by simpa using few) (by simpa using m.lt_two_pow_self.le.trans few) output

/-- Names of `m` bits for the states, with circuits of size `U` that translate both ways. The first state is named 0. -/
structure Names (start : S) (m U : ℕ) where
  name : S → Str m
  state : Str m → S
  state_name : ∀ s, state (name s) = s
  name_start : name start = 0
  name_size : HasCirc name U
  state_size : HasCirc state U

/-- Give the states distinct names in any way, and shift them so that the first is 0. -/
theorem exists_names [Finite S] [Faithful S] (start : S) (few : Nat.card S ≤ 2 ^ m) (tables : 2 ^ m ≤ T)
    (short : len S ≤ T) : Nonempty (Names start m (3 * T ^ 2)) := by
  have : Nonempty S := ⟨start⟩
  obtain ⟨code, distinct⟩ := exists_code S few
  let name (s : S) : Str m := code s - code start
  exact ⟨name, name.invFun, Function.leftInverse_invFun (sub_left_injective.comp distinct), sub_self _,
    hasCirc_of_few _ (few.trans tables) short (by simpa using m.lt_two_pow_self.le.trans tables),
    hasCirc_on_names _ tables short⟩

/-- A turn can be taken on strings: look up the state, run the circuit of the turn, and look up the new name. -/
theorem Names.exists_turn {start : S} (names : Names start m U) {write : M → Str w} (layout : IsLayout write)
    {turn : M × S × C → M × S} (size : HasCirc turn T) :
    ∃ onStrings : Str w × Str m × C → Str w × Str m, HasCirc onStrings (U + T + U) ∧
      ∀ x s coins, onStrings (write x, names.name s, coins) = (turn (x, s, coins)).map write names.name := by
  have look_up : HasCirc (fun x : M × Str m × C => (x.1, names.state x.2.1, x.2.2)) (0 + (U + 0)) :=
    IsProj.id.fst.hasCirc.prodMk ((names.state_size.comp_proj IsProj.id.snd.fst).prodMk IsProj.id.snd.snd.hasCirc)
  have record : HasCirc (Prod.map write names.name) (0 + U) :=
    (layout.wires.comp IsProj.id.fst).hasCirc.prodMk (names.name_size.comp_proj IsProj.id.snd)
  -- The circuit runs on any string, whether or not that is a message.
  obtain ⟨onStrings, small, computes⟩ :=
    (layout.prodMap .id).exists_circuit (O := noGates) ((record.comp size).comp look_up).with
  refine ⟨onStrings, (hasCircWith_noGates.1 small).mono (by omega), fun x s coins => ?_⟩
  exact (computes (x, names.name s, coins)).trans (by rw [names.state_name])

namespace Parties
variable {P : Parties C M SB SA}

/-- Parties who hold only the names of their states, and send their messages as strings, have the same session. -/
theorem exists_on_strings [Finite C] [Nonempty C] (his : Names P.start.bob m U) (hers : Names P.start.alice m U)
    (size : P.HasCircuits T) : ∃ Q : Parties C (Str (len M)) (Str m) (Str m),
      (Q.start.bob = 0 ∧ Q.start.alice = 0) ∧ Q.HasCircuits (U + T + U) ∧ ∀ n, Implements (Q.run n) (P.run n) 0 := by
  obtain ⟨write, layout⟩ := exists_layout (V := M) le_rfl
  choose bob bob_size bob_eq using fun r => his.exists_turn layout (size.bob r)
  choose alice alice_size alice_eq using fun r => hers.exists_turn layout (size.alice r)
  let written (now : Position M SB SA) : Position (Str (len M)) (Str m) (Str m) :=
    ⟨now.messages.map write write, his.name now.bob, hers.name now.alice⟩
  let Q : Parties C (Str (len M)) (Str m) (Str m) :=
    { start := written P.start, bob, alice, bobKey := P.bobKey ∘ his.state, aliceKey := P.aliceKey ∘ hers.state }
  have follows (ω : ℕ → C) (r : ℕ) : Q.after ω r = written (P.after ω r) := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [after, ih]
      simp [after, next, Q, written, bob_eq, alice_eq]
  refine ⟨Q, ⟨his.name_start, hers.name_start⟩, ⟨bob_size, alice_size⟩, fun n => ?_⟩
  refine ((layout.prodMap layout).entries _).implements (.of_eq (Law.map_congr _ fun ω => ?_) le_rfl)
  simp only [outcome, follows]
  simp [Q, written, Names.state_name]

variable (P) in
/-- Each party has at most `2 ^ m` states. That number, the lengths of messages and states, and the circuits of the
turns are at most `T`. -/
structure Sized (m T : ℕ) : Prop extends P.HasCircuits T where
  few : Nat.card SB ≤ 2 ^ m ∧ Nat.card SA ≤ 2 ^ m
  tables : 2 ^ m ≤ T
  short : len M + len SB + len SA ≤ T

/-- **Efficient parties with `2 ^ m` states can make do with `m` bits.** A turn costs its old circuit and two tables. -/
theorem Sized.exists_forgetful [Finite C] [Nonempty C] [Finite SB] [Faithful SB] [Finite SA] [Faithful SA]
    (h : P.Sized m T) (room : 7 * T ^ 2 ≤ U) (n : ℕ) :
    ∃ P' : Forgetful m C (Str (len M)), P'.messages = 2 * n ∧ P'.Sized U ∧ Implements P'.run (P.run n) 0 := by
  have short := h.short
  have square : T ≤ T ^ 2 := Nat.le_self_pow two_ne_zero T
  obtain ⟨his⟩ := exists_names P.start.bob h.few.1 h.tables (by omega)
  obtain ⟨hers⟩ := exists_names P.start.alice h.few.2 h.tables (by omega)
  obtain ⟨Q, blank, circuits, on_strings⟩ := exists_on_strings his hers h.toHasCircuits
  have key (f : Str m → Bool) : HasCirc f U :=
    (hasCirc_on_names f h.tables (len_bool.trans_le (m.one_le_two_pow.trans h.tables))).mono (by omega)
  refine ⟨Q.toForgetful n, rfl, Q.toForgetful_sized (by simp; omega) (circuits.mono (by omega)) (key _) (key _), ?_⟩
  simpa using (Q.toForgetful_implements blank n).trans (on_strings n)

end Parties
end WalkingOut.InSequence
