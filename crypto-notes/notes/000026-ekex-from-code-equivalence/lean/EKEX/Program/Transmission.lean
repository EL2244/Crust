import EKEX.Definitions.Program
import EKEX.Program.Dialogue
import EKEX.Size.Streams
import Shared.Complexity.Circuit.Bool

/-! # A conversation in a short encoding

The short encoding fails on a few rare messages. So the sender reads back each message before sending it. If it would be misunderstood,
both parties send only ones from then on. A spare bit in each message shows that this has happened. -/

noncomputable section
namespace EKEX.Program
open Complexity
variable {Ω C M A K : Type} [Bits C] [Bits M] [Bits A] [Finite K] {turn : Idx M → ℕ} {turns L now s t : ℕ}

/-- An encoding that can be written and read message by message, and that leaves one bit of each message at 0. -/
structure Channel (turn : Idx M → ℕ) (turns L : ℕ) : Type where
  slot : Fin L → Fin turns
  write : (Idx M → Bool) → Fin L → Bool
  read : (Fin L → Bool) → Idx M → Bool
  writes : HasCirc write (2 ^ 86)
  reads : HasCirc read (2 ^ 86)
  write_causal : Causal turn (fun j => slot j) write
  read_causal : Causal (fun j => slot j) turn read
  flag : Fin turns → Fin L
  slot_flag : ∀ t, slot (flag t) = t
  write_flag : ∀ x t, write x (flag t) = false

/-- Spare bits can be added to any encoding. -/
theorem exists_channel (pos : 0 < turns) (ends : ∀ i, turn i < turns) {sent : Fin L → ℕ} {write : (Idx M → Bool) → Fin L → Bool}
    {read : (Fin L → Bool) → Idx M → Bool} (writes : HasCirc write (2 ^ 86)) (inTurn : Causal turn sent write)
    (reads : HasCirc read (2 ^ 86)) (atOnce : Causal sent turn read) :
    ∃ E : Channel turn turns (L + turns), (∀ x, E.read (E.write x) = read (write x)) ∧ ∀ {s}, HasCirc write s → HasCirc E.write s := by
  have padded {s} (h : HasCirc write s) : HasCirc (fun x => Fin.append (write x) fun _ : Fin turns => false) s :=
    (Circuit.after Circuit.append _ (Circuit.pair h (Circuit.const fun _ => false))).mono (by omega)
  refine ⟨{
    slot := Fin.append (fun j => ⟨min (sent j) (turns - 1), by omega⟩) id
    write x := Fin.append (write x) fun _ => false
    read y := read (y ∘ Fin.castAdd turns)
    writes := padded writes
    reads := Circuit.after reads _ (Size.rewire _)
    write_causal x y := Fin.addCases (fun j same => ?_) fun _ _ => by simp only [Fin.append_right]
    read_causal y y' i same := atOnce _ _ i fun j le => same _ (by simp only [Fin.append_left]; omega)
    flag := Fin.natAdd L
    slot_flag _ := Fin.append_right ..
    write_flag _ _ := Fin.append_right .. }, fun x => congrArg read (funext (Fin.append_left (write x) fun _ => false)), padded⟩
  simp only [Fin.append_left] at same ⊢
  exact inTurn x y j fun i le => same i (by have := ends i; omega)

variable {coins : Ω → C} {said : Ω → M}

/-- A party's circuit for turn `t` can be run on whatever it has read. -/
theorem Party.exists_next {memory : Ω → A} (h : Party turn now coins said memory s) (mine : t % 2 = now % 2) :
    ∃ next : C × (Idx M → Bool) → Idx M → Bool, HasCirc next s ∧
      ∀ ω z, (∀ i, turn i < t → z i = wiresOf (said ω) i) → ∀ i, turn i ≤ t → next (coins ω, z) i = wiresOf (said ω) i := by
  obtain ⟨g, circuit, right⟩ := @Size.on_wires _ _ (writtenAs _) _ _ _ (h.speaks t mine)
  let input (y : C × (Idx M → Bool)) := wiresOf (y.1, fun i : {i // turn i < t} => y.2 i)
  have earlier : IsProj fun y : C × (Idx M → Bool) => (y.1, fun i : {i // turn i < t} => y.2 i) := by fun_prop
  have wired : IsProj input := .pi fun i => (earlier.bit i).toBool
  refine ⟨fun y i => if e : turn i = t then g (input y) ⟨⟨i, e⟩, ()⟩ else y.2 i,
    Circuit.recode (Circuit.pair (circuit.comp_proj wired) Circuit.snd) fun ⟨i, _⟩ => ?_, fun ω z same i le => ?_⟩
  · by_cases e : turn i = t
    · exact ⟨.inl ⟨⟨⟨i, e⟩, ()⟩, ()⟩, fun _ => congrArg F2.ofBool (dite_eq_left e)⟩
    · exact ⟨.inr ⟨i, ()⟩, fun _ => congrArg F2.ofBool (dite_eq_right e)⟩
  by_cases e : turn i = t
  · refine (dite_eq_left e).trans (Eq.trans (congrArg (g · _) (funext ?_)) (congrFun (right ω) ⟨⟨i, e⟩, ()⟩))
    rintro (j | ⟨⟨j, before⟩, _⟩)
    exacts [rfl, (F2.toBool_ofBool _).trans (same j before)]
  · exact (dite_eq_right e).trans (same i (by omega))

theorem Party.exists_result {memory : Ω → K → Bool} (h : Party turn now coins said memory s) :
    ∃ result : C × (Idx M → Bool) → K → Bool, HasCirc result s ∧ ∀ ω, result (coins ω, wiresOf (said ω)) = memory ω := by
  obtain ⟨g, circuit, right⟩ := @Size.on_wires _ _ (writtenAs _) _ _ _ h.knows
  have wired : IsProj fun y : C × (Idx M → Bool) => Sum.elim (wiresOf y.1) y.2 :=
    .sumElim (.pi fun i => (IsProj.id.fst.bit i).toBool) IsProj.id.snd
  exact ⟨fun y k => g (Sum.elim (wiresOf y.1) y.2) ⟨k, ()⟩, Circuit.recode (circuit.comp_proj wired) fun j => ⟨⟨⟨j.1, ()⟩, ()⟩, fun _ => rfl⟩,
    fun ω => funext fun k => (congrArg (g · _) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))).trans
      ((congrFun (right ω) ⟨k, ()⟩).trans (F2.toBool_ofBool _))⟩

namespace Channel
variable (E : Channel turn turns L) {x : Idx M → Bool}

/-- The first `t` messages are read back correctly. -/
def Understood (x : Idx M → Bool) (t : ℕ) : Prop := ∀ i, turn i < t → E.read (E.write x) i = x i

open Classical in
/-- What the parties send for the messages `x`. -/
def signal (x : Idx M → Bool) (j : Fin L) : Bool := if E.Understood x (E.slot j + 1) then E.write x j else true

/-- What they have sent before turn `t`. -/
def before (t : ℕ) (x : Idx M → Bool) (j : Fin L) : Bool := (E.slot j).val < t && E.signal x j

variable {E} in
theorem Understood.mono (h : E.Understood x t) (le : s ≤ t) : E.Understood x s := fun i lt => h i (lt.trans_le le)

/-- The spare bits show whether all has gone well. -/
theorem flags_before (le : t ≤ turns) : (∀ k, E.before t x (E.flag k) = false) ↔ E.Understood x t := by
  have flag (k : Fin turns) : E.signal x (E.flag k) = false ↔ E.Understood x (k + 1) := by
    rw [signal, write_flag, slot_flag]
    split_ifs <;> simpa
  simp only [before, slot_flag, Bool.and_eq_false_imp, decide_eq_true_eq, flag]
  exact ⟨fun quiet i lt => quiet ⟨turn i, by omega⟩ lt i (Nat.lt_succ_self _), fun h k lt => h.mono lt⟩

theorem read_before (h : E.Understood x t) (i) (lt : turn i < t) : E.read (E.before t x) i = x i :=
  (E.read_causal _ _ i fun j (le : (E.slot j).val ≤ _) => by
    rw [before, signal, ite_eq_left (h.mono (by omega)), decide_eq_true (by omega), Bool.true_and]).trans (h i lt)

/-- The sender can check its message, though it knows the messages `x` only up to the present one. -/
theorem before_succ (le : t ≤ turns) {x' : Idx M → Bool} (right : E.Understood x t → ∀ i, turn i ≤ t → x' i = x i) (j : Fin L)
    {_ : Decidable ((∀ k, E.before t x (E.flag k) = false) ∧ ∀ i, turn i < t + 1 → E.read (E.write x') i = x' i)} :
    E.before (t + 1) x j = if (E.slot j).val = t then
      (if (∀ k, E.before t x (E.flag k) = false) ∧ ∀ i, turn i < t + 1 → E.read (E.write x') i = x' i then E.write x' j else true)
      else E.before t x j := by
  by_cases now : (E.slot j).val = t
  swap
  · rw [ite_eq_right now, before, before, decide_eq_decide.2 (by omega : (E.slot j).val < t ↔ (E.slot j).val < t + 1)]
  rw [ite_eq_left now]
  conv_lhs => rw [before, signal, now, decide_eq_true t.lt_succ_self, Bool.true_and]
  by_cases understood : E.Understood x t
  · replace right := right understood
    have written (k) (le : (E.slot k).val ≤ t) : E.write x' k = E.write x k := E.write_causal _ _ k fun i early => right i (early.trans le)
    have checked : (∀ i, turn i < t + 1 → E.read (E.write x') i = x' i) ↔ E.Understood x (t + 1) := forall₂_congr fun i lt => by
      rw [right i (by omega), E.read_causal _ (E.write x) i fun k (early : (E.slot k).val ≤ _) => written k (by omega)]
    by_cases fine : E.Understood x (t + 1)
    · rw [ite_eq_left fine, ite_eq_left ⟨(E.flags_before le).2 understood, checked.2 fine⟩, written j now.le]
    · rw [ite_eq_right fine, ite_eq_right fun h => fine (checked.1 h.2)]
  · rw [ite_eq_right fun h : E.Understood x (t + 1) => understood (h.mono t.le_succ), ite_eq_right fun h => understood ((E.flags_before le).1 h.1)]

include E in
theorem turns_le : turns ≤ L := by simpa using Fintype.card_le_of_injective _ (Function.LeftInverse.injective E.slot_flag)

/-- **Sending a message.** The party reads the earlier ones, computes the next, writes it, and reads it back. -/
theorem sends (short : len M ≤ 2 ^ 60) (small : L ≤ 2 ^ 60) {memory : Ω → A} (h : Party turn now coins said memory s)
    (mine : t % 2 = now % 2) (le : t ≤ turns) :
    ComputedFrom (s + 2 ^ 88) (fun ω => (coins ω, E.before t (wiresOf (said ω)))) fun ω => E.before (t + 1) (wiresOf (said ω)) := by
  classical
  obtain ⟨next, circuit, right⟩ := h.exists_next mine
  have check {X : Type} [Fintype X] (size : Fintype.card X ≤ 2 ^ 60) (turn : X → ℕ) :
      HasCirc (fun (v : (((C × (Fin L → Bool)) × (X → Bool)) × (Fin L → Bool)) × (X → Bool)) (j : Fin L) =>
        if (E.slot j).val = t then
          (if (∀ k, v.1.1.1.2 (E.flag k) = false) ∧ ∀ i, turn i < t + 1 → v.2 i = v.1.1.2 i then v.1.2 j else true)
        else v.1.1.1.2 j) (2 ^ 86) := by
    have := E.turns_le.trans small
    refine Circuit.congr (Circuit.share (s := 2 ^ 85) (t := 2 ^ 85)
      (fun v : (((C × (Fin L → Bool)) × (X → Bool)) × (Fin L → Bool)) × (X → Bool) =>
        decide ((∀ k, v.1.1.1.2 (E.flag k) = false) ∧ ∀ i, turn i < t + 1 → v.2 i = v.1.1.2 i))
      (fun v (j : Fin L) => if (E.slot j).val = t then (if v.2 then v.1.1.2 j else true) else v.1.1.1.1.2 j)
      (by circuit) (by circuit)) fun _ => ?_
    simp only [decide_eq_true_eq]
  exact ⟨_, (Circuit.share _ _ (Circuit.after circuit _ (Circuit.pair Circuit.fst (Circuit.after E.reads _ Circuit.snd))) <|
    Circuit.share _ _ (Circuit.after E.writes _ Circuit.snd) <| Circuit.share _ _ (Circuit.after E.reads _ Circuit.snd) <|
      check (card_idx.trans_le short) turn).mono (by omega),
    fun ω => funext fun j => (E.before_succ le (fun understood => right ω _ (E.read_before understood)) j).symm⟩

open Classical in
/-- **The result.** Unless a spare bit is set, the party reads which runs were kept, and computes its own bits. -/
theorem concludes (small : L ≤ 2 ^ 60) {W : ℕ} (few : W ≤ 2 ^ 10) {memory : Ω → Fin W → Bool} (h : Party turn now coins said memory s)
    (kept : Fin W → Idx M) (ends : ∀ i, turn i < turns) :
    ComputedFrom (s + 2 ^ 88) (fun ω => (coins ω, E.before turns (wiresOf (said ω))))
      fun ω => if E.Understood (wiresOf (said ω)) turns then some (wiresOf (said ω) ∘ kept, memory ω) else none := by
  obtain ⟨result, circuit, right⟩ := h.exists_result
  have check {X : Type} [Fintype X] (kept : Fin W → X) : HasCirc (fun v : ((C × (Fin L → Bool)) × (X → Bool)) × (Fin W → Bool) =>
      if ∀ k, v.1.1.2 (E.flag k) = false then some (v.1.2 ∘ kept, v.2) else none) (2 ^ 86) := by
    have := E.turns_le.trans small
    circuit
  refine ⟨_, (Circuit.share _ _ (Circuit.after E.reads _ Circuit.snd) <|
    Circuit.share _ _ (Circuit.after circuit _ (Circuit.pair (Circuit.first Circuit.fst) Circuit.snd)) (check kept)).mono (by omega),
    fun ω => if_ctx_congr (E.flags_before le_rfl) (fun understood => ?_) fun _ => rfl⟩
  dsimp only
  rw [funext fun i => E.read_before understood i (ends i), right]

end Channel
end EKEX.Program
