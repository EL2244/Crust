import SmallMemory.Definitions.Parties
import SmallMemory.Parties.Dialogues
import SmallMemory.Parties.HashTime
import Shared.Probability.Part

/-!
# A streaming protocol that plays a dialogue

A round becomes `k + 1` steps. In the first `k` the wire is silent and each party makes its queries, and in the last one the
word is sent. A party's memory holds the number of the round, the player's memory, and the answers that it has had in this round.
-/

noncomputable section
namespace SmallMemory.Parties
open Complexity Cryptography
variable {n c k m : ℕ} {W S A B : Type} [Zero W]

/-- What it takes to run a player in `m` bits, with a clock of `c` bits and `k` queries in a round. -/
structure Hardware (P : Player n W S) (c k m : ℕ) where
  thinking : Stepwise (fun H (x : Str c × S) => P.think H (num x.1) x.2) k
  memory : Storage (fun x : (Str c × S) × List (Output n) => x.2.length ≤ k) ((bin c 0, P.start), []) m
  coins_le : P.coins ≤ m

/-- A way to put the words on the wire. -/
abbrev Wire (W : Type) [Zero W] (m : ℕ) := Storage (fun _ : W => True) 0 m

namespace Hardware
variable {P : Player n W S} (M : Hardware P c k m) (wire : Wire W m)

def party : Party (Input n) (Output n) m where
  say memory :=
    let x := M.memory.read memory
    if x.2.length < k then 0 else wire.write (P.say (num x.1.1) x.1.2 (M.thinking.result x))
  ask memory := M.thinking.ask (M.memory.read memory)
  update p :=
    let x := M.memory.read p.1
    let heard := P.hear (num x.1.1) x.1.2 (M.thinking.result x) (wire.read p.2.1) fun i => p.2.2.2 (i.castLE M.coins_le)
    M.memory.write (if x.2.length < k then (x.1, x.2 ++ [p.2.2.1]) else ((bin c (num x.1.1 + 1), heard), []))
  key memory := M.thinking.result (M.memory.read memory)

variable (H : Hash n) (r : ℕ) (s : S)

/-- The party's memory after `j` steps of round `r`, when the player's memory is `s`. -/
def holds (j : ℕ) : Str m := M.memory.write ((bin c r, s), answers (fun l => M.thinking.ask ((bin c r, s), l)) H j)

omit [Zero W] in
theorem read_holds {j : ℕ} (le : j ≤ k) :
    M.memory.read (M.holds H r s j) = ((bin c r, s), answers (fun l => M.thinking.ask ((bin c r, s), l)) H j) :=
  M.memory.read_write _ (by simpa)

theorem say_of_lt {j : ℕ} (lt : j < k) : (M.party wire).say (M.holds H r s j) = 0 := by
  simp [party, M.read_holds H r s lt.le, lt]

theorem update_of_lt {j : ℕ} (lt : j < k) (word coins : Str m) :
    (M.party wire).update (M.holds H r s j, word, H ((M.party wire).ask (M.holds H r s j)), coins) = M.holds H r s (j + 1) := by
  simp only [party, M.read_holds H r s lt.le, length_answers, ite_eq_left lt]
  rfl

variable {r} (hr : r < 2 ^ c)
include hr

theorem key_last : (M.party wire).key (M.holds H r s k) = P.think H r s := by
  simp only [party, M.read_holds H r s le_rfl, M.thinking.result_eq, num_bin hr]

theorem say_last : (M.party wire).say (M.holds H r s k) = wire.write (P.say r s (P.think H r s)) := by
  simp [party, M.read_holds H r s le_rfl, M.thinking.result_eq, num_bin hr]

theorem update_last (w : W) (y : Output n) (coins : Str m) :
    (M.party wire).update (M.holds H r s k, wire.write w, y, coins) =
      M.holds H (r + 1) (P.hear r s (P.think H r s) w fun i => coins (i.castLE M.coins_le)) 0 := by
  simp only [party, M.read_holds H r s le_rfl, M.thinking.result_eq, num_bin hr, wire.read_write w trivial, length_answers,
    lt_irrefl, ite_false]
  rfl

end Hardware

/-- A word, after `k` steps of silence. -/
def spoken (wire : Wire W m) (k : ℕ) (w : W) : List (Str m) := List.replicate k 0 ++ [wire.write w]

theorem flatMap_spoken_injective (wire : Wire W m) : Function.Injective (List.flatMap (spoken wire k)) := by
  intro l l' same
  induction l generalizing l' with
  | nil => cases l' <;> simp_all [spoken]
  | cons w l ih =>
    cases l' with
    | nil => simp [spoken] at same
    | cons w' l' =>
      obtain ⟨head, tail⟩ := List.append_inj same (by simp [spoken])
      have : wire.write w = wire.write w' := by simpa [spoken] using head
      rw [ih tail, ← wire.read_write w trivial, this, wire.read_write w' trivial]

namespace Dialogue
variable (D : Dialogue n W A B) (alice : Hardware D.alice c k m) (bob : Hardware D.bob c k m) (wire : Wire W m)

theorem last_step_div (r : ℕ) : (r * (k + 1) + k) / (k + 1) = r := by
  rw [mul_comm, Nat.mul_add_div k.succ_pos, Nat.div_eq_of_lt k.lt_succ_self, add_zero]

/-- The last `k` steps are for working out the keys. -/
@[reducible] def streaming : StreamingProtocol (Input n) (Output n) where
  memory := m
  alice := alice.party wire
  bob := bob.party wire
  steps := D.rounds * (k + 1) + k
  aliceSpeaks t := D.aliceSpeaks (t / (k + 1))

theorem messages_streaming : (D.streaming alice bob wire).messages ≤ 1 + changes D.aliceSpeaks D.rounds := by
  refine Nat.add_le_add_left ((Nat.count_monotone _ (Nat.sub_le _ 1)).trans_eq ?_) 1
  exact (changes_div D.aliceSpeaks _ _).trans (congrArg _ (last_step_div _))

/-- After `j` steps of round `r`, the protocol is where the dialogue is. -/
def InStep (H : Hash n) (r j : ℕ) : Prop :=
  (D.streaming alice bob wire).after H (r * (k + 1) + j) = law fun coins : D.Coins =>
    (alice.holds H r (D.state H coins r).1 j, bob.holds H r (D.state H coins r).2 j,
      (D.said H coins r).flatMap (spoken wire k) ++ List.replicate j 0)

variable {D alice bob wire} {H : Hash n} {r j : ℕ}

theorem InStep.think (h : D.InStep alice bob wire H r 0) (le : j ≤ k) : D.InStep alice bob wire H r j := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [InStep, ← add_assoc, StreamingProtocol.after, ih (by omega)]
    ext φ
    simp [Hardware.say_of_lt _ _ _ _ _ le, Hardware.update_of_lt _ _ _ _ _ le, List.replicate_succ']

theorem InStep.speak (h : D.InStep alice bob wire H r k) (lt : r < D.rounds) (clock : D.rounds < 2 ^ c) :
    D.InStep alice bob wire H (r + 1) 0 := by
  have hr := lt.trans clock
  rw [InStep, show (r + 1) * (k + 1) + 0 = r * (k + 1) + k + 1 by ring, StreamingProtocol.after, h]
  ext φ
  -- The coins of this round may as well be tossed now.
  rw [ex_law, ← ex_unif_comp (law_update (⟨r, lt⟩ : Fin D.rounds)), ex_unif_pair]
  simp only [Law.bind_eq, Law.pure_eq, Law.ex_bind, ex_law, Law.ex_pure]
  refine Law.ex_congr _ fun coins => ?_
  rw [ex_unif_pair, ← ex_unif_comp (law_restrict (Fin.castLE_injective alice.coins_le))]
  refine Law.ex_congr _ fun x => ?_
  rw [← ex_unif_comp (law_restrict (Fin.castLE_injective bob.coins_le))]
  refine Law.ex_congr _ fun y => congrArg φ ?_
  have said_succ (coins) : D.said H coins (r + 1) = D.said H coins r ++ [D.speak H r (D.state H coins r)] := by
    simp [said, List.range_succ]
  simp only [Hardware.say_last _ _ _ _ hr, ← apply_ite wire.write, Hardware.update_last _ _ _ _ hr, said_succ, state, dite_eq_left lt,
    D.state_update H coins (i := ⟨r, lt⟩) le_rfl, D.said_update H coins ⟨r, lt⟩]
  simp [next, Dialogue.speak, spoken, last_step_div]

variable (D alice bob wire) in
/-- **The protocol has exactly the outcomes of the dialogue.** -/
theorem carriesOut_streaming (clock : D.rounds < 2 ^ c) : (D.streaming alice bob wire).CarriesOut D.run := by
  refine ⟨fun said => said.flatMap (spoken wire k) ++ List.replicate k 0,
    fun _ _ same => flatMap_spoken_injective wire (List.append_cancel_right same), fun H => ?_⟩
  have inStep (r) (le : r ≤ D.rounds) : D.InStep alice bob wire H r 0 := by
    induction r with
    | zero =>
      simp only [InStep, zero_mul, state, Hardware.holds, answers, alice.memory.write_blank, bob.memory.write_blank]
      exact (law_const _).symm
    | succ r ih => exact ((ih (by omega)).think le_rfl).speak le clock
  rw [StreamingProtocol.run, (inStep _ le_rfl).think le_rfl]
  simp only [law_map, run, outcome, Hardware.key_last _ _ _ _ clock]

end Dialogue
end SmallMemory.Parties
