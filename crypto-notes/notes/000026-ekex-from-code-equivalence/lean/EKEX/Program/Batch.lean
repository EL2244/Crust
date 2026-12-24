import EKEX.Program.Dialogue
import EKEX.Size.Turns
import EKEX.Run.HonestMoves
import Shared.Complexity.Circuit.Bool

/-! # A batch is a dialogue

We go through the definition of a batch, and check that each move reads only the messages so far and the memory of the party who makes it.
Alice remembers her secrets and the openings that she planted last. Bob remembers his secrets, and at the end a short member of a coset. -/

noncomputable section
namespace EKEX
open Complexity Program
set_option synthInstance.maxSize 8000

theorem Program.ex_two {X : Type} (μ : Law X) (φ : (Fin 2 → X) → ℝ) : (μ.iid (Fin 2)).ex φ = μ.ex fun x => μ.ex fun y => φ ![x, y] := by
  rw [Law.iid, Law.ex_pi_update _ 1, Law.ex_pi_update _ 0]
  refine (Law.ex_congr _ fun z => ?_).trans (Law.ex_const ..)
  exact Law.ex_congr _ fun x => Law.ex_congr _ fun y => congrArg φ (funext fun i => by fin_cases i <;> rfl)

namespace Schedule
variable (S : Schedule) (r : ℕ) {p : ℕ} [Modulus p] {V : ℕ}

def extendPast (m : (S.Past p r × S.Offer r p) × S.Reply r p) : S.Past p (r + 1) := (m.1.1, m.1.2, m.2)

/-- Alice's half of `exchange`. -/
def prepare (alice : AliceScript p S.marked) (planted : S.Coord r → ZMod p) (m : S.Reply r p) : Law (Option (S.Offer (r + 1) p)) :=
  if alice.relays (r + 1) then (S.relay r (alice.value (r + 1)) planted m).bind fun B => (S.bodyOf (r + 1) B.code).map fun β => some (β, B)
  else .pure none

theorem exchange_eq (alice : AliceScript p S.marked) (bob : BobScript p S.marked) (s : S.State r p) : S.exchange r alice bob s =
    (S.reply r bob s.offer.2).bind fun m => (S.prepare r alice s.planted m).map fun o => (S.extendPast r ((s.past, s.offer), m), o) := by
  refine Law.bind_congr _ fun m => ?_
  unfold prepare
  split_ifs <;> simp -implicitDefEqProofs only [Law.bind_map, Law.map_map, Law.map_pure] <;> rfl

/-- Alice's message leaves the earlier ones as they are. -/
theorem past_of_send {D : ℕ} {alice : Fin V → AliceScript p S.marked} {before s} (mem : s ∈ (S.send r D alice before).support) (i) :
    (s i).past = (before i).1 := by
  obtain ⟨body, -, mem⟩ := Law.mem_support_bind.1 mem
  replace mem := Law.mem_support_pi.1 mem i
  split at mem
  · rw [Law.support_pure, Finset.mem_singleton] at mem
    rw [mem]
  · obtain ⟨_, -, mem⟩ := Law.mem_support_bind.1 mem
    obtain ⟨_, -, same⟩ := Law.mem_support_map.1 mem
    rw [← same]

end Schedule

namespace Parameters
open Schedule
variable (P : Parameters)

/-- One party's secrets for a half-batch. -/
abbrev AllSecrets : Type := Fin P.V → Secrets P.last

def secrets : Law (P.AllSecrets × P.AllSecrets) := (uniformOn fun alice : P.AllSecrets => P.AlmostBalanced fun i => (alice i).1).prod (unif _)

/-- The messages up to Alice's in round `r`, then Bob's memory and Alice's. -/
def afterRound (r : ℕ) :
    Law ((Fin P.V → P.schedule.Past 37 r × P.schedule.Offer r 37) × P.AllSecrets × P.AllSecrets × (Fin P.V → P.schedule.Coord r → F)) :=
  P.secrets.bind fun x => (P.schedule.rounds P.degree (fun i => (x.1 i).aliceScript) (fun i => (x.2 i).bobScript) r).map fun s =>
    (fun i => ((s i).past, (s i).offer), x.2, x.1, fun i => (s i).planted)

/-- Alice's message of round `r`, and what she remembers of it. -/
def aliceSends (r : ℕ) (alice : P.AllSecrets) (before : Fin P.V → P.schedule.Past 37 r × Option (P.schedule.Offer r 37)) :
    Law ((Fin P.V → P.schedule.Offer r 37) × P.AllSecrets × (Fin P.V → P.schedule.Coord r → F)) :=
  (P.schedule.send r (P.degree r) (fun i => (alice i).aliceScript) before).map fun s => (fun i => (s i).offer, alice, fun i => (s i).planted)

/-- Bob's test, from his coin, the short member of his own coset, and the samples. -/
def keeps (b : Bool) (own : Fin 6 ⊕ Fin (P.n P.last) → F) (sample : Fin P.samples → Sample (P.n P.last)) : Bool :=
  decide (∑ i, lee ((sample i).decrypt (!b) own / 2) ≤ P.threshold)

/-- The last message says which runs are kept. -/
theorem kept_announced (swap : Bool) : ∃ kept : Fin (P.V * 2) → Idx (P.protocol swap).Messages,
    ∀ B ∈ (P.protocol swap).batch.support, wiresOf B.messages ∘ kept = B.kept := by
  refine ⟨fun k => ⟨k, .inr (.inr (.inr (.inr ())))⟩, fun B mem => ?_⟩
  obtain ⟨half, -, rfl⟩ := Law.mem_support_map.1 mem
  exact funext fun k => F2.toBool_ofBool (half k.modNat k.divNat).1.kept

variable {P} (valid : P.Valid)
include valid

theorem Valid.samples_aliceSends {r : ℕ} (le : r ≤ P.last) : Samples (fun x : _ × _ => P.aliceSends r x.1 x.2) (2 ^ 76 + 2 ^ 70) := by
  have few := valid.few
  have send := (valid.schedule.samples_send (p := 37) le (few.trans (by omega)) (P.degree r)).after _ (Circuit.pair
    (Circuit.table (fun (x : P.AllSecrets × _) i => ((x.1 i).aliceScript.relays r, (x.1 i).aliceScript.value r))
      ((Fintype.card_fin _).trans_le few) fun i => Circuit.after (valid.circuit_alice r) _ (Circuit.entry Circuit.fst i)) Circuit.snd)
  exact ((send.map (f := fun x y => (fun i => (y i).1, x.1, fun i => (y i).2)) (t := 2 ^ 60) (by circuit)).mono (by norm_num)).congr
    fun _ => Eq.symm (Law.map_map ..)

theorem Valid.samples_bobReplies {r : ℕ} (lt : r < P.last) :
    Samples (fun x : Secrets P.last × _ => P.schedule.reply r x.1.bobScript x.2) (23 * 2 ^ 64) :=
  ((valid.schedule.samples_reply lt).after _ (Circuit.pair (Circuit.after (valid.circuit_bob r) _ Circuit.fst) Circuit.snd)).mono (by norm_num)

theorem Valid.samples_prepare {r : ℕ} (lt : r < P.last) :
    Samples (fun x : Secrets P.last × _ × _ => P.schedule.prepare r x.1.aliceScript x.2.1 x.2.2) (9 * 2 ^ 64) := by
  have sized := valid.schedule.2.1 (r + 1) lt
  obtain ⟨_, _, _, _⟩ := sized.bounds
  have := valid.schedule.samples_relay (p := 37) lt
  have scripted : Samples (fun x : (Bool × (Fin P.schedule.marked → F)) × _ × _ =>
      P.schedule.prepare r ⟨fun _ => x.1.1, fun _ => x.1.2⟩ x.2.1 x.2.2) (17 * 2 ^ 63) := by circuit [prepare]
  exact (scripted.after _ (Circuit.pair (Circuit.after (valid.circuit_alice (r + 1)) _ Circuit.fst) Circuit.snd)).mono (by norm_num)

variable (likely : 0.449 ≤ (unif _).pr P.layout.Balanced)
include likely

/-- **The rounds.** -/
theorem Valid.dialogue_rounds {r : ℕ} (le : r ≤ P.last) :
    Dialogue (fun i : Idx (Fin P.V → P.schedule.Past 37 r × P.schedule.Offer r 37) => Sum.elim (P.schedule.turn 37 r) (fun _ => 2 * r) i.2)
      (2 * r + 1) (P.afterRound r) ((r + 1) * (7 * 2 ^ 75)) := by
  have few := valid.few
  induction r with
  | zero =>
    have := valid.samples_aliceSends le
    have start := Dialogue.start (turn := fun i : Idx (Fin P.V → P.schedule.Past 37 0) => P.schedule.turn 37 0 i.2) (fun _ => ())
      ⟨fun i => Empty.elim i.2⟩ (valid.samples_secrets likely) (b := unif P.AllSecrets) (by have : P.last ≤ 127 := valid.schedule.1; circuit)
    refine (start.say_each (K := fun x => P.aliceSends 0 x.2 fun _ => ((), none)) (t := 2 ^ 77) (by circuit)).mono (by norm_num) fun φ => ?_
    simp -implicitDefEqProofs only [afterRound, secrets, Schedule.rounds, aliceSends, Law.ex_bind, Law.ex_map]
    rfl
  | succ r ih =>
    have := valid.samples_aliceSends le
    have := valid.samples_bobReplies le
    have := valid.samples_prepare le
    have : HasCirc (fun m => P.schedule.extendPast (p := 37) r m) 0 :=
      (by circuit : HasCirc (fun m : (P.schedule.Past 37 r × P.schedule.Offer r 37) × P.schedule.Reply r 37 => (m.1.1, m.1.2, m.2)) 0)
    have bob := (ih (by omega)).say_each (t := 7 * 2 ^ 74)
      (K := fun x => (Law.pi fun i => P.schedule.reply r (x.2 i).bobScript (x.1 i).2.2).map (·, x.2)) (by circuit)
    have alice := bob.say_each (t := 7 * 2 ^ 74)
      (K := fun x => (Law.pi fun i => P.schedule.prepare r (x.2.1 i).aliceScript (x.2.2 i) (x.1 i).2).bind fun offer =>
        P.aliceSends (r + 1) x.2.1 fun i => (P.schedule.extendPast r (x.1 i), offer i)) (by circuit)
    refine (alice.recode 0 (fun m i => (P.schedule.extendPast r (m i).1, (m i).2))
      (fun i => Sigma.mk i.1 (Sum.map (Equiv.sumAssoc _ _ _) id i.2)) ?_ ?_).mono (by omega) fun φ => ?_
    · rintro ⟨j, i | i⟩
      exacts [⟨⟨j, .inl ((Equiv.sumAssoc _ _ _).symm i)⟩, by rcases i with _ | _ | _ <;> rfl⟩, ⟨⟨j, .inr i⟩, rfl⟩]
    · rintro ⟨j, ((_ | _) | _) | _⟩ <;> exact ⟨rfl, fun _ => rfl⟩
    simp -implicitDefEqProofs only [afterRound, Schedule.rounds, exchange_eq, aliceSends, Law.pi_bind, Law.pi_map, Law.ex_bind, Law.ex_map]
    iterate 4 refine Law.ex_congr _ fun _ => ?_
    exact Law.ex_congr_support _ fun s mem => by simp only [P.schedule.past_of_send _ mem]

/-- **A half-batch.** The final phase has three more messages. -/
theorem Valid.dialogue_half : Dialogue (fun i : Idx (Fin P.V → P.View) => P.turnInRun i.2) (2 * P.last + 4)
    (P.halfBatch.map fun x => (fun i => (x i).1, fun i => (x i).2.1, fun i => (x i).2.2)) (2 ^ 85) := by
  have few := valid.few
  have := valid.samples
  have : P.last ≤ 127 := valid.schedule.1
  have := valid.samples_cosets
  have := valid.samples_sample
  have : HasCirc (fun x : _ × _ × _ => P.keeps x.1 x.2.1 x.2.2) _ := valid.circuit_test
  have cosets := (valid.dialogue_rounds likely le_rfl).say_each (t := 2 ^ 80)
    (K := fun x => (Law.pi fun i => bobCosets (n := P.n P.last) (x.2 i) (x.1 i).2.2).map fun y => (fun i => (y i).1, fun i => ((x.2 i).1, (y i).2)))
    (by circuit)
  have samples := cosets.say_each (t := 2 ^ 81)
    (K := fun x => (Law.pi fun i => (aliceSample P.ℓ₁ P.ℓ₂ (x.2.1 i) (x.1 i).2).iid (Fin P.samples)).map (·, fun i => (x.2.1 i).1)) (by circuit)
  have kept := samples.say_each (t := 2 ^ 80) (K := fun x => .pure (fun i => P.keeps (x.2 i).1 (x.2 i).2 (x.1 i).2, fun i => (x.2 i).1)) (by circuit)
  let regroup {A B C D E : Type} : (((A ⊕ B) ⊕ C) ⊕ D) ⊕ E ≃ A ⊕ B ⊕ C ⊕ D ⊕ E :=
    ((Equiv.sumAssoc _ _ _).trans (.sumAssoc _ _ _)).trans (.sumAssoc _ _ _)
  refine (kept.recode 0 (fun m i => (((m i).1.1.1.1, (m i).1.1.1.2, (m i).1.1.2, (m i).1.2, (m i).2) : P.View))
    (fun i => Sigma.mk i.1 (regroup i.2)) (fun ⟨j, i⟩ => ⟨⟨j, regroup.symm i⟩, congrArg (Sigma.mk j) (regroup.apply_symm_apply i)⟩) ?_).mono
    (by omega) fun φ => ?_
  · rintro ⟨j, (((_ | _) | _) | _) | _⟩ <;> exact ⟨rfl, fun _ => rfl⟩
  simp -implicitDefEqProofs only [afterRound, secrets, halfBatch, play, finalPhase, keeps, Law.pi_bind, Law.pi_map, Law.ex_bind, Law.ex_map,
    Law.ex_prod, Law.ex_pure]

theorem Valid.turn_lt (swap : Bool) (i) : P.turn swap i < 2 * P.last + 4 + swap.toNat := by
  have early : P.turnInRun i.2 < _ := (valid.dialogue_half likely).past ⟨Fin.divNat i.1, i.2⟩
  cases swap <;> simp only [turn, ite_true, Bool.false_eq_true, ite_false, Bool.toNat_true] <;> omega

/-- **A batch.** Its two halves are played side by side. If the roles are swapped in the second, it starts one turn later. -/
theorem Valid.dialogue_batch (swap : Bool) :
    Dialogue (P.turn swap) (2 * P.last + 6) ((P.protocol swap).batch.map fun B => (B.messages, B.alice, B.bob)) (2 ^ 86) := by
  have half (late : Bool) : Dialogue (fun i : Idx (Fin P.V → P.View) => P.turnInRun i.2 + late.toNat) (2 * P.last + 6)
      (P.halfBatch.map fun x => (fun i => (x i).1, fun i => (if late then (x i).2.swap else (x i).2).1,
        fun i => (if late then (x i).2.swap else (x i).2).2)) (2 ^ 85) := by
    have early := (valid.dialogue_half likely).pass
    cases late
    · exact early.pass.mono le_rfl fun φ => by simp -implicitDefEqProofs only [Law.ex_map]; rfl
    · exact (early.recode 1 id id Function.surjective_id fun _ => ⟨rfl, fun _ => rfl⟩).mono le_rfl fun φ => by
        simp -implicitDefEqProofs only [Law.ex_map]; rfl
  have merge : HasCirc (fun x : (Fin P.V → Bool) × (Fin P.V → Bool) => P.interleave ![x.1, x.2]) 0 := by
    have := valid.few
    circuit [interleave.eq_unfold]
  refine ((((half false).prod (half swap)).remember merge merge).recode 0 (fun m => P.interleave ![m.1, m.2])
    (Sum.elim (fun i : Idx (Fin P.V → P.View) => Sigma.mk (P.run 0 i.1) i.2) fun i : Idx (Fin P.V → P.View) => Sigma.mk (P.run 1 i.1) i.2)
    ?_ ?_).mono (by norm_num) fun φ => ?_
  · rintro ⟨k, j⟩
    obtain ⟨g, i, rfl⟩ : ∃ g i, k = P.run g i := ⟨_, _, (P.run_parts k).symm⟩
    fin_cases g
    exacts [⟨.inl ⟨i, j⟩, rfl⟩, ⟨.inr ⟨i, j⟩, rfl⟩]
  · rintro (⟨i, j⟩ | ⟨i, j⟩) <;>
      exact ⟨by simp only [turn, Sum.elim_inl, Sum.elim_inr, modNat_run]; cases swap <;> rfl, fun _ => congrArg (bit j) (P.interleave_run ..)⟩
  simp -implicitDefEqProofs only [Law.ex_map, Law.ex_prod, ex_two]
  refine Law.ex_congr _ fun x => Law.ex_congr _ fun y =>
    congrArg φ (Prod.ext (funext fun k => ?_) (Prod.ext (funext fun k => ?_) (funext fun k => ?_))) <;>
    dsimp only [interleave] <;> generalize Fin.modNat k = g <;> fin_cases g <;> cases swap <;> rfl

end Parameters
end EKEX
