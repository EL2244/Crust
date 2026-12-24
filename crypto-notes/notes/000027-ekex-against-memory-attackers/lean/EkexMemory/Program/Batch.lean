import EkexMemory.Program.ShortMessages
import EKEX.Program.Batch

/-! # Two parties can play a batch

We go through the definition of a batch, and check that each move reads only the messages so far and the memory of the party who makes it. -/

noncomputable section
namespace EkexMemory.Parameters
open Complexity EKEX EKEX.Program Schedule
set_option synthInstance.maxSize 8000
variable (P : Parameters)

def secrets : Law ((Fin P.runs → AliceSecrets P.last) × (Fin P.runs → BobSecrets P.last)) :=
  ((uniformOn P.AlmostBalanced).bind fun a => Law.pi fun i => AliceSecrets.draw P.last (a i)).prod (unif _)

/-- The messages up to Alice's in round `r`, then Bob's secrets, and then hers with the openings that she has planted. -/
def afterRound (r : ℕ) : Law ((Fin P.runs → P.schedule.Past 53 r × P.schedule.Offer r 53) × (Fin P.runs → BobSecrets P.last) ×
    (Fin P.runs → AliceSecrets P.last) × (Fin P.runs → P.schedule.Coord r → 𝔽)) :=
  P.secrets.bind fun x => (P.schedule.rounds P.degree (fun i => (x.1 i).script) (fun i => (x.2 i).script) r).map fun s =>
    (fun i => ((s i).past, (s i).offer), x.2, x.1, fun i => (s i).planted)

/-- Alice's message of round `r`, and what she remembers of it. -/
def aliceOffers (r : ℕ) (alice : Fin P.runs → AliceSecrets P.last) (before : Fin P.runs → P.schedule.Past 53 r × Option (P.schedule.Offer r 53)) :
    Law ((Fin P.runs → P.schedule.Offer r 53) × (Fin P.runs → AliceSecrets P.last) × (Fin P.runs → P.schedule.Coord r → 𝔽)) :=
  (P.schedule.send r (P.degree r) (fun i => (alice i).script) before).map fun s => (fun i => (s i).offer, alice, fun i => (s i).planted)

/-- The last message says which runs are kept. -/
theorem kept_announced : ∃ kept : Fin P.runs → Idx (Fin P.runs → P.Sent),
    ∀ B ∈ P.protocol.batch.support, wiresOf (P.spell B.messages) ∘ kept = B.kept := by
  refine ⟨fun k => ⟨k, .inr (.inr (.inr (.inr (.inr (.inr ())))))⟩, fun B mem => funext fun k => ?_⟩
  iterate 4 replace mem := (Law.mem_support_bind.1 mem).imp fun _ => And.right; obtain ⟨_, mem⟩ := mem
  obtain ⟨final, each, rfl⟩ := Law.mem_support_map.1 mem
  replace mem := Law.mem_support_pi.1 each k
  iterate 3 replace mem := (Law.mem_support_bind.1 mem).imp fun _ => And.right; obtain ⟨_, mem⟩ := mem
  obtain ⟨_, -, same⟩ := Law.mem_support_map.1 mem
  exact (F2.toBool_ofBool (final k).1.2.2.2.2).trans (by simp only [← same])

variable {P} (valid : P.Valid)
include valid

theorem Valid.samples_aliceOffers {r : ℕ} (le : r ≤ P.last) : Samples (fun x : _ × _ => P.aliceOffers r x.1 x.2) (2 ^ 77) := by
  have few := valid.few
  have send := (valid.schedule.samples_send (p := 53) le few (P.degree r)).after _ (Circuit.pair
    (Circuit.table (fun (x : (Fin P.runs → AliceSecrets P.last) × _) i => ((x.1 i).script.relays r, (x.1 i).script.value r))
      ((Fintype.card_fin _).trans_le few) fun i =>
        Circuit.after (circuit_aliceScript (last := P.last) valid.schedule.1 r) _ (Circuit.entry Circuit.fst i)) Circuit.snd)
  exact ((send.map (f := fun x y => (fun i => (y i).1, x.1, fun i => (y i).2)) (t := 2 ^ 60) (by circuit)).mono (by norm_num)).congr
    fun _ => Eq.symm (Law.map_map ..)

theorem Valid.samples_reply {r : ℕ} (lt : r < P.last) :
    Samples (fun x : BobSecrets P.last × _ => P.schedule.reply r x.1.script x.2) (2 ^ 70) := by
  have cue := circuit_bobScript (last := P.last) valid.schedule.1 r
  generalize BobSecrets.script (last := P.last) = script at cue ⊢
  exact ((valid.schedule.samples_reply lt).after _ (Circuit.pair (Circuit.after cue _ Circuit.fst) Circuit.snd)).mono (by norm_num)

theorem Valid.samples_prepare {r : ℕ} (lt : r < P.last) :
    Samples (fun x : AliceSecrets P.last × _ × _ => P.schedule.prepare r x.1.script x.2.1 x.2.2) (2 ^ 70) := by
  have sized := valid.schedule.2.1 (r + 1) lt
  obtain ⟨_, _, _, _⟩ := sized.bounds
  have := valid.schedule.samples_relay (p := 53) lt
  have scripted : Samples (fun x : (Bool × (Fin P.schedule.marked → 𝔽)) × _ × _ =>
      P.schedule.prepare r ⟨fun _ => x.1.1, fun _ => x.1.2⟩ x.2.1 x.2.2) (2 ^ 69) := by circuit [prepare]
  exact (scripted.after _ (Circuit.pair (Circuit.after (circuit_aliceScript (last := P.last) valid.schedule.1 (r + 1)) _ Circuit.fst)
    Circuit.snd)).mono (by norm_num)

/-- The final phase, with the coins of the dialogues drawn in advance. -/
theorem Valid.finalPhase_eq_spoken (alice bob B) : P.finalPhase alice bob B =
    (lastAnswer bob B).bind fun answer => (aliceCosets alice answer).bind fun y =>
    ((bobSample P.ℓ₁ P.ℓ₂ bob y.1).iid (Fin P.samples)).bind fun sample =>
    (Law.pi fun _ => dice).bind fun u => (Law.pi fun _ => unif 𝔽).bind fun first =>
    (Law.pi fun i => AliceCoins.draw (form (P.last + 1) i)).bind fun c =>
      letI said := P.strategy.spoken ((bob, u, first), alice, EkexMemory.decode fun i => (sample i).decrypt alice.bit y.2, c)
      (P.strategy.bobDecides (bob, u, first) (P.strategy.slots said)).map fun b => ((answer, y.1, sample, said, b.isSome), b) :=
  Law.bind_congr _ fun answer => Law.bind_congr _ fun y => Law.bind_congr _ fun sample =>
    congrArg (Law.map · fun r : Spoken P.last × Option Bool => ((answer, y.1, sample, r.1, r.2.isSome), r.2))
      (P.strategy.shortMessages_eq_spoken (last := P.last) valid.schedule.1 alice bob _)

variable (likely : 1 / 2 ≤ (unif _).pr P.AlmostBalanced)
include likely

/-- **The rounds.** -/
theorem Valid.play_rounds {r : ℕ} (le : r ≤ P.last) : Program.Dialogue
    (fun i : Idx (Fin P.runs → P.schedule.Past 53 r × P.schedule.Offer r 53) => Sum.elim (P.schedule.turn 53 r) (fun _ => 2 * r) i.2)
    (2 * r + 1) (P.afterRound r) ((r + 1) * 2 ^ 84) := by
  have few := valid.few
  have : P.last ≤ 127 := valid.schedule.1
  induction r with
  | zero =>
    have := valid.samples_aliceOffers le
    have start := Program.Dialogue.start (turn := fun i : Idx (Fin P.runs → P.schedule.Past 53 0) => P.schedule.turn 53 0 i.2) (fun _ => ())
      ⟨fun i => Empty.elim i.2⟩ (valid.samples_aliceSecrets likely) (b := unif (Fin P.runs → BobSecrets P.last)) (by circuit)
    refine (start.say_each (K := fun x => P.aliceOffers 0 x.2 fun _ => ((), none)) (t := 2 ^ 80) (by circuit)).mono (by norm_num) fun φ => ?_
    simp -implicitDefEqProofs only [afterRound, secrets, Schedule.rounds, aliceOffers, Law.ex_bind, Law.ex_map]
    rfl
  | succ r ih =>
    have := valid.samples_aliceOffers le
    have := valid.samples_reply le
    have := valid.samples_prepare le
    have : HasCirc (fun m => P.schedule.extendPast (p := 53) r m) 0 :=
      (by circuit : HasCirc (fun m : (P.schedule.Past 53 r × P.schedule.Offer r 53) × P.schedule.Reply r 53 => (m.1.1, m.1.2, m.2)) 0)
    have bob := (ih (by omega)).say_each (t := 2 ^ 80)
      (K := fun x => (Law.pi fun i => P.schedule.reply r (x.2 i).script (x.1 i).2.2).map (·, x.2)) (by circuit)
    have alice := bob.say_each (t := 2 ^ 80)
      (K := fun x => (Law.pi fun i => P.schedule.prepare r (x.2.1 i).script (x.2.2 i) (x.1 i).2).bind fun offer =>
        P.aliceOffers (r + 1) x.2.1 fun i => (P.schedule.extendPast r (x.1 i), offer i)) (by circuit)
    refine (alice.recode 0 (fun m i => (P.schedule.extendPast r (m i).1, (m i).2))
      (fun i => Sigma.mk i.1 (Sum.map (Equiv.sumAssoc _ _ _) id i.2)) ?_ ?_).mono (by omega) fun φ => ?_
    · rintro ⟨j, i | i⟩
      exacts [⟨⟨j, .inl ((Equiv.sumAssoc _ _ _).symm i)⟩, by rcases i with _ | _ | _ <;> rfl⟩, ⟨⟨j, .inr i⟩, rfl⟩]
    · rintro ⟨j, ((_ | _) | _) | _⟩ <;> exact ⟨rfl, fun _ => rfl⟩
    simp -implicitDefEqProofs only [afterRound, Schedule.rounds, Schedule.exchange_eq, aliceOffers, Law.pi_bind, Law.pi_map, Law.ex_bind, Law.ex_map]
    iterate 4 refine Law.ex_congr _ fun _ => ?_
    exact Law.ex_congr_support _ fun s mem => by simp only [P.schedule.past_of_send _ mem]

/-- **A batch.** After the rounds come three long messages, Alice's decoding, the dialogues, and Bob's decisions. -/
theorem Valid.play_batch : Program.Dialogue (fun i : Idx (Fin P.runs → P.Sent) => P.turn i.2) P.turns
    (P.protocol.batch.map fun B => (P.spell B.messages, B.alice, B.bob)) (2 ^ 93) := by
  have few := valid.few
  have := valid.samples
  have short : P.last ≤ 127 := valid.schedule.1
  have answer := (valid.play_rounds likely le_rfl).say_each (t := 2 ^ 86)
    (K := fun x => (Law.pi fun i => lastAnswer (n := P.n P.last) (x.2 i) (x.1 i).2.2).map (·, x.2)) (by have := valid.samples_lastAnswer; circuit)
  have cosets := answer.say_each (t := 2 ^ 86)
    (K := fun x => (Law.pi fun i => aliceCosets (x.2.1 i) (x.1 i).2).map fun y => (fun i => (y i).1, fun i => (x.2.1 i, (y i).2)))
    (by have := valid.samples_cosets; circuit)
  have samples := cosets.say_each (t := 2 ^ 86)
    (K := fun x => (Law.pi fun i => (bobSample P.ℓ₁ P.ℓ₂ (x.2 i) (x.1 i).2).iid (Fin P.samples)).bind fun sample =>
      (Law.pi fun _ : Fin P.runs => Law.pi fun _ : Fin 8 => dice).bind fun u =>
        (Law.pi fun _ : Fin P.runs => Law.pi fun _ : Fin 8 => unif 𝔽).map fun first => (sample, fun i => (x.2 i, u i, first i)))
    (by have := valid.samples_sample; circuit [dice])
  have decoded := samples.say_each (t := 2 ^ 92)
    (K := fun x => (Law.pi fun _ : Fin P.runs => Law.pi fun k => AliceCoins.draw (form (P.last + 1) k)).map fun c =>
      (fun _ => (), fun i => ((x.2 i).1, EkexMemory.decode fun k => ((x.1 i).2 k).decrypt (x.2 i).1.bit (x.2 i).2, c i)))
    (by have := valid.circuit_decode; have := valid.short; have := samples_aliceCoins short; circuit [Sample.decrypt])
  have dialogues := converse (N := Slotted P.strategy P.last) (time := shortTime) (length := 4 * (Slots.endTime P.last + 3)) decoded
    ((Fintype.card_fin _).trans_le few) P.strategy.spoken (fun j => (shortTime_lt j).trans_eq (by ring)) (P.strategy.bob_speaks short)
    (P.strategy.alice_speaks short)
  rw [← Nat.mul_assoc] at dialogues
  obtain ⟨decides, same⟩ : ∃ decides : _ → Slotted P.strategy P.last → _, ∀ m x, P.strategy.bobDecides m (P.strategy.slots x) = decides m x :=
    ⟨_, fun _ _ => rfl⟩
  have kept := dialogues.say_each (t := 2 ^ 80)
    (K := fun x => (Law.pi fun i => decides (x.2 i) (x.1 i).2).map fun b => (fun i => (b i).isSome, fun i => (b i).getD false))
    (by have := (P.strategy.samples_bobDecides short).congr fun x => (same x.1 x.2).symm; circuit)
  have bits := kept.remember (t := 0) (f := fun m i => (m i).1.bit) (g := id) (by circuit) (by circuit)
  let regroup {A B C D E F G : Type} : ((((((A ⊕ B) ⊕ C) ⊕ D) ⊕ E) ⊕ Empty) ⊕ F) ⊕ G ≃ A ⊕ B ⊕ C ⊕ D ⊕ E ⊕ F ⊕ G :=
    (Equiv.sumAssoc _ _ _).trans <| ((Equiv.sumEmpty _ _).sumCongr (.refl _)).trans <|
      (Equiv.sumAssoc _ _ _).trans <| (Equiv.sumAssoc _ _ _).trans <| (Equiv.sumAssoc _ _ _).trans (.sumAssoc _ _ _)
  refine (bits.recode 0
    (fun m i => (((m i).1.1.1.1.1.1.1, (m i).1.1.1.1.1.1.2, (m i).1.1.1.1.1.2, (m i).1.1.1.1.2, (m i).1.1.1.2, (m i).1.2, (m i).2) : P.Sent))
    (fun i => Sigma.mk i.1 (regroup i.2)) (fun ⟨j, i⟩ => ⟨⟨j, regroup.symm i⟩, congrArg (Sigma.mk j) (regroup.apply_symm_apply i)⟩) ?_).mono
    (by omega) fun φ => ?_
  · rintro ⟨j, ((((((_ | _) | _) | _) | _) | ⟨⟨⟩⟩) | _) | _⟩ <;> exact ⟨rfl, fun _ => rfl⟩
  simp -implicitDefEqProofs only [afterRound, secrets, valid.finalPhase_eq_spoken, ← same, AliceSecrets.draw, law, Law.pi_bind, Law.pi_map,
    Law.ex_bind, Law.ex_map, Law.ex_prod]
  rfl

end EkexMemory.Parameters
