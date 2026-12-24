import EkexMemory.Run.Ending
import EkexMemory.Decoding.UnionBound
import EKEX.Run.Openings

/-! # Plans

A *plan* holds the parties' secrets and all their choices in the final phase that do not depend on a code, including the dialogues.
It settles in advance whether the run will be kept. An ideal run has a plan of the same kind. -/

noncomputable section
namespace EkexMemory
open Complexity Matrix EKEX EKEX.Run Schedule

/-- The signs of an opening. -/
def signsOf {K : Type} {n : ℕ} (z : K ⊕ Fin n → 𝔽) (i : Fin n) : Bool := z (.inr i) = -1

theorem signsOf_opening {K : Type} {n : ℕ} (v : K → 𝔽) (w : Fin n → Bool) : signsOf (opening v w) = w :=
  funext fun i => (by decide : ∀ b, decide ((if b = true then -1 else 1 : 𝔽) = -1) = b) (w i)

theorem Story.relays_iff {last : ℕ} (s : Story last) (r : ℕ) : s.alice.script.relays r ↔ Relays last s.a r := bne_iff_ne

namespace Parameters
variable (P : Parameters)

/-- The signs of the short members of both cosets, and Bob's choices for his samples. -/
abbrev Noise : Type := (Bool → Fin (P.n P.last) → Bool) × (Fin P.samples → SampleNoise (P.n P.last))

abbrev sampleNoise : Law (SampleNoise (P.n P.last)) := (unif _).prod (noise 53 _ P.ℓ₁ P.ℓ₂)

def noiseLaw : Law P.Noise := (unif _).prod (P.sampleNoise.iid _)

/-- The samples under coset `j` can be decoded. This is the paper's event K j. -/
abbrev Quiet (d : P.Noise) (j : Bool) : Prop := Decodable fun i => ((d.2 i).1, (d.2 i).2 ⬝ᵥ fun k => sign (d.1 j k))

/-- The vector that Alice decodes. -/
def decoded (s : Story P.last) (d : P.Noise) : Fin 4 → 𝔽 :=
  EkexMemory.decode fun i => ((d.2 i).1, (d.2 i).1 ⬝ᵥ s.plain + (d.2 i).2 ⬝ᵥ fun k => sign (d.1 s.a k))

structure Plan : Type where
  ideal : Bool
  story : Story P.last
  /-- In an ideal run, Alice commits to these values in place of a blank. -/
  first : Values
  noise : P.Noise
  talk : Spoken P.last
  /-- Bob's bit, if he keeps the run. -/
  guess : Option Bool
  /-- In an ideal run, the samples have the syndromes of these uniform vectors. -/
  blind : Fin P.samples → Twelve (P.n P.last) → 𝔽

set_option synthInstance.maxSize 512 in
instance : Bits P.Plan := writtenAs fun x => (x.ideal, x.story, x.first, x.noise, x.talk, x.guess, x.blind)

def realScripts (s : Story P.last) : P.schedule.Scripts 53 := (s.alice.script, s.bob.script)

/-- Alice commits afresh in every round, to the values that the story has there. -/
def idealScripts (s : Story P.last) (first : Values) : P.schedule.Scripts 53 :=
  (⟨fun _ => false, fun r => withForms (s.shown first r)⟩, s.bob.script)

/-- The rounds and Bob's last answer. -/
abbrev Answered : Type := P.schedule.Stage P.last 53 × Answer (P.n P.last)

/-- An answer that has nothing to do with the commitment before it. -/
def freshAnswer : Law (Answer (P.n P.last)) := (unif _).bind fun w => (P.schedule.roundLaw P.last 53).map (·, w)

/-- A uniform code of the size that the cosets have. -/
abbrev lastLaw : Law (Code 53 (Twelve (P.n P.last))) := randomCode 53 _ (P.schedule.hullDim P.last + 4)

variable {P}

/-- Adds Bob's last answer, and the code of the cosets, in which the derived coset has the signs `w`. -/
def realCodes (s : Story P.last) (w : Fin (P.n P.last) → Bool) (stage : P.schedule.Stage P.last 53) :
    Law (P.Answered × Code 53 (Twelve (P.n P.last))) :=
  (answerLaw (s.bob.script.turn P.last) stage.2.1 (signsOf stage.2.2)).bind fun A => (finalCode s.a w A).map ((stage, A), ·)

/-- The same with two new codes. -/
def idealCodes (stage : P.schedule.Stage P.last 53) : Law (P.Answered × Code 53 (Twelve (P.n P.last))) :=
  P.freshAnswer.bind fun A => P.lastLaw.map ((stage, A), ·)

/-- All messages of a run. -/
def viewOf (t : P.Answered) (X : Code 53 (Twelve (P.n P.last))) (v : Closing) (w : Bool → Fin (P.n P.last) → Bool)
    (samples : Fin P.samples → Sample (P.n P.last)) (talk : Spoken P.last) (keep : Bool) : P.View :=
  (t.1.1.1, (t.1.1.2, commit t.1.2.1 t.1.2.2), commit t.2.1 (opening (withForms v.1) t.2.2), cosetsOf X (member v.2.1 w),
    fun i => sampleOf v w (samples i), talk, keep)

namespace Plan
variable (x : P.Plan)

def scripts : P.schedule.Scripts 53 := if x.ideal then P.idealScripts x.story x.first else P.realScripts x.story

/-- The view of a run whose rounds are given. -/
def finish (stage : P.schedule.Stage P.last 53) : Law P.View :=
  (if x.ideal then idealCodes stage else realCodes x.story (x.noise.1 !x.story.a) stage).map fun t =>
    viewOf t.1 t.2 x.story.closing x.noise.1
      (fun i => opened t.2 x.noise.1 (x.noise.2 i) (if x.ideal then x.blind i else short x.story.b (x.noise.2 i))) x.talk x.guess.isSome

/-- The view of a run on its own. -/
def alone : Law P.View := (P.schedule.alone x.scripts P.last).bind x.finish

theorem sent_of_finish {stage v} (h : v ∈ (x.finish stage).support) : (v.1, v.2.1.1) = stage.1 := by
  have first {α β γ : Type} {μ : Law β} {K : β → Law γ} {a : α} {t}
      (h : t ∈ (μ.bind fun b => (K b).map ((a, b), ·)).support) : t.1.1 = a := by
    obtain ⟨b, -, h⟩ := Law.mem_support_bind.1 h
    obtain ⟨c, -, rfl⟩ := Law.mem_support_map.1 h
    rfl
  rw [finish, Law.mem_support_map, idealCodes, realCodes] at h
  obtain ⟨t, h, e⟩ := h
  have same : t.1.1 = stage := by split_ifs at h <;> exact first h
  rw [← e, ← same, viewOf]

end Plan

variable (P)

/-- The noise, the dialogues and Bob's bit in a real run. -/
def choices (s : Story P.last) : Law (P.Noise × Spoken P.last × Option Bool) :=
  P.noiseLaw.bind fun d => (s.talk P.strategy (P.decoded s d)).map (d, ·)

def realPlan (s : Story P.last) (c : P.Noise × Spoken P.last × Option Bool) : P.Plan := ⟨false, s, 0, c.1, c.2.1, c.2.2, 0⟩

/-- The plan of a real run in which Alice has the bit `a`. -/
def planLaw (a : Bool) : Law P.Plan := (stories P.last a).bind fun s => (P.choices s).map (P.realPlan s)

/-- The choices of the final phase may be made in advance. -/
theorem finalPhase_eq (s : Story P.last) (stage : P.schedule.Stage P.last 53) {w}
    (opens : stage.2.2 = opening (withForms (s.held P.last)) w) :
    ((P.finalPhase s.alice s.bob (commit stage.2.1 stage.2.2)).map fun f => ((stage.1.1, (stage.1.2, commit stage.2.1 stage.2.2), f.1), f.2)) =
      (P.choices s).bind fun c => ((P.realPlan s c).finish stage).map (·, c.2.2) := by
  obtain ⟨m, C, z⟩ := stage
  obtain rfl : z = _ := opens
  refine Law.ext' fun φ => ?_
  rw [finalPhase, lastAnswer_commit]
  simp only [aliceCosets_commit, bobSample_cosetsOf, decrypt_sampleOf, Law.iid, Law.pi_map, choices, noiseLaw, Story.talk,
    Plan.finish, realCodes, realPlan, signsOf_opening, Bool.false_eq_true, ite_false, Law.ex_bind, Law.ex_map, Law.ex_prod]
  simp only [Law.ex_comm (shortMessages ..) (answerLaw ..), Law.ex_comm (shortMessages ..) (finalCode ..),
    Law.ex_comm (Law.pi _) (answerLaw ..), Law.ex_comm (Law.pi _) (finalCode ..), Law.ex_comm (unif _) (answerLaw ..)]
  rfl

/-- The messages of a batch, from a plan or a fixed view for each run. -/
def assemble (d : Fin P.runs → P.Plan ⊕ P.View) : Law (Fin P.runs → P.View) :=
  (P.schedule.assemble P.degree P.last fun i => (d i).map Plan.scripts fun v => (v.1, v.2.1.1)).bind fun s =>
    Law.pi fun i => (d i).elim (·.finish (s i)) .pure

theorem valueIn_real (s : Story P.last) (r : ℕ) : valueIn (P.realScripts s) r = withForms (s.held r) := by
  rw [Story.held, apply_ite withForms, withForms_add, ← s.turn_withForms]
  exact if_congr (s.relays_iff r) rfl rfl

/-- A batch with given stories is assembled from independent plans. -/
theorem play_eq (pos : 0 < P.last) (s : Fin P.runs → Story P.last) :
    ((P.schedule.rounds P.degree (fun i => (s i).alice.script) (fun i => (s i).bob.script) P.last).bind fun state =>
      Law.pi fun i => (P.finalPhase (s i).alice (s i).bob (state i).offer.2).map fun f => (((state i).past, (state i).offer, f.1), f.2)) =
    (Law.pi fun i => P.choices (s i)).bind fun c => (P.assemble fun i => .inl (P.realPlan (s i) (c i))).map fun v i => (v i, (c i).2.2) := by
  have alternates (i) (t) (lt : t < P.last) : (s i).alice.script.relays (t + 1) → ¬(s i).alice.script.relays t := by
    simp only [Story.relays_iff]; exact (Relays.alternates · lt)
  refine (congrArg (Law.bind · _) (P.schedule.rounds_eq P.degree (fun i => P.realScripts (s i)) P.last
    fun i t lt h => Bool.eq_false_of_ne_true (alternates i t lt h))).trans ?_
  rw [Law.map_bind]
  refine Eq.trans (Law.bind_congr_support _ fun stage hs => ?_) (Law.bind_comm _ (Law.pi fun i => P.choices (s i))
    fun (stage : Fin P.runs → P.schedule.Stage P.last 53) c =>
      (Law.pi fun i => (P.realPlan (s i) (c i)).finish (stage i)).map fun v i => (v i, (c i).2.2))
  refine Eq.trans (b := Law.pi fun i => (P.choices (s i)).bind fun c => ((P.realPlan (s i) c).finish (stage i)).map (·, c.2.2))
    (congrArg Law.pi (funext fun i => ?_)) (by simp only [Law.pi_bind, Law.pi_map])
  obtain ⟨w, opens⟩ := assemble_opens (fun i => P.realScripts (s i)) i P.last
    (fun h => alternates i (P.last - 1) (by omega) (by rwa [Nat.sub_add_cancel pos])) stage hs
  exact P.finalPhase_eq (s i) (stage i) (P.valueIn_real _ _ ▸ opens)

/-- If the others leave room, a run may be drawn alone and then given as a fixed view. -/
theorem assemble_update (hV : P.runs ≤ 53 * 53) (d : Fin P.runs → P.Plan ⊕ P.View) (i : Fin P.runs) (x : P.Plan)
    (room : ∀ r, ∃ busy : Finset (Fin P.runs), busy.card < P.degree r ∧
      ∀ j, j ≠ i → j ∉ busy → ∃ y, d j = .inl y ∧ (r = 0 ∨ y.scripts.1.relays r = false)) :
    P.assemble (Function.update d i (.inl x)) = x.alone.bind fun v => P.assemble (Function.update d i (.inr v)) := by
  rw [assemble, assemble_isolate (i := i) (σ := x.scripts) hV _ _ (by rw [Function.update_self]; rfl) fun r _ =>
    (room r).imp fun _ ⟨few, idle⟩ => ⟨few, fun j ne free =>
      have ⟨y, e, quiet⟩ := idle j ne free
      ⟨y.scripts, by simp only [Function.update_of_ne ne, e, Sum.map_inl], quiet⟩⟩]
  refine Law.ext' fun φ => ?_
  simp only [Plan.alone, assemble, Law.ex_bind, Law.ex_map]
  refine Law.ex_congr _ fun s => ?_
  have split (c c' : Fin P.runs → P.schedule.Stage P.last 53) (y) (same : ∀ j, j ≠ i → c' j = c j) :=
    ex_pi_off (μ := fun j => (d j).elim (·.finish (c j)) .pure) (ν := fun j => (Function.update d i y j).elim (·.finish (c' j)) .pure)
      i (fun j ne => by simp only [Function.update_of_ne ne, same j ne]) φ
  rw [Law.ex_congr _ fun c => split c (Function.update c i s) (.inl x) fun j ne => Function.update_of_ne ne ..]
  simp only [fun c y => split c c y fun _ _ => rfl, Function.update_self, Sum.elim_inl, Sum.elim_inr, Law.ex_pure]
  rw [Law.ex_comm]
  refine Law.ex_congr_support _ fun v hv => congrArg (Law.ex · _) (congrArg _ (funext fun j => ?_))
  by_cases h : j = i
  · rw [h, Function.update_self, Function.update_self, ← x.sent_of_finish hv]; rfl
  · simp only [Function.update_of_ne h]

end Parameters
end EkexMemory
