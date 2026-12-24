import EkexMemory.Run.Circuits
import EkexMemory.Run.TalkCircuits
import EKEX.Run.AssemblyCircuits

/-! # A batch can be drawn by a circuit -/

noncomputable section
namespace EkexMemory.Parameters
open Complexity Matrix EKEX EKEX.Run Schedule
set_option synthInstance.maxSize 2048
variable {P : Parameters} (valid : P.Valid)
include valid

theorem Valid.circuit_bob (r : ℕ) : HasCirc (fun s : Story P.last => (s.bob.script.turn r, s.bob.script.shift r)) (2 ^ 40) := by
  have : P.last ≤ 127 := valid.schedule.1
  let M (b : Fin 8 → Bool) := (Story.bob (last := P.last) ⟨false, b, 0⟩).script.turn r
  have form (s : Story P.last) : (s.bob.script.turn r, s.bob.script.shift r) = (caseOn s.b fun b => M b, withForms fun i =>
    if (form (P.last + 1) i).T - r = 0 then 0 else s.coins.2 i (Fin.ofNat _ ((form (P.last + 1) i).T - r))) := rfl
  clear_value M
  circuit [form]

/-- What a plan has the parties do in round `r`. -/
theorem Valid.circuit_cue (r : ℕ) : HasCirc (fun x : P.Plan => cueOf (X := Unit) r (.inl x.scripts)) (2 ^ 50) := by
  have few : P.last ≤ 127 := valid.schedule.1
  have alice : HasCirc (fun x : P.Plan => if x.ideal then (false, withForms (x.story.shown x.first r))
      else (caseOn x.story.a fun a => (P.last - r).bodd != a, withForms (x.story.coins.1.1 (Fin.ofNat _ r)))) (2 ^ 40) := by
    have := circuit_shown few
    circuit
  have bob := Circuit.after (valid.circuit_bob (r - 1)) (t := 0) (fun x : P.Plan => x.story) (by clear alice; circuit)
  exact Circuit.congr (Circuit.mono (Circuit.pair alice bob) (by norm_num)) fun x => by unfold Plan.scripts; split <;> rfl

theorem Valid.samples_finish : Samples (fun y : P.Plan × P.schedule.Stage P.last 53 => y.1.finish y.2) (2 ^ 90) := by
  obtain ⟨sized, _, _, few, _, _, _, _, _⟩ := valid.final_sizes
  have := circuit_closing few
  obtain ⟨M, turn⟩ : ∃ M : Story P.last → _, ∀ s, s.bob.script.turn P.last = M s := ⟨_, fun _ => rfl⟩
  have : HasCirc (fun s => M s) (2 ^ 40) := Circuit.congr (Circuit.first (valid.circuit_bob P.last)) fun s => (turn s).symm
  have : HasCirc (fun x : (Fin 8 → Bool) × SampleNoise (P.n P.last) => EkexMemory.short x.1 x.2) (2 ^ 30) := by
    circuit [EkexMemory.short, Pi.mul_def]
  circuit [Plan.finish, realCodes, opened, turn]

theorem Valid.samples_assemble : Samples (fun d => P.assemble d) (2 ^ 101) := by
  obtain ⟨sized, _, _, few, _, _, _, _, _⟩ := valid.final_sizes
  have := valid.few
  have : Nonempty P.Plan := (P.planLaw true).nonempty
  have : Nonempty P.View := (Plan.alone (P := P) this.some).nonempty
  have cues (t) : HasCirc (fun (d : Fin P.runs → P.Plan ⊕ P.View) i =>
      (d i).getLeft?.elim ((false, 0), 0, 0) fun x => cueOf (X := Unit) t (.inl x.scripts)) (2 ^ 70) := by
    have := valid.circuit_cue t
    circuit
  have fixed : HasCirc (fun (d : Fin P.runs → P.Plan ⊕ P.View) i => (d i).getRight?.map fun v => (v.1, v.2.1.1)) (2 ^ 60) := by circuit
  have first := valid.schedule.samples_assemble (V := P.runs) (by omega) P.degree (r := P.last) le_rfl
    (fun (d : Fin P.runs → P.Plan ⊕ P.View) i => (d i).map Plan.scripts fun v => (v.1, v.2.1.1))
    (fun t => Circuit.congr (cues t) fun d => funext fun i => by cases d i <;> rfl)
    (Circuit.congr fixed fun d => funext fun i => by cases d i <;> rfl) (by omega)
  have last : Samples (fun y : (Fin P.runs → P.Plan ⊕ P.View) × (Fin P.runs → P.schedule.Stage P.last 53) => Law.pi fun i =>
      (y.1 i).getLeft?.elim (.pure ((y.1 i).getRight?.getD this.some)) fun x => x.finish (y.2 i)) (2 ^ 100) := by
    have := valid.samples_finish
    circuit
  exact (first.bind (last.congr fun y => congrArg Law.pi (funext fun i => by cases y.1 i <;> rfl))).mono (by omega)

/-- **Hidden runs, ideal runs and whole batches are drawn by small circuits,** as the direct product theorem requires. -/
theorem Valid.efficient : valid.model.Efficient (2 ^ 24) := by
  obtain ⟨sized, _, _, few, _, _, _, _, _⟩ := valid.final_sizes
  have := valid.few
  have noise : Samples (fun _ : Unit => P.quietLaw) (5 * 2 ^ 93) :=
    (Samples.cond (s := 2 ^ 70) (t := 9 * 2 ^ 80) (l := 2 ^ 40) 2 (fun _ => by have := valid.quiet; unfold Parameters.quiet at this; push_cast; linarith)
      (by circuit [noiseLaw, sampleNoise]) (by circuit [Quiet]) (by circuit)).mono (by norm_num)
  have tales := samples_tales few valid.agrees
  refine ⟨by show P.runs ≤ _; omega, ?_, ?_, ?_, ?_, valid.samples_assemble.mono (by norm_num)⟩
  · show len P.Plan ≤ _; circuit
  · show len P.View ≤ _; circuit
  · refine Samples.congr (β := P.Plan) ?_ valid.hidden_eq
    circuit [agreeingPlan.eq_unfold, realPlan]
  · show Samples (fun _ : Unit => P.idealLaw) _
    circuit [idealLaw, idealPlan.eq_unfold]

theorem Valid.len_messages : len P.protocol.Messages ≤ 2 ^ 60 :=
  (Complexity.len_fun (ι := Fin P.runs)).trans_le
    ((Nat.mul_le_mul ((Fintype.card_fin _).trans_le valid.few) valid.efficient.view_len).trans (by norm_num))

end EkexMemory.Parameters
