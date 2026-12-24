import EKEX.Run.AssemblyCircuits
import EKEX.Run.Model

/-! # A batch can be drawn by a circuit -/

noncomputable section
namespace EKEX.Parameters
open Complexity Matrix Run Schedule
set_option synthInstance.maxSize 4000

theorem circuit_ξ {last : ℕ} (t : ℤ) : HasCirc (fun s : Secrets last => s.ξ t) (2 ^ 20) := by circuit [Secrets.ξ.eq_unfold, Secrets.drawn]

theorem circuit_η {last : ℕ} (t : ℤ) : HasCirc (fun s : Secrets last => s.η t) (2 ^ 20) := by circuit [Secrets.η.eq_unfold, Secrets.drawn]

@[circuit] theorem size_marked {P : Parameters} : P.schedule.marked ≤ 4 := le_rfl

@[circuit] theorem size_unmarked {P : Parameters} {r m : ℕ} (h : P.n r ≤ m) : P.schedule.n r ≤ m := h

variable {P : Parameters} (valid : P.Valid)
include valid

theorem Valid.final_sizes : P.schedule.Sized P.last ∧ P.n P.last ≤ 3600 ∧ P.samples ≤ 2 ^ 17 ∧ P.last ≤ 127 ∧
    P.schedule.hullDim P.last ≤ 1802 ∧ P.schedule.bodyLength P.last ≤ 2 ^ 24 ∧ len (P.schedule.Past 37 P.last) ≤ 2 ^ 38 :=
  have sized := valid.schedule.2.1 P.last le_rfl
  ⟨sized, valid.short, valid.samples, valid.schedule.1, by have := valid.short; simp only [hullDim, Schedule.length]; omega,
    sized.bounds.2.2.2, valid.schedule.len_past le_rfl⟩

attribute [circuit] extended

@[circuit] theorem Valid.circuit_passes : HasCirc (fun r => P.Passes r) (2 ^ 56) := by
  have := valid.samples
  circuit [Passes]

@[circuit] theorem Valid.circuit_signsOf : HasCirc (fun z : Fin 4 ⊕ Fin (P.n P.last) → F => signsOf z) (2 ^ 30) := by
  have := valid.short
  circuit [signsOf.eq_unfold]

@[circuit] theorem Valid.samples_finalCode : Samples (fun x : Bool × (Fin (P.n P.last) → Bool) × (Fin (P.n P.last) → Bool) ×
    Code 37 (Fin 4 ⊕ Fin (P.n P.last)) => finalCode x.1 x.2.1 x.2.2.1 x.2.2.2) (2 ^ 66) := by
  have := valid.short
  have : Samples (fun x : Bool × Code 37 (Fin 4 ⊕ Fin (P.n P.last)) => extended x.1 x.2) (2 ^ 64) := by circuit
  circuit [finalCode, carrying]

@[circuit] theorem Valid.circuit_member : HasCirc (fun x : (Bool → Fin 2 → F) × (Bool → Fin 2 → F) × (Bool → Fin (P.n P.last) → Bool) =>
    member x.1 x.2.1 x.2.2) (2 ^ 30) := by
  have := valid.short
  circuit [member.eq_unfold, threePairs]

@[circuit] theorem Valid.circuit_viewOf : HasCirc (fun x : P.schedule.Stage P.last 37 × Code 37 (Final (P.n P.last)) ×
    (Bool → Final (P.n P.last) → F) × (Fin P.samples → Sample (P.n P.last)) × Bool => viewOf x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) (2 ^ 56) := by
  obtain ⟨sized, _, _, _, _, _, _⟩ := valid.final_sizes
  circuit [viewOf, cosetsOf, sampleOf]

/-- The scripts are linear in the parties' numbers. -/
theorem Valid.circuit_alice (r : ℕ) : HasCirc (fun s : Secrets P.last => (s.aliceScript.relays r, s.aliceScript.value r)) (2 ^ 40) := by
  have : P.last ≤ 127 := valid.schedule.1
  have ξ := circuit_ξ (last := P.last)
  circuit [Secrets.aliceScript, Secrets.Leads, Λ]

theorem Valid.circuit_bob (r : ℕ) : HasCirc (fun s : Secrets P.last => (s.bobScript.turn r, s.bobScript.shift r)) (2 ^ 40) := by
  have : P.last ≤ 127 := valid.schedule.1
  have η := circuit_η (last := P.last)
  circuit [Secrets.bobScript, Secrets.Leads, Λ, two_nsmul]

theorem Valid.circuit_cue (r : ℕ) : HasCirc (fun x : P.Plan => cueOf (X := Unit) r (.inl x.scripts)) (2 ^ 50) := by
  have : P.last ≤ 127 := valid.schedule.1
  have ξ := circuit_ξ (last := P.last)
  have ideal : HasCirc (fun x : P.Plan => cueOf (X := Unit) r (.inl (P.idealScripts x.alice.2))) (2 ^ 40) := by
    circuit [cueOf, Sum.elim_inl, idealScripts, told, Λbefore.eq_unfold, convolve]
  have real := Circuit.pair (Circuit.after (valid.circuit_alice r) (t := 0) (fun x : P.Plan => x.alice) (by circuit))
    (Circuit.after (valid.circuit_bob (r - 1)) (t := 0) (fun x : P.Plan => x.bob) (by circuit))
  exact Circuit.congr (Circuit.mono (Circuit.ite (P := fun x : P.Plan => x.ideal) (s := 100) (l := 2 ^ 20) (by circuit) ideal real (by circuit))
    (by norm_num)) fun x => apply_ite (fun σ => cueOf (S := P.schedule) (p := 37) (X := Unit) r (.inl σ)) ..

theorem Valid.circuit_final : HasCirc (fun x : P.Plan => x.final) (2 ^ 58) := by
  let cue (r : ℕ) (x : P.Plan) : P.schedule.Cue 37 := cueOf (X := Unit) r (.inl x.scripts)
  have cues (r) : HasCirc (fun x => cue r x) (2 ^ 50) := valid.circuit_cue r
  have value (x : P.Plan) : valueIn x.scripts P.last = if (cue P.last x).1.1 then
    (cue P.last x).2.1 *ᵥ (cue (P.last - 1) x).1.2 + (cue P.last x).2.2 + (cue P.last x).1.2 else (cue P.last x).1.2 := rfl
  clear_value cue
  have ξ := circuit_ξ (last := P.last)
  have η := circuit_η (last := P.last)
  have numbers : HasCirc (fun y : Secrets P.last × Value => finalNumbers y.1 y.2) (2 ^ 40) := by
    circuit [finalNumbers.eq_unfold, Value.first, Value.second]
  circuit [Plan.final, value, claim, Value.first, Value.second]

theorem Valid.samples_finish : Samples (fun y : P.Plan × P.schedule.Stage P.last 37 => y.1.finish y.2) (2 ^ 73) := by
  obtain ⟨sized, _, _, _, _, _, _⟩ := valid.final_sizes
  have := valid.circuit_final
  have : HasCirc (fun s : Secrets P.last => claim s) (2 ^ 30) := by circuit [claim_eq, Value.first, Value.second]
  have : HasCirc (fun x : P.Plan => x.decrypted) (2 ^ 64) := by circuit [Plan.decrypted.eq_unfold, plain.eq_unfold]
  circuit [Plan.finish, Plan.code, Plan.vector, Plan.keep, Run.short, threePairs]

theorem Valid.samples_half : Samples (fun d => P.assembleHalf d) (7 * 2 ^ 82 + 2 ^ 82 - 2 ^ 70) := by
  obtain ⟨sized, _, _, few, _, _, _⟩ := valid.final_sizes
  have := valid.few
  have : Nonempty P.Plan := (P.planLaw true).nonempty
  have : Nonempty P.View := (Plan.alone (P := P) this.some).nonempty
  have cues (t) : HasCirc (fun (d : Fin P.V → P.Plan ⊕ P.View) i =>
      (d i).getLeft?.elim ((false, 0), 0, 0) fun x => cueOf (X := Unit) t (.inl x.scripts)) (2 ^ 70) := by
    have := valid.circuit_cue t
    circuit
  have fixed : HasCirc (fun (d : Fin P.V → P.Plan ⊕ P.View) i => (d i).getRight?.map fun v => (v.1, v.2.1.1)) (2 ^ 60) := by circuit
  have first := valid.schedule.samples_assemble (V := P.V) (by omega) P.degree (r := P.last) le_rfl
    (fun (d : Fin P.V → P.Plan ⊕ P.View) i => (d i).map Plan.scripts fun v => (v.1, v.2.1.1))
    (fun t => Circuit.congr (cues t) fun d => funext fun i => by cases d i <;> rfl)
    (Circuit.congr fixed fun d => funext fun i => by cases d i <;> rfl) (by omega)
  have last : Samples (fun y : (Fin P.V → P.Plan ⊕ P.View) × (Fin P.V → P.schedule.Stage P.last 37) => Law.pi fun i =>
      (y.1 i).getLeft?.elim (.pure ((y.1 i).getRight?.getD this.some)) fun x => x.finish (y.2 i)) (3 * 2 ^ 80) := by
    have := valid.samples_finish
    circuit
  exact (first.bind (last.congr fun y => congrArg Law.pi (funext fun i => by cases y.1 i <;> rfl))).mono (by omega)

theorem Valid.efficient (likely : P.missed ≤ 1 / 4) (swap : Bool) : (valid.model swap).Efficient := by
  obtain ⟨sized, _, _, _, _, _, _⟩ := valid.final_sizes
  have := valid.few
  have quiet : 1 / 2 ≤ P.noiseLaw.pr fun d => ∀ j, P.Quiet d j := by linarith [P.quiet_likely]
  have noise : Samples (fun _ : Unit => P.quietLaw) (31 * 2 ^ 67) :=
    (Samples.cond (s := 7 * 2 ^ 57) (t := 2 ^ 56) (l := 2 ^ 40) 2 (fun _ => by push_cast; linarith) (by circuit [noiseLaw])
      (by circuit [Quiet, Passes]) (by circuit)).mono (by norm_num)
  have half := valid.samples_half.mono (t := 2 ^ 85) (by norm_num)
  refine ⟨by show P.V * 2 ≤ _; omega, ?_, ?_, ?_, ?_, ?_⟩
  · show len P.Plan ≤ _; circuit
  · show len P.View ≤ _; circuit
  · refine Samples.congr (β := P.Plan) ?_ (P.planLaw_hidden valid.rounds (by linarith))
    circuit [planGiven.eq_unfold, realPlan]
  · show Samples (fun _ : Unit => P.quietLaw.bind fun d => P.idealGiven d) _
    circuit [idealGiven]
  · show Samples (fun d => P.assemble d) _
    circuit [assemble, interleave.eq_unfold]

end EKEX.Parameters
