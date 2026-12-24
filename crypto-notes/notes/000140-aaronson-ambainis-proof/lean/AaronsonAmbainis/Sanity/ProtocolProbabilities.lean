import AaronsonAmbainis.Basics.QuantumQueries
import AaronsonAmbainis.Definitions.Protocols
import Shared.Probability.Expectation
import Shared.Quantum.Mixed.Channels

/-!
# The probabilities of a protocol are probabilities

The theorems of Section 10 speak of outcomes that have probability zero. They would be empty if the model lost probability
somewhere. It does not: for every protocol and every oracle, the outcomes form a probability distribution.
-/

noncomputable section
namespace AaronsonAmbainis
open Matrix Shared.Quantum
open Finset (univ sum_comm sum_congr)
open scoped Kronecker ComplexOrder

variable {Ω : ProductSpace} {O : QuantumAccess Ω}

/-- With any oracle, a procedure is a quantum instrument. -/
theorem Procedure.isInstrument {W Out : Type} [Fintype W] [DecidableEq W] [Fintype Out] (p : Procedure O W Out) (H : Ω) :
    IsInstrument fun o => p.run H o := by
  have branches {E : Type} [Fintype E] {K : E → Op (O.Query × W)} {next : E → Procedure O W Out}
      (complete : ∑ e, (K e)ᴴ * K e = 1) (ih : ∀ e, IsInstrument fun o => (next e).run H o) :
      IsInstrument fun o ρ => ∑ e, (next e).run H o (conjugate (K e) ρ) := by
    refine isInstrument_iff.2 ⟨fun o => .sum fun e => ((ih e).hasKraus o).comp (hasKraus_conj _), fun ρ => ?_⟩
    simp only [trace_sum]
    rw [sum_comm, ← (isInstrument_kraus complete).sum_trace ρ]
    exact sum_congr rfl fun e _ => (ih e).sum_trace _
  have unitary : IsUnitary (O.oracle H ⊗ₖ (1 : Op W)) := (O.oracle_isUnitary H).kronecker isUnitary_one
  induction p with
  | result o' =>
    classical
    convert isInstrument_kraus (K := fun o => if o' = o then (1 : Op (O.Query × W)) else 0) (by simp) using 1
    funext o ρ
    by_cases h : o' = o <;> simp [run, h]
  | operate K complete next ih => exact branches complete ih
  | query next ih => exact ih.comp_channel unitary.isChannel
  | classicalQuery next ih =>
    refine branches (.trans (sum_congr rfl fun i _ => ?_) (isPOVM_proj fun r : O.Query × W => r.1.1).sum_eq_one) ih
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (_ ⊗ₖ _), unitary.conjTranspose_mul, Matrix.one_mul,
      conjTranspose_proj, proj_mul_proj]
    simp only [and_self]

namespace Conversation
variable {A B Message OutA OutB : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype Message]

/-- A first message, followed by the rest of a transcript. -/
@[simps] def consMessage : (Σ _ : Message, List Message) ↪ List Message where
  toFun p := p.1 :: p.2
  inj' := by rintro ⟨_, _⟩ ⟨_, _⟩ ⟨⟩; rfl

/-- The sequences of messages after which the conversation is over. -/
def transcripts : Conversation O A B Message OutA OutB → Finset (List Message)
  | aliceSends _ next | bobSends _ next => (univ.sigma fun m => (next m).transcripts).map consMessage
  | finish _ _ => {[]}

variable (c : Conversation O A B Message OutA OutB) (H : Ω) (ρ : Op ((O.Query × A) × (O.Query × B)))

theorem run_eq_zero {t : List Message} (ht : t ∉ c.transcripts) (a : OutA) (b : OutB) : c.run H a b t ρ = 0 := by
  induction c generalizing t ρ with
  | aliceSends _ _ ih | bobSends _ _ ih =>
    obtain _ | ⟨m, t⟩ := t
    · rfl
    · exact ih m _ fun h => ht (Finset.mem_map.2 ⟨⟨m, t⟩, by simpa using h, rfl⟩)
  | finish _ _ =>
    obtain _ | ⟨m, t⟩ := t
    · simp [transcripts] at ht
    · rfl

variable [Fintype OutA] [Fintype OutB]

theorem posSemidef_run (h : ρ.PosSemidef) (t : List Message) (a : OutA) (b : OutB) : (c.run H a b t ρ).PosSemidef := by
  induction c generalizing t ρ with
  | aliceSends p _ ih =>
    obtain _ | ⟨m, t⟩ := t
    exacts [.zero, ih m _ (((p.isInstrument H).hasKraus m).onLeft.posSemidef h) t]
  | bobSends p _ ih =>
    obtain _ | ⟨m, t⟩ := t
    exacts [.zero, ih m _ (((p.isInstrument H).hasKraus m).onRight.posSemidef h) t]
  | finish alice bob =>
    obtain _ | ⟨m, t⟩ := t
    exacts [((bob.isInstrument H).hasKraus b).onRight.posSemidef (((alice.isInstrument H).hasKraus a).onLeft.posSemidef h),
      .zero]

theorem sum_trace_run : ∑ t ∈ c.transcripts, ∑ a, ∑ b, (c.run H a b t ρ).trace = ρ.trace := by
  induction c generalizing ρ with
  | aliceSends p _ ih => simpa [transcripts, Finset.sum_sigma, run, ih] using (p.isInstrument H).onLeft.sum_trace ρ
  | bobSends p _ ih => simpa [transcripts, Finset.sum_sigma, run, ih] using (p.isInstrument H).onRight.sum_trace ρ
  | finish alice bob =>
    simp only [transcripts, Finset.sum_singleton, run, (bob.isInstrument H).onRight.sum_trace,
      (alice.isInstrument H).onLeft.sum_trace]

end Conversation

theorem exists_law_of_masses {T X : Type} [Fintype X] (s : Finset T) (p : T → X → ℝ) (nonneg : ∀ t x, 0 ≤ p t x)
    (outside : ∀ t ∉ s, ∀ x, p t x = 0) (total : ∑ t ∈ s, ∑ x, p t x = 1) :
    ∃ μ : Law (T × X), ∀ t x, μ.mass (t, x) = p t x := by
  classical
  refine ⟨.ofFinset (s ×ˢ univ) (fun w => p w.1 w.2) (fun _ _ => nonneg _ _) (by rwa [Finset.sum_product]), fun t x => ?_⟩
  by_cases ht : t ∈ s <;> simp [Law.mass_ofFinset, ht, outside]

theorem Protocol.sum_prob {OutA OutB : Type} [Fintype OutA] [Fintype OutB] (P : Protocol O OutA OutB) (H : Ω) :
    ∑ t ∈ P.conversation.transcripts, ∑ a, ∑ b, P.prob H t a b = 1 := by
  simp only [prob, finalState, ← Complex.re_sum, Conversation.sum_trace_run]
  exact (P.startA_isDensity.kronecker P.startB_isDensity).re_trace

theorem Protocol.posSemidef_finalState {OutA OutB : Type} [Fintype OutA] [Fintype OutB] (P : Protocol O OutA OutB)
    (H : Ω) : ∀ t a b, (P.finalState H t a b).PosSemidef :=
  P.conversation.posSemidef_run H _ (P.startA_isDensity.kronecker P.startB_isDensity).posSemidef

/-- For every oracle, `Protocol.prob` is a probability distribution on transcripts and pairs of outputs. -/
theorem Protocol.prob_isDistribution {OutA OutB : Type} [Fintype OutA] [Fintype OutB] (P : Protocol O OutA OutB) (H : Ω) :
    ∃ μ : Law (List P.Message × OutA × OutB), ∀ t a b, μ.mass (t, a, b) = P.prob H t a b := by
  simpa only [Prod.forall] using
    exists_law_of_masses P.conversation.transcripts (fun t (o : OutA × OutB) => P.prob H t o.1 o.2)
      (fun t o => re_trace_nonneg (P.posSemidef_finalState H t o.1 o.2))
      (fun t ht o => by simp [prob, finalState, P.conversation.run_eq_zero H _ ht])
      (by simpa only [Fintype.sum_prod_type] using P.sum_prob H)

namespace LastMessage
variable {Key X : Type} [Fintype Key] [Fintype X] {P : Protocol O Unit Unit} (M : LastMessage P Key) (H : Ω)

/-- If an attacker applies an instrument to the last message, `LastMessage.prob` is a probability distribution on transcripts,
her outcomes and pairs of keys. -/
theorem prob_isDistribution_under_attack (eve : List P.Message → X → Op M.Register → Op M.Register)
    (instrument : ∀ t, IsInstrument (eve t)) :
    ∃ μ : Law (List P.Message × X × Key × Key), ∀ t x a b, μ.mass (t, x, a, b) = M.prob (eve t x) H t a b := by
  have bob (t) := (M.bobKey t).isInstrument H
  have kraus (t x b) := ((isChannel_traceRight.hasKraus.comp ((bob t).hasKraus b).onRight).comp
    (((instrument t).hasKraus x).onLeft.comp (M.send_isChannel t).hasKraus)).onRight (R := O.Query × P.WorkA)
  have total (t) : ∑ x, ∑ b, ∑ a, M.prob (eve t x) H t a b = P.prob H t () () := by
    simp only [prob, (M.decode_isPOVM t).sum_expectation, ← Complex.re_sum, isChannel_traceRight.onRight.trace_eq,
      (bob t).onRight.onRight.sum_trace, (instrument t).onLeft.onRight.sum_trace, (M.send_isChannel t).onRight.trace_eq,
      Protocol.prob]
  simpa only [Prod.forall] using
    exists_law_of_masses P.conversation.transcripts (fun t (o : X × Key × Key) => M.prob (eve t o.1) H t o.2.1 o.2.2)
      (fun t o => expectation_nonneg ((M.decode_isPOVM t).posSemidef _)
        ((kraus t o.1 o.2.2).posSemidef (P.posSemidef_finalState H t () ())))
      (fun t ht o => by
        rw [prob, Protocol.finalState, P.conversation.run_eq_zero H _ ht]
        exact (congrArg _ (kraus t o.1 o.2.2).map_zero).trans (expectation_zero_right _))
      (.trans (sum_congr rfl fun t _ => by
        simp only [Fintype.sum_prod_type, Fintype.sum_unique (ι := Unit), ← total]
        exact sum_congr rfl fun _ _ => sum_comm) (P.sum_prob H))

/-- The same without an attacker. -/
theorem prob_isDistribution : ∃ μ : Law (List P.Message × Key × Key), ∀ t a b, μ.mass (t, a, b) = M.prob id H t a b := by
  obtain ⟨μ, hμ⟩ := M.prob_isDistribution_under_attack H (X := Unit) (fun _ _ => id) fun _ =>
    isInstrument_iff.2 ⟨fun _ => isChannel_id.hasKraus, by simp⟩
  refine ⟨μ.map fun w => (w.1, w.2.2), fun t a b => ?_⟩
  exact (μ.mass_map_of_injective (f := fun w => (w.1, w.2.2)) (by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨⟩; rfl)
    (t, (), a, b)).trans (hμ t () a b)

end LastMessage
end AaronsonAmbainis
