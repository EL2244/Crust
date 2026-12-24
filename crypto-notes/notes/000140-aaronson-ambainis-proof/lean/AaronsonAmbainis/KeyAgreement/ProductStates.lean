import AaronsonAmbainis.Definitions.Protocols
import Shared.Quantum.Mixed.Channels

/-!
# Given the transcript, the parties are not entangled

Alice and Bob act on different registers. So once the oracle and the messages are fixed, their joint state is the product of
a state of Alice and a state of Bob, and the probability of an execution is the product of the two traces.
-/

noncomputable section
namespace AaronsonAmbainis
open Matrix Shared.Quantum
open scoped Kronecker ComplexOrder

variable {Ω : ProductSpace} {O : QuantumAccess Ω}

/-- For each oracle and each result, a procedure acts as a completely positive linear map. -/
theorem Procedure.hasKraus_run {W Out : Type} [Fintype W] [DecidableEq W] (p : Procedure O W Out) (H : Ω) (o : Out) :
    HasKraus (p.run H o) := by
  classical
  induction p with
  | result o' => exact (hasKraus_conj (if o' = o then 1 else 0)).congr fun ρ => by by_cases h : o' = o <;> simp [run, h]
  | operate _ _ _ ih | classicalQuery _ ih => exact .sum fun e => (ih e).comp (hasKraus_conj _)
  | query _ ih => exact ih.comp (hasKraus_conj _)

/-! ## Each party's side of a conversation -/

namespace Conversation
variable {A B Message OutA OutB : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- What happens to Alice's register when the transcript is `t` and her output is `a`. -/
def aliceSide (H : Ω) (a : OutA) :
    Conversation O A B Message OutA OutB → List Message → Op (O.Query × A) → Op (O.Query × A)
  | aliceSends p next, m :: t, ρ => (next m).aliceSide H a t (p.run H m ρ)
  | bobSends _ next, m :: t, ρ => (next m).aliceSide H a t ρ
  | finish alice _, [], ρ => alice.run H a ρ
  | _, _, _ => 0

/-- What happens to Bob's register when the transcript is `t` and his output is `b`. -/
def bobSide (H : Ω) (b : OutB) :
    Conversation O A B Message OutA OutB → List Message → Op (O.Query × B) → Op (O.Query × B)
  | aliceSends _ next, m :: t, σ => (next m).bobSide H b t σ
  | bobSends p next, m :: t, σ => (next m).bobSide H b t (p.run H m σ)
  | finish _ bob, [], σ => bob.run H b σ
  | _, _, _ => 0

variable (c : Conversation O A B Message OutA OutB) (H : Ω) (a : OutA) (b : OutB) (t : List Message)

theorem run_product (ρ : Op (O.Query × A)) (σ : Op (O.Query × B)) :
    c.run H a b t (ρ ⊗ₖ σ) = c.aliceSide H a t ρ ⊗ₖ c.bobSide H b t σ := by
  induction c generalizing t ρ σ <;> cases t <;>
    simp only [run, aliceSide, bobSide, (Procedure.hasKraus_run _ _ _).onLeft_kronecker,
      (Procedure.hasKraus_run _ _ _).onRight_kronecker, zero_kronecker, *]

theorem posSemidef_aliceSide {ρ : Op (O.Query × A)} (h : ρ.PosSemidef) : (c.aliceSide H a t ρ).PosSemidef := by
  induction c generalizing t ρ <;> cases t <;>
    simp only [aliceSide, PosSemidef.zero, (Procedure.hasKraus_run _ _ _).posSemidef, *]

theorem posSemidef_bobSide {σ : Op (O.Query × B)} (h : σ.PosSemidef) : (c.bobSide H b t σ).PosSemidef := by
  induction c generalizing t σ <;> cases t <;>
    simp only [bobSide, PosSemidef.zero, (Procedure.hasKraus_run _ _ _).posSemidef, *]

end Conversation

/-! ## The final state of a protocol -/

namespace Protocol
variable {OutA OutB : Type} (P : Protocol O OutA OutB) (t : List P.Message) (a : OutA) (b : OutB) (H : Ω)

/-- Alice's final state for the transcript `t` and the output `a`, as a function of the oracle. It is not normalized. -/
def aliceState : Op (O.Query × P.WorkA) := P.conversation.aliceSide H a t P.startA

/-- Bob's final state for the transcript `t` and the output `b`. -/
def bobState : Op (O.Query × P.WorkB) := P.conversation.bobSide H b t P.startB

theorem posSemidef_aliceState : (P.aliceState t a H).PosSemidef :=
  P.conversation.posSemidef_aliceSide H a t P.startA_isDensity.posSemidef

theorem posSemidef_bobState : (P.bobState t b H).PosSemidef :=
  P.conversation.posSemidef_bobSide H b t P.startB_isDensity.posSemidef

theorem finalState_eq : P.finalState H t a b = P.aliceState t a H ⊗ₖ P.bobState t b H :=
  P.conversation.run_product H a b t _ _

theorem prob_eq : P.prob H t a b = (P.aliceState t a H).trace.re * (P.bobState t b H).trace.re := by
  rw [prob, finalState_eq, trace_kronecker, ← ofReal_re_trace (P.posSemidef_aliceState t a H)]
  simp

/-- An execution is impossible exactly if the state of one of the parties vanishes. -/
theorem prob_eq_zero_iff : P.prob H t a b = 0 ↔ P.aliceState t a H = 0 ∨ P.bobState t b H = 0 := by
  rw [prob_eq, mul_eq_zero]
  exact or_congr ⟨eq_zero_of_re_trace (P.posSemidef_aliceState t a H), fun h => by simp [h]⟩
    ⟨eq_zero_of_re_trace (P.posSemidef_bobState t b H), fun h => by simp [h]⟩

end Protocol

/-! ## A quantum last message -/

/-- Operations on different registers commute. -/
theorem onRight_onLeft {R S : Type} [Fintype R] [Fintype S] {Ψ : Op R → Op R} {Φ : Op S → Op S} (left : HasKraus Ψ)
    (right : HasKraus Φ) (ρ : Op (R × S)) : onRight Φ (onLeft Ψ ρ) = onLeft Ψ (onRight Φ ρ) := by
  classical
  obtain ⟨_, _, K, hK⟩ := left
  obtain ⟨_, _, L, hL⟩ := right
  have twice (U V : Op (R × S)) : U * (V * ρ * Vᴴ) * Uᴴ = conjugate (U * V) ρ := by
    simp only [conjugate, conjTranspose_mul, Matrix.mul_assoc]
  simp only [funext hK, funext hL, onLeft_sum, onRight_sum, onLeft_conj, onRight_conj, Matrix.mul_sum, Matrix.sum_mul, twice,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  exact Finset.sum_comm

namespace LastMessage
variable {P : Protocol O Unit Unit} {Key : Type} [Fintype Key] (M : LastMessage P Key) (t : List P.Message)

/-- The state of the last message for the transcript `t`, jointly with the event that Bob goes on to output `k`. -/
def message (k : Key) (H : Ω) : Op M.Register := traceRight (onRight ((M.bobKey t).run H k) (M.send t (P.bobState t () H)))

/-- Bob might as well get his key before he sends the message: what he does afterwards acts only on what he keeps, so it
commutes with `transit`. Given the transcript and his key, Alice's register and the message are in a product state. -/
theorem prob_eq {transit : Op M.Register → Op M.Register} (h : HasKraus transit) (H : Ω) (a b : Key) :
    M.prob transit H t a b = expectation (M.decode t a) (P.aliceState t () H ⊗ₖ transit (M.message t b H)) := by
  have bob := (M.bobKey t).hasKraus_run H b
  rw [prob, P.finalState_eq, (M.send_isChannel t).hasKraus.onRight_kronecker, h.onLeft.onRight_kronecker,
    bob.onRight.onRight_kronecker, isChannel_traceRight.hasKraus.onRight_kronecker, onRight_onLeft h bob,
    h.traceRight_onLeft, message]

end LastMessage
end AaronsonAmbainis
