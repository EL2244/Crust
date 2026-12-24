import WalkingOut.Oracle.Eve.Shortfall
import WalkingOut.Runs.Implements
import Shared.Cryptography.PublicKey.Transcripts

/-!
# The turns of a protocol for one key bit (Section 10.5)

A protocol with `k` messages has `k + 2` turns. In the last two, the parties compute their keys and announce nothing.
Eve goes after the key of the party that is named `true`, and either party can be given that name.
-/

noncomputable section
namespace WalkingOut.Oracle
open Complexity Cryptography
variable {W : Forest} {n k : ℕ} {P : BitProtocol n}

/-- The input of turn `e`: the speaker's coins and the messages so far. -/
abbrev TurnInput (n k e : ℕ) : Type := Str n × (Fin (min e k) → Str n)

/-- The output of turn `e`: a message, or the speaker's key written `n` times. -/
def turnOutput (P : BitProtocol n) (e : ℕ) (coins : Str n) (sent : List (Str n)) : Str n :=
  if e < P.messages then (if Even e then P.sayA else P.sayB) coins sent
  else fun _ => (if Even e then P.keyA else P.keyB) coins sent

/-- Each turn of a protocol of size `n` has a circuit of size `n`. -/
theorem hasCircWith_turnOutput {O : GateSet} (size : HasSize O P n) (e : ℕ) :
    HasCircWith O (fun x : TurnInput n P.messages e => turnOutput P e x.1 (.ofFn x.2)) n := by
  have copy : IsProj fun (b : F2) (_ : Fin n) => b := by fun_prop
  unfold TurnInput turnOutput
  obtain message | key := lt_or_ge e P.messages
  · rw [min_eq_left message.le]
    simp only [message, ite_true]
    split_ifs with turn
    exacts [size.sayA e message turn, size.sayB e message (Nat.not_even_iff_odd.1 turn)]
  · rw [min_eq_right key]
    simp only [key.not_gt, ite_false]
    split_ifs
    exacts [size.keyA.proj_comp copy, size.keyB.proj_comp copy]

namespace Turns

/-- The parties alternate, the party `first` begins, and turn `e` runs the algorithm `A e`. -/
@[simps -fullyApplied count speaker announce]
def alternating (first : Bool) (A : ∀ e : Fin (k + 2), TurnInput n k e → QueryAlg W.Query W.Answer (Str n)) :
    Turns W (Str n) (Str n) where
  count := k + 2
  speaker e := if Even e then first else !first
  program e coins sent := if h : e < k + 2 then A ⟨e, h⟩ (coins, fun j => sent.getD j 0) else .ret 0
  announce e output := if e < k then output else 0
  init := 0

section
variable {first : Bool} {A : ∀ e : Fin (k + 2), TurnInput n k e → QueryAlg W.Query W.Answer (Str n)}

theorem atMost_alternating {m : ℕ} (few : ∀ e x, (A e x).AtMost m) : (alternating first A).AtMost m := fun e _ _ => by
  by_cases real : e < k + 2 <;> simp [alternating, real, few]

theorem within_alternating {θ : ℕ} (shallow : ∀ e x, (A e x).Within (Forest.CutOff θ)) :
    (alternating first A).Within θ := fun e _ _ => by
  by_cases real : e < k + 2 <;> simp [alternating, real, shallow]

end

/-- An eavesdropper on the turns guesses a bit from the messages of the protocol. -/
def guessBit (E : List (Str n) → QueryAlg W.Query W.Answer (Str n)) (O : W.Query → W.Answer) (view : Fin k → Str n) :
    Bool :=
  (E (.ofFn view ++ [0, 0])).run O = 1

variable {A : ∀ e : Fin (P.messages + 2), TurnInput n P.messages e → QueryAlg W.Query W.Answer (Str n)}
  {O : W.Query → W.Answer} (computes : ∀ e x, (A e x).run O = turnOutput P e x.1 (.ofFn x.2)) (first : Bool)
include computes

theorem run_program {e : ℕ} (real : e < P.messages + 2) (coins : Str n) {sent : List (Str n)}
    (length : sent.length = e) :
    ((alternating first A).program e coins sent).run O = turnOutput P e coins (sent.take P.messages) := by
  simp only [alternating, dite_eq_left real, computes]
  congr 1
  refine List.ext_getElem (by simp [length, min_comm]) fun j _ lt => ?_
  simp [(lt_min_iff.1 (List.length_take ▸ lt)).2]

theorem play_messages (c : Bool → Str n) {e : ℕ} (le : e ≤ P.messages) :
    ((alternating first A).play O c e).1 = P.history (c first) (c !first) e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    have lt : e < P.messages := le
    rw [play, ih lt.le, run_program computes first (by omega) _ (P.history_length ..),
      List.take_of_length_le (by simpa using lt.le)]
    by_cases turn : Even e <;> simp [turnOutput, Protocol.history, Protocol.next, ← Nat.even_iff, lt, turn]

/-- The turns give the transcript and the keys of the protocol. -/
theorem play_alternating (c : Bool → Str n) :
    let sent := P.transcript (c first) (c !first)
    (alternating first A).play O c (P.messages + 2) =
      (sent ++ [0, 0], fun party _ => (if party = first then P.keyA else P.keyB) (c party) sent) := by
  intro sent
  have length : sent.length = P.messages := P.history_length ..
  have messages : ((alternating first A).play O c P.messages).1 = sent := play_messages computes first c le_rfl
  simp only [play, messages]
  rw [run_program computes first (by omega) _ length, run_program computes first (by omega) _ (by simp [length])]
  refine Prod.ext (by simp) (funext fun party => ?_)
  by_cases turn : Even P.messages <;> cases first <;> cases party <;>
    simp [turnOutput, Nat.even_add_one, turn, List.take_left' length, List.take_of_length_le length.le]

/-- So an eavesdropper who falls short by little on the turns has a key of the protocol almost as often as the parties
agree. It is the key of the first speaker if `first = true`, and otherwise that of the second. -/
theorem le_shortfall [NeZero n] (uniform : P.secretA = unif _ ∧ P.secretB = unif _)
    (E : List (Str n) → QueryAlg W.Query W.Answer (Str n)) :
    1 - P.error - ((execution P).pr fun o => guessBit E O o.view = if first then o.bob else o.alice) ≤
      (alternating first A).shortfall E O := by
  let coins (secrets : Str n × Str n) (party : Bool) := if party = first then secrets.1 else secrets.2
  have fair : law coins = unif _ := law_bijective <| Function.bijective_iff_has_inverse.2
    ⟨fun c => (c first, c !first), fun _ => by simp [coins],
      fun c => by ext1 party; cases first <;> cases party <;> rfl⟩
  rw [shortfall_eq, ← fair, ← error_execution, error, ← Law.pr_not, execution, uniform.1, uniform.2]
  simp only [alternating_count, play_alternating computes, pr_law, pr_unif_prod, Law.pr_bind, Law.pr_map]
  apply sub_le_sub <;> refine Law.ex_mono _ fun a => Law.pr_mono _ fun b => ?_
  · have same_bit : ∀ x y : F2, (x = 1 ↔ y = 1) ↔ x = y := by decide
    cases first <;> simp +contextual [coins, same_bit]
  · cases first <;> simp +contextual [coins, guessBit, Protocol.ofFn_view, funext_iff]

end Turns
end WalkingOut.Oracle
