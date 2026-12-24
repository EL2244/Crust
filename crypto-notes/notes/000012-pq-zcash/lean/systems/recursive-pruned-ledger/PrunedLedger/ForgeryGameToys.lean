import PrunedLedger.ForgeryBoundLemmas
import PrunedLedger.StampPaymentToy
/-! Runs that fix what the forgery games ask -/
namespace PrunedLedger.LedgerResults
open M M.ForgeryGame
open scoped BigOperators
/-- with a verifier that accepts everything, an exported key is forged on every seed -/
theorem forgery_broken_signer (H : Hash Nat) (S : Scheme Nat) (G : Tokens) (v : ∀ k m t, S.ver k m t = true) {n : Nat}
    (enc : Unit ⊕ Unit → List Nat) (sd : Fin 1 → Fin n) :
    forges H S G enc sd (.use 0 () .pub fun _ => .out 0 () false 0 0 0) [] [] [] = true := by
  simp [forges, vf, v, Op.log]
/-- a hash that returns its first argument -/
def first : Hash Nat := fun _ a => a.headD 0
/-- one guess at a tag -/
def guess : Adv 1 Unit Unit := .try 0 () 1 fun _ => .stop
/-- The bound of device_forgery is met with equality: every advantage is 0, and one guess succeeds with chance q/n. -/
theorem forgery_guess (S : Scheme Nat) (G : Tokens) : let enc : Unit ⊕ Unit → List Nat := fun _ => []
    (guess.Lim 1 (fun _ => []) 1 ∧ ¬ guess.Lim 1 (fun _ => []) 0) ∧ (∀ a i b, advEuf first S G 2 enc a guess i b = 0) ∧
    (∀ a γ, adv1 first S G 2 enc a guess γ = 0 ∧ adv2 first S G 2 enc a guess γ = 0) ∧
    (∀ a i, adv3 first S G 2 enc a guess i = 0) ∧
    𝔼 sd : Fin 1 → Fin 2, ind (forges first S G enc sd guess [] [] []) = 1 / 2 := by
  refine ⟨by simp [guess, Adv.Lim], fun a i b => by simp [advEuf, guess, embed, euf, ind], fun a γ => ?_,
    fun a i => by simp [adv3, guess, win, ind], ?_⟩
  · obtain rfl := Subsingleton.elim a 0
    rcases γ with _ | ⟨i, b⟩
    · simp only [adv1, adv2, goal, guess, tries]; decide +kernel
    · simp [adv1, adv2, goal, guess, win, ind]
  · simp only [guess, forges]; decide +kernel
/-- premises of owners_derived_chain on a clean list; an enrolment, a token and a deposit under a host's key, with a wrong place,
a wrong MAC and a spend under a host's key refused; a forgery; a run for an account that was
not enrolled; a theft from four devices whose toy signers anyone can forge -/
theorem authority_examples : type_of% ToySignerRuns.honest ∧ type_of% ToySignerRuns.played ∧ type_of% ToySignerRuns.forged ∧
    type_of% ToySignerRuns.unenrolled ∧ type_of% ToyStampPay.derived ∧ type_of% ToyStampPay.stolen :=
  ⟨ToySignerRuns.honest, ToySignerRuns.played, ToySignerRuns.forged, ToySignerRuns.unenrolled, ToyStampPay.derived, ToyStampPay.stolen⟩
end PrunedLedger.LedgerResults
