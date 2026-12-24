import InBand.PrimeGiveBlockWeight
import InBand.PrimeRealGame
import Ledger.IdealToBound
/-! # The added clauses: what each says, and when it forbids nothing -/
namespace PrivacyGame.PrimeInBand
open PrunedLedger Hide
set_option linter.unusedSectionVars false
variable [Dial]
variable {P : Par} {U : Nat}
/-- One owner; Funding (no spend beside a transparent input) -/
def One (_ : Fin U) (l : List (Fin U)) (_ : List Nat) : Bool := ∀ a ∈ l, ∀ b ∈ l, a = b
def Funding (_ : Fin U) (l : List (Fin U)) (info : List Nat) : Bool := l = [] ∨ Dial.tin info = []
/-- a far bound: Last epoch is void -/
theorem Life_far (h : P.last = fun _ => none) (C : Pub (sig U)) (q) : Life P C q := by
  have : ∀ (K : Book (sig U)) i, inTime P K i := fun K i => by cases i <;> simp [inTime, h]
  cases q <;> simp [Life, this]
/-- feemax = w: Fee cap is void -/
theorem Cap_none (h : Dial.cap = fun _ => none) (h' : Dial.top = fun _ => none) (C : Pub (sig U)) (q) : Cap C q := by
  have : ∀ (K : Book (sig U)) i, capped K i := fun K i => by cases i <;> simp [capped, room, h, h']
  cases q <;> simp [Cap, this]
#print axioms Cap_none
/-- if all transparent inputs are A's: no clause, One owner, or One owner and Funding -/
theorem X_foreign (h : ∀ i, funders i = []) : Both (U := U) serves = match Dial.mode with
    | .joint => fun _ _ => true | .whole => Both One | .owned => Both fun a l i => One a l i && Funding a l i := by
  cases e : Dial.mode
  · funext C q; simp [Both, serves, h, e]
  · refine congrArg Both ?_; funext a l i; simp [serves, One, h, e, Fin.ext_iff]
  refine congrArg Both ?_; funext a l i
  have : (∀ x ∈ Dial.tin i, x.2.isSome) ↔ Dial.tin i = [] := ⟨fun g => List.eq_nil_iff_forall_not_mem.2 fun x m => (by
    have := g x m; rw [List.filterMap_eq_nil_iff.1 (h i) x m] at this; cases this), fun g => by simp [g]⟩
  simp only [serves, One, Funding, h, e, this]; rw [Bool.eq_iff_iff]
  simp only [List.nil_append, List.forall_mem_map, Fin.ext_iff, Bool.and_eq_true, decide_eq_true_eq]
  cases l; simp
  exact ⟨fun g => ⟨fun a m => (g.2 nofun a m).1, .inr ((g.2 nofun _ (.head _)).2 trivial)⟩,
    fun g => ⟨nofun, fun _ a m => ⟨g.1 a m, fun _ => g.2.resolve_left nofun⟩⟩⟩
/-- one key an address: Keys is void -/
theorem Keys_fresh (h : Function.Injective Dial.kx) (C : Pub (sig U)) (q) : Keys C q := by
  cases q <;> try rfl
  rename_i i _
  refine decide_eq_true fun d v m => ?_
  cases e : i d <;> rw [e] at m <;> try cases m
  obtain ⟨_, a, b⟩ := mem_kin.1 m; have := h b; have := (List.getElem?_eq_some_iff.1 a).1; omega
#print axioms Keys_fresh
#print axioms Life_far
#print axioms X_foreign
end PrivacyGame.PrimeInBand
