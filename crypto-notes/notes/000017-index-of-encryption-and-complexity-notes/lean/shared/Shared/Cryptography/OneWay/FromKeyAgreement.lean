import Shared.Complexity.PolyTime.Calculus.MoreLists
import Shared.Cryptography.OneWay.Sources
import Shared.Cryptography.OneWay.Transcripts
import Shared.Cryptography.PublicKey.Conversions

/-! # Key agreement and public-key encryption imply one-way functions -/

noncomputable section
namespace Cryptography
open Complexity Filter Shared

variable {A B K : ℕ → Type} [∀ n, Coded (A n)] [∀ n, Coded (B n)] [∀ n, Coded (K n)] {m : ℕ → ℕ}

namespace Protocol.IsEfficient
variable {P : ∀ n, Protocol (A n) (B n) (Str (m n)) (K n)}

/-- Given both secrets, the whole conversation can be replayed in polynomial time. -/
theorem efficient_view (h : IsEfficient P) (hm : PTime enc m) : Efficient fun n => Function.uncurry (P n).view := by
  have count := polyTime_iff_ptime.1 h.messages
  refine efficient_iff.2 ((PTime.recurrence (e := ext enc fun n => A n × B n) (n := fun p => (P p.1).messages)
    (σ := fun p i (j : Fin (P p.1).messages) => if j.val < i then (P p.1).view p.2.1 p.2.2 j else fun _ => 0)
    (f := fun p i v j => if j.val = i then (P p.1).next p.2.1 p.2.2 ((List.ofFn v).take i) else v j)
    (by ptime) (fun p i hi => funext fun j => ?_) (by ptime) (by simp only [Nat.not_lt_zero, ite_false]; ptime)
    (by unfold Protocol.next; ptime [h.sayA.call₂, h.sayB.call₂])).congr fun p => funext fun j => (ite_eq_left j.2).symm)
  by_cases hj : j.val = i
  · subst hj
    rw [ite_eq_left (Nat.lt_succ_self _), ite_eq_left rfl]
    refine congrArg ((P p.1).next p.2.1 p.2.2) (((P p.1).history_eq_take_view _ _ hi.le).trans ?_)
    refine List.ext_getElem (by simp) fun l h₁ h₂ => ?_
    have lt : l < j := by simpa using h₁
    simp only [List.getElem_take, List.getElem_ofFn, ite_eq_left lt]
  · rw [ite_eq_right hj]
    exact if_congr (by omega) rfl rfl

theorem samplable_session (h : IsEfficient P) (hm : PTime enc m) : Samplable fun n => (P n).session := by
  have count := polyTime_iff_ptime.1 h.messages
  simp only [Protocol.session, Protocol.transcript_eq_ofFn_view]
  efficient [h.secretA.call, h.secretB.call, h.keyA.call₂, (h.efficient_view hm).call₂]

theorem ptime_messageLength (h : IsEfficient P) : PTime enc m :=
  let ⟨_, ha, _⟩ := (samplable_iff.1 h.secretA).exists_ptime
  have empty : PTime enc fun n => ([] : List (Str (m n))) := PTree.const .nil
  h.sayA.length (ha.pair empty)

end Protocol.IsEfficient

variable {L : Level} [L.IsStandard]

/-- **Key agreement implies one-way functions,** even if the parties sometimes disagree. -/
theorem KeyAgreementExists.oneWayFunctionExists (h : KeyAgreementExists L) : OneWayFunctionExists L := by
  obtain ⟨_, a, b, m, P, fast, -, secure⟩ := h
  have hm := fast.ptime_messageLength
  have count := polyTime_iff_ptime.1 fast.messages
  have session := fast.samplable_session hm
  refine .of_far (ν := fun n => ((P n).session.map Prod.fst).prod (unif F2)) session (by efficient [session.call]) (.const 4) ?_
    (Level.of_reduces secure (.of_imp (by monotonic) (.of_forall fun _ _ _ h => h.2)))
  filter_upwards [Level.polynomially secure (by monotonic) 1, eventually_ge_atTop 4] with n h large
  refine ⟨by decide, le_trans ?_ (P n).half_sub_error_le_statDist⟩
  have small := h.1.trans (one_div_natCast_le (S := 4) (by decide) (by simpa using large))
  push_cast at small ⊢
  linarith

theorem EncryptionExists.oneWayFunctionExists (h : EncryptionExists L) : OneWayFunctionExists L :=
  h.keyAgreementExists.oneWayFunctionExists

end Cryptography
