import Shared.Cryptography.PublicKey.Guessing
import Shared.Cryptography.PublicKey.ProtocolOperations
import Shared.Cryptography.PublicKey.Voting
import Shared.Cryptography.Strings

/-! # Removing the errors of a key agreement -/

noncomputable section
namespace Cryptography
open Complexity Filter Shared

namespace Protocol
variable {A B M : Type} [Zero M] (P : Protocol A B M F2) (ι : Type) [Fintype ι] {S : ℕ} {ε γ : ℝ}

/-- The parties run many copies. Alice sends a fresh bit, masked by each of her keys, and Bob takes the majority. -/
abbrev vote : Protocol ((ι → A) × F2) (ι → B) ((ι → M) × (ι → F2)) F2 :=
  (P.copies fun k : ι → F2 => k).thenSend (unif F2) (fun m k i => k i + m) (fun m _ => m)
    fun y k => majority fun i => y i + k i

theorem error_vote (h : P.error ≤ 1 / 2 - γ) (hγ : 0 ≤ γ) :
    (P.vote ι).error ≤ Real.exp (-(2 * Fintype.card ι * γ ^ 2)) := by
  rw [error_eq_outcome, outcome_thenSend, outcome_copies, Law.pr_bind]
  have cancel (a b m : F2) : a + m + b ≠ m → a ≠ b := by decide +revert
  exact Law.ex_le_const _ fun m => le_trans (Law.pr_mono (P.outcome.iid ι) fun _ => Ne.symm) <|
    Voting.pr_wrong P.outcome (fun r => r.2.1 + m + r.2.2) hγ ((Law.pr_mono _ fun _ => cancel _ _ m).trans h)

variable {P} in
theorem Secure.vote [Bits M] (h : P.Secure S ε) : (P.vote ι).Secure S (Fintype.card ι * ε + Fintype.card ι * ε) := by
  let layout (v : ι → (Fin P.messages → M) × F2) (j : Fin (P.vote ι).messages) : (ι → M) × (ι → F2) :=
    (P.copies fun k : ι → F2 => k).extendView (fun j i => (v i).1 j) (fun i => (v i).2) j
  have proj : IsProj layout := .pi fun j => by
    simp only [layout, extendView]
    split_ifs <;> fun_prop
  let ideal := (((P.session.map Prod.fst).prod (unif F2)).iid ι).map layout
  refine Indist.pseudorandomGiven (μ := ideal) ?_
  rw [session_eq_outcome, outcome_thenSend, outcome_copies,
    show ideal.prod (unif F2) = _ from ideal.bind_comm (unif F2) fun v m => .pure (v, m), Law.bind_map]
  refine Indist.bind (unif F2) fun m => ?_
  have masked := ((PseudorandomGiven.one_time_pad h m).iid ι).map_proj (proj.prodMk (.const m))
  rw [session_eq_outcome, Law.map_map, Law.iid, Law.pi_map] at masked
  exact masked

end Protocol

variable {L : Level} [L.IsStandard] {A B M : ℕ → Type} [∀ n, Coded (A n)] [∀ n, Coded (B n)] [∀ n, Coded (M n)]
  [∀ n, Bits (M n)] [∀ n, Coded (Idx (M n))] {P : ∀ n, Protocol (A n) (B n) (M n) F2} {q R : ℕ → ℕ}

/-- **Removing errors,** with at most two more messages. It is enough that the keys agree noticeably more often than half
the time. -/
theorem KeyAgreementIn.of_noticeable (efficient : Protocol.IsEfficient P) (few : ∀ n, (P n).messages + 2 ≤ R n)
    (hq : PolyBounded q) (correct : ∀ᶠ n in atTop, 0 < q n ∧ (P n).error ≤ 1 / 2 - 1 / q n)
    (secure : L fun n => (P n).Secure) (hM : PSpace enc M := by ptime) : KeyAgreementIn R L := by
  obtain ⟨r, hr, small⟩ := Voting.exists_trials L hq (correct.mono fun _ h => h.1)
  obtain ⟨a, b, m, Q, h, same⟩ := efficient.on_strings hM
  obtain ⟨x, hx, -⟩ := (samplable_iff.1 h.secretA).exists_ptime
  have hm : PTime enc m := h.sayA.length (hx.pair .nil)
  have poly := polyBounded_of_pbound hr.pbound
  have hides : L fun n => ((Q n).vote (Fin (r n))).Secure := Level.of_reduces secure <|
    .linear (by monotonic) (by monotonic) (.const 1) (.const 0) (poly.add poly) <|
    .of_forall fun n _ _ _ h => (((same n).2.2 _ _ h).vote _).mono (by omega) (by simp [add_mul])
  refine .of_protocol (P := fun n => (Q n).vote (Fin (r n))) ?_ (fun n => ?_)
    (Level.imp (Level.and small hides (by monotonic) (by monotonic)) (by monotonic) (correct.mono fun n correct S ε h =>
      ⟨((Q n).error_vote _ ((same n).2.1.trans_le correct.2) (by positivity)).trans ?_, h.2⟩))
  · exact (h.copies hr (by efficient)).thenSend (by efficient) (by efficient) (by efficient)
      (by dsimp only [majority]; efficient) (by ptime) (by ptime) (by ptime)
  · have := few n
    have := (same n).1
    simp only
    omega
  · simpa only [Fintype.card_fin] using h.1

theorem KeyAgreementExists.of_noticeable (efficient : Protocol.IsEfficient P) (hq : PolyBounded q)
    (correct : ∀ᶠ n in atTop, 0 < q n ∧ (P n).error ≤ 1 / 2 - 1 / q n) (secure : L fun n => (P n).Secure)
    (hM : PSpace enc M := by ptime) : KeyAgreementExists L :=
  ⟨_, .of_noticeable efficient (fun _ => le_rfl) hq correct secure hM⟩

end Cryptography
