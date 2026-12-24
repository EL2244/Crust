import Deniable.Sanity

/-!
# One more test: deniable encryption gives key agreement

The conclusion of the main theorem cannot be had cheaply, for instance by hiding a shared secret in the reference string. Any
protocol for one bit that meets the definitions lets two strangers agree on a key, with no trusted party. The main theorem does
not use this.
-/

set_option synthInstance.maxSize 4000

noncomputable section
namespace Deniable
open Complexity Cryptography Filter

namespace Protocol
variable (P : Protocol 1)

/-- Each message repeats the reference string and the transcript so far, with zeros for what is still to come. -/
abbrev Record : Type := Str P.crs × Str P.first × Str P.second × Str P.third

/-- Alice draws the reference string herself, and sends Bob a random bit. -/
def agreement : Cryptography.Protocol (F2 × Str P.crs × Str P.sender) (Str P.receiver) P.Record F2 where
  secretA := (unif F2).prod (P.setup.prod (unif _))
  secretB := unif _
  messages := 3
  sayA a t :=
    let μ₂ := (t.getD 1 0).2.2.1
    (a.2.1, P.message₁ a.2.1 a.2.2, μ₂, if t.length = 0 then 0 else P.message₃ a.2.1 a.2.2 (fun _ => a.1) μ₂)
  sayB r t :=
    let v := t.getD 0 0
    (v.1, v.2.1, P.message₂ v.1 r v.2.1, 0)
  keyA a _ := a.1
  keyB r t := P.decrypt (t.getD 2 0).1 r (t.getD 2 0).2 0

/-- The three messages, computed from the last. -/
def stages (v : P.Record) : Fin 3 → P.Record := ![(v.1, v.2.1, 0, 0), (v.1, v.2.1, v.2.2.1, 0), v]

theorem isProj_stages : IsProj P.stages := .pi fun i => by fin_cases i <;> dsimp [stages] <;> fun_prop

attribute [local simp] Cryptography.Protocol.view Cryptography.Protocol.transcript Cryptography.Protocol.history
  Cryptography.Protocol.next

theorem session_agreement :
    P.agreement.session = (unif F2).bind fun b => (P.overheard fun _ => b).map fun v => (P.stages v, b) := by
  have view (b crs s r) : P.agreement.view (b, crs, s) r = P.stages (crs, P.transcript crs s r fun _ => b) :=
    funext fun (i : Fin 3) => by fin_cases i <;> simp [agreement, stages, transcript]
  exact (unif F2).bind_congr fun b => P.setup.bind_congr fun crs => (unif _).bind_congr fun s => (unif _).bind_congr fun r =>
    congrArg (fun v => Law.pure (v, b)) (view b crs s r)

theorem error_agreement : P.agreement.error ≤ P.error := by
  have key (b crs s r) : P.agreement.keyB r (P.agreement.transcript (b, crs, s) r) =
      P.decrypt crs r (P.transcript crs s r fun _ => b) 0 := by simp [agreement, transcript]
  change ((unif F2).ex fun b => P.setup.ex fun crs => (unif _).ex fun s => (unif _).pr fun r =>
    b ≠ P.agreement.keyB r (P.agreement.transcript (b, crs, s) r)) ≤ _
  simp only [key]
  rw [error, unif_prod]
  exact (unif F2).ex_le_const fun b => P.setup.ex_mono fun crs => (unif _).ex_mono fun s => (unif _).pr_mono
    (E := fun r => b ≠ P.decrypt crs r (P.transcript crs s r fun _ => b) 0)
    (E' := fun r => ∃ m, P.decrypt crs r (P.transcript crs s r m) ≠ m)
    fun r fails => ⟨fun _ => b, fun same => fails (congrFun same 0).symm⟩

end Protocol

variable {P : ℕ → Protocol 1}

theorem IsEfficient.agreement (efficient : IsEfficient P) : Cryptography.Protocol.IsEfficient fun n => (P n).agreement := by
  obtain ⟨_, _, _, _, _, _⟩ := efficient.lengths (PTime.const 1).polyTime
  have h₀ := samplable_iff.1 efficient.setup
  have h₁ := efficient_iff.1 efficient.message₁
  have h₂ := efficient_iff.1 efficient.message₂
  have h₃ := efficient_iff.1 efficient.message₃
  have h₄ := efficient_iff.1 efficient.decrypt
  simp only at h₁ h₂ h₃ h₄
  obtain ⟨b, hb, le⟩ : Bounded enc fun n => (P n).Record := by ptime
  obtain ⟨c, hc⟩ := polyBounded_of_pbound hb
  refine ⟨samplable_iff.2 ?_, samplable_iff.2 ?_, (PTime.const 3).polyTime,
    ⟨c, fun n m => (codeLength_eq m).trans_le ((le n m).trans (hc n))⟩,
    efficient_iff.2 ?_, efficient_iff.2 ?_, efficient_iff.2 ?_, efficient_iff.2 ?_⟩
  all_goals
    simp only [Protocol.agreement, Function.uncurry]
    ptime

/-- **Deniable encryption of one bit gives key agreement in three messages.** -/
theorem Bideniable.keyAgreement (h : Bideniable P) (efficient : IsEfficient P) (correct : Correct P) :
    KeyAgreementIn (fun _ => 3) Polynomially := by
  have hidden : Indistinguishable (X := fun n => (Fin 3 → (P n).Record) × F2)
      (fun n => (unif F2).bind fun b => ((P n).overheard fun _ => b).map fun v => ((P n).stages v, b))
      fun n => (((P n).overheard 0).map (P n).stages).prod (unif F2) :=
    .trans (ν := fun n => (unif F2).bind fun b => ((P n).overheard 0).map fun v => ((P n).stages v, b))
      (.bind (fun _ => unif F2) fun b _ => (h.secret (fun n _ => b n) fun _ => 0).map
        (f := fun n v => ((P n).stages v, b n)) (.of_isProj fun n => (P n).isProj_stages.prodMk (.const _)))
      (.of_eq fun n => Law.bind_comm (unif F2) ((P n).overheard 0) fun b v => .pure ((P n).stages v, b))
  obtain ⟨_, _, _, _, _, _⟩ := efficient.lengths (PTime.const 1).polyTime
  refine .of_protocol efficient.agreement (fun _ => le_rfl) fun c => ?_
  filter_upwards [hidden (c + 1), correct.polynomially c, eventually_ge_atTop 2] with n hidden correct large
  refine ⟨(P n).error_agreement.trans correct, ?_⟩
  rw [Cryptography.Protocol.Secure, Protocol.session_agreement]
  refine (Indist.pseudorandomGiven hidden).mono (Nat.pow_le_pow_right (by omega) c.le_succ) ?_
  have two : (2 : ℝ) ≤ n := by exact_mod_cast large
  have pos : (0 : ℝ) < (n : ℝ) ^ c := by positivity
  push_cast
  rw [← add_div, div_le_div_iff₀ (by positivity) pos, pow_succ]
  nlinarith only [two, pos]

end Deniable
