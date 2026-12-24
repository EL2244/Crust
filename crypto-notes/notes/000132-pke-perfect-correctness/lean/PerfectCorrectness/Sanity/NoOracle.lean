import PerfectCorrectness.KeyAgreement.Runs
import PerfectCorrectness.Relativized
import Shared.Complexity.Classes.OracleClasses
import Shared.Cryptography.Basic
import Shared.Cryptography.ExtraGates.Indist
import Shared.Probability.Part

/-!
# With an oracle that says nothing, the relativized machines and circuits are the ordinary ones

So, for this oracle, the encryption of Theorem 5.1 meets the hypothesis of Theorem 4.3, and the commitments, encryption and
key agreement that Theorem 4.3 concludes are of the kind that Theorem 5.1 rules out.
-/

noncomputable section
namespace PerfectCorrectness
open Complexity Cryptography Filter

/-- The oracle whose answer is always 0. -/
def noOracle : Oracle := fun _ => false

/-! ## Circuits and machines -/

theorem hasCircWith_noOracle {X Y : Type} [Bits X] [Bits Y] {f : X → Y} {S : ℕ} :
    HasCircWith noOracle.gates f S ↔ HasCirc f S := by
  have plain {n : ℕ} {W : Set (X → F2)} (h : AddGatesWith noOracle.gates (inputs X) n W) :
      ∃ k ≤ n, AddGates (inputs X) k W := by
    induction h with
    | start => exact ⟨0, le_rfl, .start⟩
    | gate op _ ha hb ih =>
      obtain ⟨k, le, ih⟩ := ih
      exact ⟨k + 1, by omega, ih.gate op ha hb⟩
    | extra w _ g a neg before hg _ ih =>
      obtain ⟨k, le, ih⟩ := ih
      rw [Set.insert_eq_of_mem (before.subset (.inr ⟨0, funext fun _ => (hg.2 _).symm⟩))]
      exact ⟨k, by omega, ih⟩
  exact ⟨fun ⟨n, small, W, h, out⟩ => let ⟨k, le, h⟩ := plain h; ⟨k, le.trans small, W, h, out⟩, HasCirc.with⟩

theorem indistWith_noOracle {X : Type} [Bits X] {μ ν : Law X} {S : ℕ} {ε : ℝ} :
    IndistWith noOracle.gates S ε μ ν ↔ μ ≈[S, ε] ν := by
  simp only [IndistWith, Indist, hasCircWith_noOracle]

theorem polyTimeWith_noOracle {α β : Type} [Coded α] [Coded β] {f : α → β} : PolyTimeWith noOracle f ↔ PolyTime f := by
  refine ⟨fun h => (h.oTime.ptime (.const false)).polyTime, fun h => ?_⟩
  refine ⟨⟨fun _ => 0, fun _ _ => [], fun a _ => f a⟩, ⟨?_, ?_, ?_, 0, nofun⟩, rfl, 0, fun _ => le_rfl⟩
  exacts [(PTime.const _).polyTime, (PTime.const _).polyTime, (h.ptime.pull Prod.fst PTime.self.fst).polyTime]

variable {α : Type} [Coded α] {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)]

theorem efficient_noOracle {f : ∀ a, X a → Y a} : noOracle.Efficient f ↔ Efficient f :=
  polyTimeWith_noOracle.trans ⟨fun h => (PTime.of_encode h.ptime).polyTime, fun h => (PolyTime.ptime h).encode.polyTime⟩

theorem samplable_noOracle {μ : ∀ a, Law (Y a)} : noOracle.Samplable μ ↔ Samplable μ := by
  simp only [Oracle.Samplable, Samplable, polyTimeWith_noOracle, efficient_noOracle]

theorem ppt_noOracle {X Y : ℕ → Type} [∀ n, Coded (X n)] [∀ n, Coded (Y n)] {f : ∀ n, X n → Law (Y n)} :
    noOracle.PPT f ↔ PPT f := samplable_noOracle

/-! ## Primitives -/

theorem faultyEncryptionExists_of_noOracle {s : ℕ → ℕ} (h : noOracle.HasEncryption (fun n => 1 / 2 ^ n) (AtSize s)) :
    FaultyEncryptionExists (AtSize s) := by
  obtain ⟨p, k, c, E, gen, encrypt, decrypt, correct, secure⟩ := h
  have hE : Encryption.IsEfficient E := ⟨samplable_noOracle.1 gen, ppt_noOracle.1 encrypt, efficient_noOracle.1 decrypt⟩
  refine ⟨p, k, fun _ => 0, c,
    fun n => ⟨(E n).gen, fun pk x => (E n).enc pk (x 0), fun sk c => ((E n).dec sk c).map fun x _ => x⟩,
    by efficient, ⟨hE.gen, by efficient [hE.enc.call₂], by efficient [hE.dec.call₂]⟩, ?_, secure.mono fun n secure x y => ?_⟩
  · filter_upwards [correct, eventually_ge_atTop 2] with n correct two x
    have small : (1 : ℝ) / 2 ^ n ≤ 1 / 4 := by
      simpa using one_div_natCast_le (S := 4) (by decide) (Nat.pow_le_pow_right two_pos two)
    refine ((correct (x 0)).trans small).trans' (Law.ex_mono _ fun keys => Law.pr_mono _ fun c wrong right => wrong ?_)
    simp [right, funext_iff, Fin.forall_fin_one]
  · have hides := indistWith_noOracle.1 secure
    change ((E n).view fun _ => x 0) ≈[_, _] (E n).view fun _ => y 0
    rcases F2.eq_zero_or_one (x 0) with hx | hx <;> rcases F2.eq_zero_or_one (y 0) with hy | hy <;> rw [hx, hy]
    exacts [(Indist.refl _).mono le_rfl hides.nonneg, hides, hides.symm, (Indist.refl _).mono le_rfl hides.nonneg]

theorem CommitmentExists.noOracle (h : CommitmentExists) : noOracle.HasCommitment := by
  obtain ⟨r, m, commit, hr, efficient, binding, hides⟩ := h
  exact ⟨r, m, commit, polyTimeWith_noOracle.2 hr, efficient_noOracle.2 efficient, .of_forall binding,
    Polynomially.imp hides (.of_forall fun _ _ _ => indistWith_noOracle.2)⟩

theorem PerfectEncryptionExists.noOracle (h : PerfectEncryptionExists) :
    noOracle.HasEncryption (fun _ => 0) Polynomially := by
  obtain ⟨p, k, c, E, hE, correct, secure⟩ := h (fun _ => 1) (by efficient)
  refine ⟨p, k, c,
    fun n => ⟨(E n).gen, fun pk x => (E n).enc pk fun _ => x, fun sk c => ((E n).dec sk c).map fun x : Str 1 => x 0⟩,
    samplable_noOracle.2 hE.gen, ppt_noOracle.2 (by efficient [hE.enc.call₂]),
    efficient_noOracle.2 (by efficient [hE.dec.call₂]), .of_forall fun n x => ?_,
    secure.imp (.of_forall fun n S ε secure => indistWith_noOracle.2 ?_)⟩
  · exact (correct n fun _ => x).trans'
      (Law.ex_mono _ fun keys => Law.pr_mono _ fun c wrong right => wrong (by simp [right]))
  · exact secure (fun _ _ => 0) (fun _ _ => 1) (IsProj.const _).hasCirc (IsProj.const _).hasCirc

theorem PerfectKeyAgreementIn.noOracle {μ : ℕ → ℕ} (h : PerfectKeyAgreementIn μ) : noOracle.HasPerfectKeyAgreement := by
  obtain ⟨a, b, m, P, hP, -, correct, secure⟩ := h (fun _ => 1) (by efficient)
  have hQ := KeyAgreement.isEfficient_mapKey (f := fun _ (k : Str 1) => k 0) hP (by efficient)
  have error (n) := (KeyAgreement.error_mapKey fun k : Str 1 => k 0).trans_eq (correct n)
  refine ⟨a, b, m, fun n => KeyAgreement.mapKey (P n) fun k => k 0,
    samplable_noOracle.2 hQ.secretA, samplable_noOracle.2 hQ.secretB, polyTimeWith_noOracle.2 hQ.messages,
    efficient_noOracle.2 hQ.sayA, efficient_noOracle.2 hQ.sayB, efficient_noOracle.2 hQ.keyA, efficient_noOracle.2 hQ.keyB,
    .of_forall fun n => (error n).antisymm (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..),
    secure.imp (.of_forall fun n S ε secure => indistWith_noOracle.2 ?_)⟩
  have hidden := (KeyAgreement.keyHidden_of_secure secure).mapKey (.apply 0) (law_apply 0)
  exact (KeyAgreement.secure_of_keyHidden hidden).mono le_rfl (by linarith [correct n, error n])

theorem noOracle_hasInjectiveOneWayFunction : noOracle.HasInjectiveOneWayFunction ↔
    ∃ (m : ℕ → ℕ) (f : ∀ n, Str n → Str (m n)),
      Efficient f ∧ (∀ᶠ n in atTop, Function.Injective (f n)) ∧ Polynomially fun n => OneWay (f n) := by
  simp only [Oracle.HasInjectiveOneWayFunction, efficient_noOracle, hasCircWith_noOracle]
  rfl

end PerfectCorrectness
