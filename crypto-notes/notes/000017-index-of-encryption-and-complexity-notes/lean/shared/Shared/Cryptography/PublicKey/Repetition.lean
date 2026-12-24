import Shared.Cryptography.PublicKey.Voting
import Shared.Cryptography.Strings

/-! # Independent copies of an encryption scheme: long messages, and fewer errors -/

noncomputable section
namespace Cryptography
open Complexity Filter Shared

namespace Encryption
variable {PK SK M M' C ι : Type} [Fintype ι] {S : ℕ} {ε δ γ : ℝ}

/-- Copy `i` has its own keys and encrypts `split m i`. The receiver puts the results together with `join`. -/
def copies (E : Encryption PK SK M C) (split : M' → ι → M) (join : (ι → Option M) → M') :
    Encryption (ι → PK) (ι → SK) M' (ι → C) where
  gen := (E.gen.iid ι).map fun k => (fun i => (k i).1, fun i => (k i).2)
  enc pk m := Law.pi fun i => E.enc (pk i) (split m i)
  dec sk c := some (join fun i => E.dec (sk i) (c i))

/-- The result of decrypting an encryption of `m`. -/
def received (E : Encryption PK SK M C) (m : M) : Law (Option M) := E.gen.bind fun k => (E.enc k.1 m).map (E.dec k.2)

theorem correct_iff {E : Encryption PK SK M C} : E.Correct δ ↔ ∀ m, (E.received m).pr (· ≠ some m) ≤ δ := .rfl

section
variable (E : Encryption PK SK M C) (split : M' → ι → M) (join : (ι → Option M) → M') (m : M')

theorem received_copies :
    (E.copies split join).received m = (Law.pi fun i => E.received (split m i)).map fun y => some (join y) := by
  simp only [received, Law.pi_bind, Law.pi_map]
  rfl

theorem view_copies : ((E.copies split join).view fun _ => m) =
    (Law.pi fun i => E.view fun _ => split m i).map fun v => (fun i => (v i).1, fun i => (v i).2) := by
  simp only [view, Law.pi_bind, Law.pi_map]
  rfl

variable {E} in
theorem Hides.copies [Bits PK] [Bits C] (h : E.Hides S ε) : (E.copies split join).Hides S (Fintype.card ι * ε) := by
  intro m m'
  rw [view_copies, view_copies]
  exact ((Indist.pi fun i => h (split m i) (split m' i)).map_proj (by fun_prop)).mono le_rfl (by simp)

end

variable (ι) in
/-- Encrypt a string bit by bit. -/
abbrev bitwise (E : Encryption PK SK F2 C) : Encryption (ι → PK) (ι → SK) (ι → F2) (ι → C) :=
  E.copies (fun m => m) fun y i => (y i).getD 0

variable (ι) in
/-- Encrypt a bit many times, and decrypt by majority. -/
abbrev vote (E : Encryption PK SK F2 C) : Encryption (ι → PK) (ι → SK) F2 (ι → C) :=
  E.copies (fun m _ => m) fun y => majority fun i => (y i).getD 0

theorem Correct.bitwise {E : Encryption PK SK F2 C} (h : E.Correct δ) : (E.bitwise ι).Correct (Fintype.card ι * δ) := by
  refine correct_iff.2 fun m => ?_
  rw [received_copies, Law.pr_map]
  refine le_trans (Law.pr_mono _ fun y wrong => ?_) (Law.pr_exists_le_card_mul_const _
    (E := fun i (y : ι → Option F2) => y i ≠ some (m i))
    fun i => (Law.pr_pi_apply (fun i => E.received (m i)) i (· ≠ some (m i))).trans_le (correct_iff.1 h (m i)))
  by_contra! right
  exact wrong (by simp [right])

theorem Correct.vote {E : Encryption PK SK F2 C} (h : E.Correct (1 / 2 - γ)) (hγ : 0 ≤ γ) :
    (E.vote ι).Correct (Real.exp (-(2 * Fintype.card ι * γ ^ 2))) := by
  refine correct_iff.2 fun m => ?_
  rw [received_copies, Law.pr_map]
  have one : (E.received m).pr (·.getD 0 ≠ m) ≤ 1 / 2 - γ :=
    (correct_iff.1 h m).trans' (Law.pr_mono _ fun y wrong right => wrong (congrArg (Option.getD · 0) right))
  exact (Voting.pr_wrong (ι := ι) _ _ hγ one).trans' (Law.pr_mono _ fun y wrong right => wrong (congrArg some right))

end Encryption

variable {L : Level} [L.IsStandard] {PK SK C : ℕ → Type} [∀ n, Coded (PK n)] [∀ n, Coded (SK n)] [∀ n, Coded (C n)]
  {E : ∀ n, Encryption (PK n) (SK n) F2 (C n)} {q r : ℕ → ℕ}

theorem Encryption.IsEfficient.bitwise (h : Encryption.IsEfficient E) (hr : PTime Coded.enc r) :
    Encryption.IsEfficient fun n => (E n).bitwise (Fin (r n)) := by
  constructor <;> dsimp only [Encryption.bitwise, copies] <;> efficient [h.gen.call, h.enc.call₂, h.dec.call₂]

theorem Encryption.IsEfficient.vote (h : Encryption.IsEfficient E) (hr : PTime Coded.enc r) :
    Encryption.IsEfficient fun n => (E n).vote (Fin (r n)) := by
  constructor <;> dsimp only [Encryption.vote, copies, majority] <;> efficient [h.gen.call, h.enc.call₂, h.dec.call₂]

section
variable [∀ n, Bits (PK n)] [∀ n, Bits (C n)]

omit [∀ n, Coded (PK n)] [∀ n, Coded (SK n)] [∀ n, Coded (C n)] in
theorem Encryption.hides_vote (hides : L fun n => (E n).Hides) (hr : PolyBounded r) :
    L fun n => ((E n).vote (Fin (r n))).Hides :=
  Level.of_reduces hides <| .linear (by monotonic) (by monotonic) (.const 1) (.const 0) hr <|
    .of_forall fun _ _ _ _ h => (h.copies _ _).mono (by omega) (by simp)

/-- **Removing errors.** It is enough that decryption is right noticeably more often than half the time. -/
theorem EncryptionExists.of_noticeable [∀ n, Coded (Idx (PK n))] [∀ n, Coded (Idx (C n))]
    (efficient : Encryption.IsEfficient E) (hq : PolyBounded q)
    (correct : ∀ᶠ n in atTop, 0 < q n ∧ (E n).Correct (1 / 2 - 1 / q n)) (hides : L fun n => (E n).Hides)
    (hPK : PSpace enc PK := by ptime) (hC : PSpace enc C := by ptime) (short : Bounded enc PK := by ptime) :
    EncryptionExists L := by
  obtain ⟨r, hr, small⟩ := Voting.exists_trials L hq (correct.mono fun _ h => h.1)
  refine .of_scheme (efficient.vote hr) <| Level.imp
    (Level.and small (Encryption.hides_vote hides (polyBounded_of_pbound hr.pbound)) (by monotonic) (by monotonic))
    (by monotonic) (correct.mono fun n correct S ε h => ⟨(correct.2.vote (by positivity)).mono ?_, h.2⟩)
  simpa only [Fintype.card_fin] using h.1

end

/-- **Long messages.** Encryption of one bit gives encryption of strings of any polynomial length. -/
theorem EncryptionExists.long_messages (h : EncryptionExists L) (hr : PTime enc r) :
    ∃ (p s c : ℕ → ℕ) (E : ∀ n, Encryption (Fin (r n) → Str (p n)) (Fin (r n) → Str (s n)) (Str (r n))
      (Fin (r n) → Str (c n))), PTime enc p ∧ PTime enc s ∧ PTime enc c ∧ Encryption.IsEfficient E ∧
      L fun n S ε => (E n).Correct ε ∧ (E n).Hides S ε := by
  obtain ⟨p, s, c, E, efficient, secure⟩ := h
  obtain ⟨k, hk, -⟩ := (samplable_iff.1 efficient.gen).exists_ptime
  exact ⟨p, s, c, _, (PSample.pure hk.fst).length, (PSample.pure hk.snd).length,
    (efficient.enc.call₂ .self hk.fst (.const 0)).length, efficient.bitwise hr, Level.of_reduces secure <|
      .linear (by monotonic) (by monotonic) (.const 1) (.const 0) (polyBounded_of_pbound hr.pbound) <|
      .of_forall fun _ _ _ _ h => ⟨h.1.bitwise.mono (by simp), (h.2.copies _ _).mono (by omega) (by simp)⟩⟩

end Cryptography
