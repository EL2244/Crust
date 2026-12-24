import Shared.Cryptography.OneWay.XorLemma
import Shared.Cryptography.PublicKey.Conversions
import Shared.Cryptography.PublicKey.ProtocolRepetition
import Shared.Cryptography.PublicKey.Repetition

/-!
# Amplifying a scheme that is only weakly secure

Suppose that every attacker guesses the key wrongly with probability at least `1 / q`, while the parties disagree far less
often. The XOR of `n q` keys then looks uniform, and the parties still agree on it three times out of four. A majority vote
removes the remaining errors.
-/

noncomputable section
namespace Cryptography
open Complexity Filter Shared

variable {L : Level} [L.IsStandard] {q : ℕ → ℕ}

/-- Yao's XOR lemma, at a level of security. -/
theorem pseudorandomGiven_xor_of_weak {X : ℕ → Type} [∀ n, Bits (X n)] {μ : ∀ n, Law (X n × F2)} (hq : PolyBounded q)
    (two : ∀ᶠ n in atTop, 2 ≤ q n) (hard : L fun n S _ => Unpredictable (μ n) S (1 - 1 / q n)) :
    L fun n => PseudorandomGiven (xorOfCopies (μ n) (n * q n)) := by
  have mono : Monotonic fun n S _ => Unpredictable (μ n) S (1 - 1 / q n) := fun _ _ _ _ _ h hS _ => h.mono hS le_rfl
  have small : L fun n _ ε => (1 - 2 * (1 / q n : ℝ)) ^ (n * q n) ≤ ε := by
    refine Level.of_le_exp one_pos (two.mono fun n two => ?_)
    have half : (1 / q n : ℝ) ≤ 1 / (2 : ℕ) := one_div_natCast_le two_pos two
    have pos : (0 : ℝ) < q n := Nat.cast_pos.2 (by omega)
    push_cast at half
    calc (1 - 2 * (1 / q n : ℝ)) ^ (n * q n) ≤ Real.exp (-(1 / q n)) ^ (n * q n) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(1 / q n)), one_div_pos.2 pos]) _
      _ = _ := by rw [← Real.exp_nat_mul, Real.rpow_one]; congr 1; push_cast; field_simp
  refine Level.of_reduces (Level.and hard small mono (monotonic_le _)) <|
    .intro_poly (mono.and (monotonic_le _)) (by monotonic) (PolyBounded.id.mul hq) 16 ?_
  filter_upwards [eventually_ge_atTop 2] with n large S le copies ⟨hard, small⟩
  have two : 2 ≤ S := large.trans le
  have double (k : ℕ) : S ^ k + S ^ k ≤ S ^ (k + 1) := by rw [← two_mul, pow_succ']; exact Nat.mul_le_mul_right _ two
  have powers {j k : ℕ} (h : j ≤ k) : S ^ j ≤ S ^ k := Nat.pow_le_pow_right (by omega) h
  have size : (S ^ 2) ^ 2 * (S + 1) + ((S ^ 2) ^ 2 + 2) ^ 3 ≤ S ^ 16 := by
    have h₁ : S + 1 ≤ S ^ 2 := le_trans (by rw [pow_one]; omega) (double 1)
    have h₂ : S ^ 4 + 2 ≤ S ^ 5 := le_trans (Nat.add_le_add_left (two.trans (Nat.le_self_pow (by omega) S)) _) (double 4)
    calc _ = S ^ 4 * (S + 1) + (S ^ 4 + 2) ^ 3 := by rw [← pow_mul]
      _ ≤ S ^ 4 * S ^ 2 + (S ^ 5) ^ 3 := Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.pow_le_pow_left h₂ 3)
      _ ≤ S ^ 15 + S ^ 15 := by rw [← pow_add, ← pow_mul]; exact Nat.add_le_add_right (powers (by omega)) _
      _ ≤ _ := double 15
  refine ((hard.mono size le_rfl).xor (Nat.pow_pos (by omega)) (by positivity) _).pseudorandomGiven.mono le_rfl ?_
  have pos : (0 : ℝ) < S := Nat.cast_pos.2 (by omega)
  have first : (1 / (S ^ 16 : ℕ) : ℝ) ≤ 1 / S := one_div_natCast_le (by omega) (Nat.le_self_pow (by omega) S)
  have second : ((n * q n : ℕ) / (S ^ 2 : ℕ) : ℝ) ≤ 1 / S := by
    rw [Nat.cast_pow, div_le_div_iff₀ (by positivity) pos, one_mul, sq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 copies) pos.le
  rw [Nat.cast_pow] at first
  linarith

/-! ## The XOR of many keys -/

section
variable {A B M PK SK C : Type} {S : ℕ} {ε : ℝ} (N : ℕ)

theorem pr_sum_ne_le {Ω : Type} (μ : Law Ω) (f g : Ω → F2) :
    ((μ.iid (Fin N)).pr fun x => ∑ i, f (x i) ≠ ∑ i, g (x i)) ≤ N * μ.pr fun ω => f ω ≠ g ω := by
  refine le_trans (Law.pr_mono _ fun x ne => ?_) ((Law.pr_exists_le_card_mul_const _
    fun i => (Law.pr_pi_apply (fun _ : Fin N => μ) i fun ω => f ω ≠ g ω).le).trans_eq (by rw [Fintype.card_fin]))
  by_contra! same
  exact ne (Finset.sum_congr rfl fun i _ => same i)

/-- The parties run `N` copies and add up their keys. -/
abbrev Protocol.xor (P : Protocol A B M F2) : Protocol (Fin N → A) (Fin N → B) (Fin N → M) F2 :=
  P.copies fun k : Fin N → F2 => ∑ i, k i

theorem Protocol.error_xor (P : Protocol A B M F2) : (P.xor N).error ≤ N * P.error := by
  rw [error_eq_outcome, outcome_copies]
  exact pr_sum_ne_le N P.outcome (·.2.1) (·.2.2)

theorem Protocol.secure_xor [Bits M] {P : Protocol A B M F2} (h : PseudorandomGiven (xorOfCopies P.session N) S ε) :
    (P.xor N).Secure S ε := by
  rw [xorOfCopies, session_eq_outcome, Law.iid, Law.pi_map] at h
  rw [Secure, session_eq_outcome, outcome_copies]
  exact Indist.map_proj h (f := fun p => (fun j i => p.1 i j, p.2)) (by fun_prop)

/-- `N` independent encapsulations, whose keys are added up. -/
def KEM.xor (E : KEM PK SK C F2) : KEM (Fin N → PK) (Fin N → SK) (Fin N → C) F2 where
  gen := (E.gen.iid (Fin N)).map fun k => (fun i => (k i).1, fun i => (k i).2)
  encaps pk := (Law.pi fun i => E.encaps (pk i)).map fun p => (fun i => (p i).1, ∑ i, (p i).2)
  decaps sk c := some (∑ i, (E.decaps (sk i) (c i)).getD 0)

theorem KEM.error_xor (E : KEM PK SK C F2) : (E.xor N).error ≤ N * E.error := by
  have key := pr_sum_ne_le N (E.gen.bind fun k => (E.encaps k.1).map fun p => (E.decaps k.2 p.1, p.2)) (·.1.getD 0) (·.2)
  simp only [Law.iid, Law.pi_bind, Law.pi_map] at key
  refine le_trans ?_ (key.trans (mul_le_mul_of_nonneg_left ?_ N.cast_nonneg))
  · exact (E.gen.iid (Fin N)).ex_mono fun k =>
      (Law.pi fun i => E.encaps (k i).1).pr_mono fun _ ne eq => ne (congrArg some eq)
  · exact E.gen.ex_mono fun k => (E.encaps k.1).pr_mono fun _ ne eq => ne (congrArg (Option.getD · 0) eq)

theorem KEM.cpa_xor [Bits PK] [Bits C] {E : KEM PK SK C F2} (h : PseudorandomGiven (xorOfCopies E.session N) S ε) :
    (E.xor N).CPA S ε := by
  simp only [xorOfCopies, session, Law.iid, Law.pi_bind, Law.pi_map] at h
  exact Indist.map_proj h (f := fun p => ((fun i => (p.1 i).1, fun i => (p.1 i).2), p.2)) (by fun_prop)

end

/-- **A weak key agreement gives a strong one.** -/
theorem KeyAgreementIn.of_weak {A B M : ℕ → Type} [∀ n, Coded (A n)] [∀ n, Coded (B n)] [∀ n, Coded (M n)]
    [∀ n, Bits (M n)] [∀ n, Coded (Idx (M n))] {P : ∀ n, Protocol (A n) (B n) (M n) F2} {R : ℕ → ℕ}
    (efficient : Protocol.IsEfficient P) (few : ∀ n, (P n).messages + 2 ≤ R n) (hq : PTime enc q)
    (correct : ∀ᶠ n in atTop, 2 ≤ q n ∧ (n * q n : ℕ) * (P n).error ≤ 1 / 4)
    (hard : L fun n S _ => Unpredictable (P n).session S (1 - 1 / q n)) (hM : PSpace enc M := by ptime) :
    KeyAgreementIn R L :=
  .of_noticeable (P := fun n => (P n).xor (n * q n)) (efficient.copies (by ptime) (by efficient)) few (.const 4)
    (correct.mono fun n h => ⟨by omega, (((P n).error_xor _).trans h.2).trans (by norm_num)⟩)
    (Level.imp (pseudorandomGiven_xor_of_weak (polyBounded_of_pbound hq.pbound) (correct.mono fun _ h => h.1) hard)
      (by monotonic) (.of_forall fun _ _ _ => Protocol.secure_xor _))

/-- **A weak encapsulation of one bit gives encryption.** For a weak encryption scheme `E`, apply this to `E.toKEM`. -/
theorem EncryptionExists.of_weak {PK SK C : ℕ → Type} [∀ n, Coded (PK n)] [∀ n, Coded (SK n)] [∀ n, Coded (C n)]
    [∀ n, Bits (PK n)] [∀ n, Coded (Idx (PK n))] [∀ n, Bits (C n)] [∀ n, Coded (Idx (C n))]
    {E : ∀ n, KEM (PK n) (SK n) (C n) F2} (h : KEM.IsEfficient E) (hq : PTime enc q)
    (correct : ∀ᶠ n in atTop, 2 ≤ q n ∧ (n * q n : ℕ) * (E n).error ≤ 1 / 4)
    (hard : L fun n S _ => Unpredictable (E n).session S (1 - 1 / q n)) (hPK : PSpace enc PK := by ptime)
    (hC : PSpace enc C := by ptime) (short : Bounded enc PK := by ptime) : EncryptionExists L := by
  have efficient : KEM.IsEfficient fun n => (E n).xor (n * q n) := by
    constructor <;> dsimp only [KEM.xor] <;> efficient [h.gen.call, h.encaps.call, h.decaps.call₂]
  refine .of_noticeable efficient.toEncryption (.const 4) (correct.mono fun n h =>
    ⟨by omega, (KEM.correct_toEncryption _).mono ((((E n).error_xor _).trans h.2).trans (by norm_num))⟩) ?_
  exact Level.of_reduces (pseudorandomGiven_xor_of_weak (polyBounded_of_pbound hq.pbound) (correct.mono fun _ h => h.1) hard) <|
    .linear (by monotonic) (by monotonic) (.const 1) (.const 0) (.const 2) <|
    .of_forall fun _ _ _ _ h => (KEM.cpa_xor _ h).toEncryption.mono (by omega) (by push_cast; linarith)

end Cryptography
