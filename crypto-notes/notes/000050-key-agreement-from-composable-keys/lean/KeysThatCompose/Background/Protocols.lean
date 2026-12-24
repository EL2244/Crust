import KeysThatCompose.Background.Groups
import KeysThatCompose.Background.Levels
import Shared.Cryptography.PublicKey.WeakSchemes

/-!
# Recognizing a key agreement

The shared library has the last three of these theorems for its standard levels of security. They are needed here for
any level that tolerates a polynomial loss.
-/

noncomputable section
namespace KeysThatCompose
open Complexity Cryptography Filter Shared

variable {L : Level} [Robust L] {R q : ℕ → ℕ}

/-- A bound on the number of messages may fail for small `n`, where the parties can stay silent. -/
theorem keyAgreementIn_of_eventually_le {R' : ℕ → ℕ} (h : KeyAgreementIn R L) (le : ∀ᶠ n in atTop, R n ≤ R' n) :
    KeyAgreementIn R' L := by
  obtain ⟨a, b, m, P, efficient, few, secure⟩ := h
  obtain ⟨n₀, le⟩ := eventually_atTop.1 le
  have messages := efficient.messages.ptime
  refine ⟨a, b, m, fun n => { P n with messages := if n₀ ≤ n then (P n).messages else 0 },
    { efficient with messages := by efficient }, fun n => ?_, Robust.imp secure (by monotonic) ?_⟩
  · dsimp only
    split_ifs with large
    exacts [(few n).trans (le n large), Nat.zero_le _]
  · filter_upwards [eventually_ge_atTop n₀] with n large S ε h
    rwa [ite_eq_left large]

/-- **Yao's XOR lemma.** If every small circuit is wrong about a bit one time in `q`, then the XOR of `n q` such bits
looks uniform. -/
theorem xor_looks_uniform {X : ℕ → Type} [∀ n, Bits (X n)] {μ : ∀ n, Law (X n × F2)} (hq : PolyBounded q)
    (two : ∀ᶠ n in atTop, 2 ≤ q n) (hard : L fun n S _ => Unpredictable (μ n) S (1 - 1 / q n)) :
    L fun n => PseudorandomGiven (xorOfCopies (μ n) (n * q n)) := by
  have mono : Monotonic fun n S _ => Unpredictable (μ n) S (1 - 1 / q n) := fun _ _ _ _ _ h hS _ => h.mono hS le_rfl
  have decays : L fun n _ ε => (1 - 2 * (1 / q n : ℝ)) ^ (n * q n) ≤ ε := by
    refine Robust.of_le_exp 1 one_pos (two.mono fun n two => ?_)
    have half : (1 / q n : ℝ) ≤ 1 / (2 : ℕ) := one_div_natCast_le two_pos two
    have pos : (0 : ℝ) < q n := Nat.cast_pos.2 (by omega)
    push_cast at half
    calc (1 - 2 * (1 / q n : ℝ)) ^ (n * q n) ≤ Real.exp (-(1 / q n)) ^ (n * q n) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(1 / q n)), one_div_pos.2 pos]) _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  -- The lemma at one length, with precision `1 / S²`, costs a polynomial in `S`.
  obtain ⟨c, size⟩ := polyBounded_iff_eventually.1 <| polyBounded_of_pbound
    (s := fun S => (S ^ 2) ^ 2 * (S + 1) + ((S ^ 2) ^ 2 + 2) ^ 3 + S) (by ptime)
  obtain ⟨n₀, size⟩ := eventually_atTop.1 size
  refine Robust.of_reduces (Robust.and hard decays mono (monotonic_le _)) <|
    .intro_poly (mono.and (monotonic_le _)) (by monotonic) (PolyBounded.id.mul hq) c ?_
  filter_upwards [eventually_gt_atTop n₀] with n large S le copies ⟨hard, decays⟩
  have size := size S (by omega)
  refine ((hard.mono (Nat.le_of_add_right_le size) le_rfl).xor (Nat.pow_pos (by omega)) (by positivity)
    _).pseudorandomGiven.mono le_rfl ?_
  have pos : (0 : ℝ) < S := Nat.cast_pos.2 (by omega)
  have first : (1 / (S ^ c : ℕ) : ℝ) ≤ 1 / S := one_div_natCast_le (by omega) (Nat.le_of_add_left_le size)
  have second : ((n * q n : ℕ) / (S ^ 2 : ℕ) : ℝ) ≤ 1 / S := by
    rw [Nat.cast_pow, div_le_div_iff₀ (by positivity) pos, one_mul, sq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 copies) pos.le
  rw [Nat.cast_pow] at first
  linarith

variable {A B M : ℕ → Type} [∀ n, Coded (A n)] [∀ n, Coded (B n)] [∀ n, Coded (M n)] [∀ n, Bits (M n)]
  [∀ n, Coded (Idx (M n))] {P : ∀ n, Protocol (A n) (B n) (M n) F2}

/-- An efficient protocol that is correct and secure is a key agreement, whatever its messages are made of. -/
theorem keyAgreementIn_of_protocol (efficient : Protocol.IsEfficient P) (hM : PSpace enc M)
    (few : ∀ n, (P n).messages ≤ R n) (correct : L fun n _ ε => (P n).error ≤ ε) (secure : L fun n => (P n).Secure) :
    KeyAgreementIn R L := by
  obtain ⟨_, _, _, P', efficient', same⟩ := efficient.on_strings hM
  have both := Robust.and correct secure (by monotonic) (by monotonic)
  exact ⟨_, _, _, P', efficient', fun n => (same n).1.trans_le (few n), Robust.imp both (by monotonic)
    (.of_forall fun n S ε h => ⟨(same n).2.1.trans_le h.1, (same n).2.2 S ε h.2⟩)⟩

/-- It is enough that Eve is wrong noticeably often, since the parties can XOR the keys of many parallel sessions. -/
theorem keyAgreementIn_of_weak (efficient : Protocol.IsEfficient P) (hM : PSpace enc M)
    (few : ∀ n, (P n).messages ≤ R n) (hq : PTime enc q) (two : ∀ᶠ n in atTop, 2 ≤ q n)
    (correct : L fun n _ ε => (P n).error ≤ ε) (hard : L fun n S _ => Unpredictable (P n).session S (1 - 1 / q n)) :
    KeyAgreementIn R L :=
  have poly := polyBounded_of_pbound hq.pbound
  keyAgreementIn_of_protocol (P := fun n => (P n).xor (n * q n)) (efficient.copies (by ptime) (by efficient)) (by ptime)
    few (Robust.error_mul correct (PolyBounded.id.mul poly) (.of_forall fun n => (P n).error_xor _))
    (Robust.imp (xor_looks_uniform poly two hard) (by monotonic) (.of_forall fun _ _ _ => Protocol.secure_xor _))

end KeysThatCompose
