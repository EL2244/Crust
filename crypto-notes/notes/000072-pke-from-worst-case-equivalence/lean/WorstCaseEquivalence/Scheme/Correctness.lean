import WorstCaseEquivalence.Statements
import WorstCaseEquivalence.Scheme.Lossy

/-!
# Decryption is always correct (Section 6)

A ciphertext is a *blank* `(c, P e₁)`, which does not depend on the message, with the message then filled in.
-/

noncomputable section
namespace WorstCaseEquivalence.Scheme
open Complexity Cryptography Matrix

variable {n : ℕ}

/-- The sender's coins. They stand for the vector `e = (e₁, e₂)`. -/
abbrev Errors (n : ℕ) : Type := Fin (k n) ⊕ Fin (m n) → Fin (2 * w n + 1)

/-- The vector `e` itself, with entries in `{-w, …, w}`. -/
def centered (e : Errors n) (i : Fin (k n) ⊕ Fin (m n)) : ℤ := (e i).val - w n

/-- The first part `e₁` of a vector, modulo `Q`. -/
def firstPart (e : Fin (k n) ⊕ Fin (m n) → ℤ) (i : Fin (k n)) : ZMod (Q n) := e (.inl i)

/-- `c = e₂ - Aᵀ e₁`. -/
def syndrome (A : KeyMatrix n) (e : Fin (k n) ⊕ Fin (m n) → ℤ) : Fin (m n) → ZMod (Q n) :=
  (fun j => (e (.inr j) : ZMod (Q n))) - Aᵀ *ᵥ firstPart e

/-- The vector `c` together with the pad `P e₁`. -/
def blank (pk : PublicKey n) : Law (Ciphertext n) :=
  law fun e : Errors n => (syndrome pk.1 (centered e), pk.2 *ᵥ firstPart (centered e))

/-- The ciphertext that a blank gives for the message `μ`. -/
def fillIn (x : Ciphertext n) (μ : Str n) : Ciphertext n := (x.1, (fun i => ((Q n / 2 * (μ i).val : ℕ) : ZMod (Q n))) - x.2)

theorem enc_eq (pk : PublicKey n) (μ : Str n) : (scheme n).enc pk μ = (blank pk).map (fillIn · μ) := by
  obtain ⟨A, P⟩ := pk
  rw [blank, law, unif_fun, Law.iid, Law.pi_sumElim]
  simp only [scheme, error, law, unif_fun, Law.bind_eq, Law.pure_eq, Law.map_bind, Law.bind_map, Law.map_map]
  refine Law.bind_congr _ fun e₁ => Law.map_congr _ fun e₂ => ?_
  unfold fillIn syndrome firstPart centered
  simp

theorem k_add_m (n : ℕ) : k n + m n = n ^ 5 := by
  rcases n.eq_zero_or_pos with rfl | pos
  · rfl
  · exact Nat.add_sub_cancel' (Nat.pow_le_pow_right pos (by omega))

theorem abs_centered_le (e : Errors n) (i) : |centered e i| ≤ w n := by
  have := (e i).isLt
  rw [centered, abs_le]
  omega

/-- A bit survives being scaled by `⌊Q/2⌋` and disturbed by less than `Q/4 - 1/2`. -/
private theorem round_eq {Q : ℕ} [NeZero Q] (b : F2) {r : ℤ} (small : 4 * |r| + 2 < Q) :
    (if Q < 4 * (((Q / 2 * b.val : ℕ) : ZMod Q) - r).valMinAbs.natAbs then 1 else 0) = b := by
  obtain ⟨same, lower, upper⟩ := (ZMod.valMinAbs_spec (n := Q) ((Q / 2 * b.val : ℕ) - r) _).1 rfl
  generalize (((Q / 2 * b.val : ℕ) : ZMod Q) - r).valMinAbs = v at same lower upper ⊢
  obtain ⟨t, ht⟩ : (Q : ℤ) ∣ (Q / 2 * b.val : ℕ) - r - v :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, same, sub_self])
  have multiple : Q * t ≤ -Q ∨ Q * t = 0 ∨ Q ≤ Q * t := by
    have : (0 : ℤ) ≤ Q := by omega
    rcases lt_trichotomy t 0 with h | h | h
    · left; nlinarith
    · simp [h]
    · right; right; nlinarith
  have := le_abs_self r
  have := neg_abs_le r
  obtain ⟨rfl, h⟩ | ⟨rfl, h⟩ := (by decide : ∀ b : F2, b = 0 ∧ b.val = 0 ∨ b = 1 ∧ b.val = 1) b <;> rw [h] at ht
  · exact ite_eq_right (by omega)
  · exact ite_eq_left (by omega)

/-- `z - Y₂ c = ⌊Q/2⌋ μ - (Y₁ e₁ + Y₂ e₂)`, and each entry of the bracket is at most `n⁵ w`. -/
theorem dec_fillIn (A : KeyMatrix n) (Y₁ : Matrix (Fin n) (Fin (k n)) F2) (Y₂ : SecretKey n) (μ : Str n)
    {e : Fin (k n) ⊕ Fin (m n) → ℤ} (small : ∀ i, |e i| ≤ w n) :
    (scheme n).dec Y₂ (fillIn (syndrome A e, (ofBits n Y₁ + ofBits n Y₂ * Aᵀ) *ᵥ firstPart e) μ) = some μ := by
  refine congrArg some (funext fun i => ?_)
  set r : ℤ := ∑ j, (Sum.elim (Y₁ i) (Y₂ i) j).val * e j with hr
  have bound : |r| ≤ n ^ 5 * w n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (w n : ℤ) fun j _ => ?_).trans ?_)
    · obtain h | h := (by decide : ∀ b : F2, b.val = 0 ∨ b.val = 1) (Sum.elim (Y₁ i) (Y₂ i) j) <;> rw [h] <;> simp [small]
    · simp [k_add_m]
  have noise : (ofBits n Y₁ *ᵥ firstPart e) i + (ofBits n Y₂ *ᵥ fun j => (e (.inr j) : ZMod (Q n))) i = r := by
    simp only [hr, Fintype.sum_sum_type, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    rfl
  refine Eq.trans ?_ (round_eq (Q := Q n) (μ i) (r := r) (by have := Int.ofNat_lt.2 (lt_Q n); push_cast at this; linarith))
  congr 5
  simp only [← noise, syndrome, add_mulVec, mulVec_sub, mulVec_mulVec, Pi.sub_apply, Pi.add_apply]
  ring

/-- The coins `(A, Y₁, Y₂)` of key generation. -/
abbrev KeyCoins (n : ℕ) : Type := KeyMatrix n × Matrix (Fin n) (Fin (k n)) F2 × SecretKey n

/-- The scheme, with its coins drawn from any distributions. -/
def withCoins (keyCoins : Law (KeyCoins n)) (errors : Law (Errors n)) : Algorithms n where
  gen := keyCoins.map fun c => ((c.1, ofBits n c.2.1 + ofBits n c.2.2 * c.1ᵀ), c.2.2)
  enc pk μ := errors.map fun e => fillIn (syndrome pk.1 (centered e), pk.2 *ᵥ firstPart (centered e)) μ
  dec := (scheme n).dec

theorem withCoins_unif (n : ℕ) : withCoins (unif _) (unif _) = scheme n := by
  refine congrArg₂ (Encryption.mk · · (scheme n).dec) ?_ (funext₂ fun pk μ => (enc_eq pk μ).symm)
  rw [unif_prod, unif_prod]
  rfl

theorem correct_withCoins (keyCoins : Law (KeyCoins n)) (errors : Law (Errors n)) : (withCoins keyCoins errors).Correct 0 := by
  simp only [Encryption.Correct, Encryption.error, withCoins, Law.ex_map, Law.pr_map]
  exact fun μ => Law.ex_le_const _ fun c =>
    (Law.pr_eq_zero _ fun e => not_not.2 (dec_fillIn c.1 c.2.1 c.2.2 μ (abs_centered_le e))).le

theorem _root_.WorstCaseEquivalence.scheme_is_correct : SchemeIsCorrect := fun n => withCoins_unif n ▸ correct_withCoins _ _

end WorstCaseEquivalence.Scheme
