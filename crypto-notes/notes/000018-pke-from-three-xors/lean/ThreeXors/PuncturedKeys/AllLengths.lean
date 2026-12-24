import ThreeXors.PuncturedKeys.OnStrings
import ThreeXors.PuncturedKeys.Packaging
import ThreeXors.PuncturedKeys.AnyNotion.FromPublicString
import ThreeXors.PublicKeys.Encryption.SchemeFromFamily
import Foundations.Machines

/-! # From scales to security parameters

The construction gives a scheme for each scale m. For the security parameter t we take a scale proportional to log t.
Security at all levels j m then becomes security against every polynomial, and security at the level 2^(m/s) becomes
security 2^(4t). -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096

namespace ThreeXors.AgainstGates

/-- Key generation, encryption and decryption run in polynomial time. -/
def IsEfficient (E : Nat → Scheme) : Prop :=
  PolyTime _ _ (fun t => (E t).key) ∧ PolyTime _ _ (fun t => (E t).enc) ∧ PolyTime _ _ fun t => (E t).dec

/-- `PuncturedEncryption`, with the notion of indistinguishability as a parameter. -/
def PuncturedEncryptionFor (fools : Indistinguishability) (S : Nat → Nat → Nat) : Prop :=
  ∃ E : Nat → Scheme, IsEfficient E ∧ ∀ j, ∃ N, ∀ t ≥ N, Correct (E t) (S j t) ∧ PuncturedFor fools (E t) (S j t)

end ThreeXors.AgainstGates

namespace Pke.Cca
open Filter Pke.IndependentFactors Pke.WeakPrfs.Lin Pke.Schemes Unif
open ThreeXors.AgainstGates (IsEfficient PuncturedFor PuncturedEncryptionFor)

/-- If one expression B gives all lengths of a polynomial-time family, then machines compute its three maps on
strings. -/
theorem isEfficient_scheme {B : Crypto.LenExpr}
    {E : ∀ t, System (V (B.eval t)) (V (B.eval t)) (V (B.eval t)) F2 (V (B.eval t))} (h : UCca Coded.enc E) :
    IsEfficient fun t => (E t).scheme := by
  obtain ⟨hB, -, -, -, key, encrypt, decrypt⟩ := h
  have encrypts : PTime (ext Coded.enc fun t => V (B.eval t + 1 + B.eval t)) fun p =>
    (E p.1).enc (left (left p.2)) (right (left p.2) 0) (right p.2) := by ptime
  have decrypts : PTime (ext Coded.enc fun t => V (B.eval t + B.eval t)) fun p =>
      reply ((E p.1).dec (left p.2) (right p.2)) := by
    unfold reply
    ptime
  exact ⟨ThreeXors.Bridge.polyTime (polyTime_of_ptime (la := B) (lb := B) (f := fun t => (E t).key) key),
    ThreeXors.Bridge.polyTime
      (polyTime_of_ptime (la := (B.add (.const 1)).add B) (lb := B) (f := fun t => (E t).scheme.enc) encrypts),
    ThreeXors.Bridge.polyTime
      (polyTime_of_ptime (la := B.add B) (lb := .add (.const 1) (.const 1)) (f := fun t => (E t).scheme.dec) decrypts)⟩

/-- The schemes of the scales D log t, written on strings. This costs a polynomial factor t^c. -/
theorem exists_scheme (F : CcaFamily) (D : ℕ) : ∃ (E : ℕ → ThreeXors.Scheme) (c : ℕ), IsEfficient E ∧
    ∀ t ≥ 3, ∀ β S, 0 < S → (S + 1) * t ^ c ≤ 2 ^ β → Notion.punctured.HoldsAtScale F (D * Nat.log 2 t) β →
      ThreeXors.AgainstGates.Correct (E t) S ∧ PuncturedFor @Local.Fools (E t) S := by
  -- Pad all lengths to one polynomial B.
  have time := F.time.pull (fun t => D * Nat.log 2 t) (ptree_scale D)
  obtain ⟨B, long⟩ := (((time.secret.addNat time.key_len).addNat time.coins).addNat time.text).exists_lenExpr_ge
  obtain ⟨E, time', padded⟩ := Notion.punctured.exists_pad time (ptime_lenExpr B) long
  obtain ⟨c, short⟩ := ((PBound.const 4).mul (ptime_lenExpr B).pbound).add (.const 4)
  refine ⟨fun t => (E t).scheme, 2 * c + 2 * c, isEfficient_scheme time',
    fun t three β S pos room ⟨correct, punctured⟩ => ?_⟩
  -- Padding and joining the arguments each cost a factor O(B), which is at most a power of t.
  have short : 4 * B.eval t + 4 ≤ t ^ (2 * c) := (short t).trans (pow_le_pow_mul (by rw [size_enc_nat]; nlinarith) c)
  have le : S ≤ 2 ^ β := le_trans (S.le_succ.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))) room
  have worse : lv β ≤ 1 / (S : ℝ) := one_div_le_one_div_of_le (by exact_mod_cast pos) (by exact_mod_cast le)
  have size : S * (B.eval t + B.eval t + 1) + 1 ≤ (S + 1) * t ^ (2 * c) := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left S (by omega)) (by omega)
  rw [pow_add, ← mul_assoc] at room
  exact ⟨System.Correct.scheme (le_trans ((padded t).1 _ correct) worse),
    System.Punctured.scheme ((padded t).2 _ _ _ punctured ((Nat.mul_le_mul size short).trans room)) le_rfl worse⟩

/-- Punctured keys at all levels j m give punctured keys against every polynomial. The scale is log t. -/
theorem polynomial_case (F : CcaFamily) (secure : ∀ j, ∃ N, ∀ m ≥ N, Notion.punctured.HoldsAtScale F m (j * m)) :
    PuncturedEncryptionFor @Local.Fools fun j t => t ^ j := by
  obtain ⟨E, c, efficient, good⟩ := exists_scheme F 1
  refine ⟨E, efficient, fun j => ?_⟩
  -- Against the size t^j, we use the level 2 (j + 1 + c) log t.
  obtain ⟨N, secure⟩ := secure (2 * (j + 1 + c))
  obtain ⟨N', large⟩ := eventually_atTop.1 (tendsto_log_two.eventually_ge_atTop (N + 1))
  refine ⟨N' + 3, fun t ht => ?_⟩
  have large := large t (by omega)
  have pos : 0 < t ^ j := Nat.pow_pos (by omega)
  beta_reduce
  refine good t (by omega) _ _ pos ?_ (secure _ (by omega))
  rw [one_mul]
  refine le_trans ?_ (pow_le_two_pow_mul_log le_rfl (by omega))
  rw [pow_add, pow_succ]
  exact Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.mul_le_mul_left _ (show 2 ≤ t by omega)))

/-- Punctured keys at the level 2^(m/s) give punctured keys at 2^(4t). The scale is 4 s log t. -/
theorem subexponential_case (F : CcaFamily) (s N : ℕ) (hs : 0 < s)
    (secure : ∀ m ≥ N, Notion.punctured.HoldsAtScale F m (2 ^ (m / s))) :
    PuncturedEncryptionFor @Local.Fools fun _ t => 2 ^ (4 * t) := by
  obtain ⟨E, c, efficient, good⟩ := exists_scheme F (s * 4)
  obtain ⟨N', large⟩ := eventually_atTop.1 (tendsto_log_two.eventually_ge_atTop (N + 1))
  refine ⟨E, efficient, fun _ => ⟨N' + c + 5, fun t ht => ?_⟩⟩
  have large := large t (by omega)
  have scale : Nat.log 2 t ≤ s * 4 * Nat.log 2 t := Nat.le_mul_of_pos_left _ (by omega)
  have pos := Nat.two_pow_pos (4 * t)
  beta_reduce
  refine good t (by omega) _ _ pos ?_ (secure _ (by omega))
  -- The level is at least t², and the loss is at most 2^(4t + 1 + ct).
  rw [mul_assoc, Nat.mul_div_cancel_left _ hs]
  refine le_trans ?_ (Nat.pow_le_pow_right two_pos (pow_le_two_pow_mul_log (C := 2) le_rfl (by omega)))
  refine (Nat.mul_le_mul (show _ ≤ 2 ^ (4 * t + 1) by rw [pow_succ]; omega)
    (pow_le_pow_mul t.lt_two_pow_self.le c)).trans ?_
  rw [← pow_add, sq]
  refine Nat.pow_le_pow_right two_pos (le_trans ?_ (Nat.mul_le_mul_left t (show c + 5 ≤ t by omega)))
  rw [mul_add]
  omega

end Pke.Cca
