import Theorems.Sec1.Schemes
import Theorems.Sec1.Symmetric

/-! Sections 5 and 6: encryption, key transport and key agreement. -/
namespace Standards.Sec1
variable {K : Fq} [K.Valid]

theorem chosenDH_comm (T : Domain K) [T.Valid] (c dU dV) :
    chosenDH T c dU (generateKeyPair T dV).Q = chosenDH T c dV (generateKeyPair T dU).Q := by
  cases c; exacts [(DH_comm ..).1, cofactorDH_comm ..]

namespace ECIES
variable (S : ECIES K) [S.T.Valid] {dV k : Interval S.T.n} {M I₁ I₂ C}

omit [K.Valid] [S.T.Valid] in
private theorem parse_append {C₀ : Byte} {X EM D : Bytes} (hD : D.length = S.MAC.maclen)
    (h : (C₀ = 0x02 ∨ C₀ = 0x03) ∧ mlen K = X.length ∨ C₀ = 0x04 ∧ 2 * mlen K = X.length) :
    S.parse (concatenate (C₀ :: X, EM, D)) = some (C₀ :: X, EM, D) := by
  have (a b c : ℕ) : a + (b + c) + 1 - (a + 1) - c = b ∧ a + (b + c) + 1 - (b + c) = a + 1 ∧
      a + (b + c) + 1 - c = a + b + 1 ∧ a + 1 + c ≤ a + (b + c) + 1 := by omega
  rcases h with ⟨rfl | rfl, h⟩ | ⟨rfl, h⟩ <;>
    simp [parse, concatenate, rightmost, h, ← hD, this, ← List.drop_drop, List.take_take]

theorem parse_concatenate {QV} (e : S.encrypt QV M I₁ I₂ k = some C) : S.parse (concatenate C) = some C := by
  simp only [encrypt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨z, -, ⟨EK, MK⟩, -, EM, -, D, -, rfl⟩ := e
  obtain ⟨⟨x, y⟩, hR⟩ := Option.ne_none_iff_exists'.1 (generateKeyPair_ne_none S.T k)
  rw [hR]
  cases S.compress
  · exact S.parse_append (by simp) (.inr ⟨rfl, by simp; omega⟩)
  · exact S.parse_append (by simp) (.inl ⟨by split <;> simp, by simp⟩)

/-- The recipient recovers the message. -/
theorem decrypt_encrypt (enc : S.ENC.Correct) (e : S.encrypt (generateKeyPair S.T dV).Q M I₁ I₂ k = some C) :
    S.decrypt dV C I₁ I₂ = some M := by
  simp only [encrypt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨z, hz, ⟨EK, MK⟩, hk, EM, hE, D, hD, rfl⟩ := e
  obtain ⟨len, dec⟩ := enc _ _ _ hE
  have on : S.T.OnCurve (generateKeyPair S.T k).Q := generateKeyPair_Q S.T k ▸ Subtype.property _
  have full := validatePublicKey_generateKeyPair S.T k
  have part : partiallyValidatePublicKey S.T (generateKeyPair S.T k).Q.val := by
    obtain ⟨P, hP⟩ := Option.ne_none_iff_exists'.1 (generateKeyPair_ne_none S.T k)
    rw [partiallyValidatePublicKey_eq, Sp800186.partialValidation_iff]; exact ⟨P, hP ▸ on, hP ▸ rfl⟩
  have keys : S.keys z EM.length I₁ = some (EK.cast (congrArg _ len), MK) := by
    clear dec; generalize EM.length = l at len; subst len; exact hk
  have hz : chosenDH S.T S.cofactor dV (generateKeyPair S.T k).Q = some z := (chosenDH_comm ..).trans hz
  simp [decrypt, octetsToPoint_pointToOctets _ _ on, full, part, hz, keys, MAC.check_iff, hD, dec]

end ECIES

omit [K.Valid] in
theorem unwrapKey_wrapKey (A : Agreement) {S : WRAP} (h : S.Correct) (C W) :
    wrapKey A S C = some W ↔ unwrapKey A S W = some C := by
  simp [wrapKey, unwrapKey, Option.bind_eq_some_iff, h _ C W]

variable (T : Domain K) [T.Valid] (F : KDF)

theorem agreeDH_comm (c dU dV I) :
    agreeDH T F c dU (generateKeyPair T dV).Q I = agreeDH T F c dV (generateKeyPair T dU).Q I := by
  unfold agreeDH; rw [chosenDH_comm]

theorem agreeMQV_comm (u₁ u₂ v₁ v₂ I) :
    agreeMQV T F (generateKeyPair T u₁) (generateKeyPair T u₂) (generateKeyPair T v₁).Q (generateKeyPair T v₂).Q I =
    agreeMQV T F (generateKeyPair T v₁) (generateKeyPair T v₂) (generateKeyPair T u₁).Q (generateKeyPair T u₂).Q I := by
  unfold agreeMQV; rw [MQV_comm]

end Standards.Sec1
