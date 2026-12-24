import Standards.Rfc5116
import Standards.Rfc5116Second
import Standards.Sp80038cSecond.Agree
import Standards.Sp80038d.Lemmas

/-! The two texts of RFC 5116 define the same functions. Each theorem has the name of the definition of the second
text, which stands on the right. `first` carries an algorithm of the second text to the type of the first. -/
namespace Standards.Rfc5116Second

def AEAD.first (E : AEAD) : Rfc5116.AEAD :=
  { E with
    encrypt K N P A h := E.enc K N P A ⟨⟨h.1, h.2.1⟩, h.2.2⟩
    decrypt K N A C h := E.dec K N A C ⟨⟨h.1, h.2.1⟩, h.2.2⟩
    sizes := ⟨E.key.1, E.key.2, E.positive.1, E.positive.2, E.nonce⟩
    le_C_LEN := E.expands, le_C_MAX := E.largest.1, eq_C_MAX := E.largest.2 }

namespace Agree
attribute [local irreducible] Fips197.AES_128 Fips197.AES_256 Sp80038d.GCM_AE Sp80038d.GCM_AD
  Sp80038c.generationEncryption Sp80038c.decryptionVerification
  Sp80038cSecond.generationEncryption Sp80038cSecond.decryptionVerification

/-- The two types of algorithms have the same values. -/
theorem AEAD (X : Rfc5116.AEAD) : ∃ E : AEAD, E.first = X ∧ ∀ E' : AEAD, E'.first = X → E' = E := by
  refine ⟨{ X with
    key := ⟨X.sizes.1, X.sizes.2.1⟩, positive := ⟨X.sizes.2.2.1, X.sizes.2.2.2.1⟩, nonce := X.sizes.2.2.2.2
    expands := X.le_C_LEN, largest := ⟨X.le_C_MAX, X.eq_C_MAX⟩
    enc K N P A h := X.encrypt K N P A ⟨h.1.1, h.1.2, h.2⟩
    dec K N A C h := X.decrypt K N A C ⟨h.1.1, h.1.2, h.2⟩ }, rfl, ?_⟩
  rintro E rfl; rfl

variable (E : Rfc5116Second.AEAD)

theorem encrypt : E.first.tryEncrypt = E.encrypt := by
  funext K N P A
  unfold Rfc5116.AEAD.tryEncrypt AEAD.encrypt
  by_cases h : E.N N ∧ E.P P ∧ E.A A
  · rw [dif_yes h, dif_yes ⟨h.1.1, h.1.2, h.2⟩]; rfl
  · rw [dif_no h, dif_no fun h' => h ⟨⟨h'.1, h'.2.1⟩, h'.2.2⟩]; rfl

theorem decrypt : E.first.tryDecrypt = E.decrypt := by
  funext K N A C
  unfold Rfc5116.AEAD.tryDecrypt AEAD.decrypt
  by_cases h : E.N N ∧ E.A A ∧ E.C C
  · rw [dif_yes h, dif_yes ⟨h.1.1, h.1.2, h.2⟩]; rfl
  · rw [dif_no h, dif_no fun h' => h ⟨⟨h'.1, h'.2.1⟩, h'.2.2⟩]

theorem Authentic (K N A C) : E.first.Authentic K N A C ↔ E.Authentic K N A C := by
  refine exists_congr fun P => ⟨fun ⟨h, e⟩ => ?_, fun e => ?_⟩
  · unfold AEAD.encrypt; rw [dif_yes ⟨⟨h.1, h.2.1⟩, h.2.2⟩, e]; rfl
  · unfold AEAD.encrypt at e
    split at e
    next h => exact ⟨⟨h.1.1, h.1.2, h.2⟩, (Option.some.inj e).symm⟩
    next => cases e

theorem nonce {F} (Fixed : Vector Byte F) (C) (x : BitVec (8 * C)) :
    Rfc5116.nonce Fixed x = nonce Fixed C x.toNat x.isLt := rfl
theorem explicitPart {D} (Distinct : Vector Byte D) (C) (x : BitVec (8 * C)) :
    Rfc5116.explicit Distinct x = explicitPart Distinct C x.toNat x.isLt := rfl
theorem reconstruct : @Rfc5116.reconstruct = @reconstruct := rfl

theorem bits (X) : bitsOfBytesMsb X = (bits X).toList := by simp [Rfc5116Second.bits, List.take_of_length_le]

theorem CIPH {k} (AES) (K : Vector Byte k) : onBits (n := 16) (AES · K) = CIPH AES K := by
  funext X; apply Vector.toList_inj.1; simp [onBits, Rfc5116Second.CIPH, Rfc5116Second.bits, Vector.toList_cast]

/-- The first text passes only nonces of 12 octets to GCM. -/
theorem permitted : Rfc5116.lengthsGCM.P = permitted.P ∧ Rfc5116.lengthsGCM.A = permitted.A ∧
    ∀ len, Rfc5116.lengthsGCM.IV len ↔ permitted.IV len ∧ len = 96 := by
  refine ⟨rfl, funext fun len => Bool.eq_iff_iff.2 ?_, fun len => ?_⟩ <;>
    simp only [Rfc5116.lengthsGCM, Rfc5116Second.permitted, decide_eq_true_eq] <;>
    simp only [Sp80038d.PermittedA, Sp80038d.PermittedIV] <;> omega

theorem bytes_ext {n} {X Y : Vector Byte n} (h : bitsOfBytesMsb X = bitsOfBytesMsb Y) : X = Y :=
  Vector.toList_inj.1 (bitsOfBytesMsb_inj h)

theorem bytes_map {n a b} {x : Option (Vector Bool a)} {y : Option (Vector Bool b)} {h : a = 8 * n} {h' : b = 8 * n}
    (e : x.map (·.toList) = y.map (·.toList)) :
    (do let P ← x; return (bytesOfBitsMsb (P.cast h)).toList) = y.map fun P => (bytesOfBitsMsb (P.cast h')).toList := by
  subst h h'
  cases x <;> cases y <;> simp_all [Vector.toList_inj]

theorem GCM.enc {k} (AES hk) (K : Vector Byte k) (N P A h h') :
    Rfc5116.encryptGCM (AES · K) N P A h = (GCM k AES hk).enc K N P A h' := by
  have congr {f f' L L' N N' P P' A A' h h'} (e : f = f') (n : N = N') (p : P = P') (a : A = A') :
      let x := Sp80038d.GCM_AE f L 128 N P A h; let y := Sp80038d.GCM_AE f' L' 128 N' P' A' h'
      x.1.toList ++ x.2.toList = y.1.toList ++ y.2.toList := by subst e n p a; simp only [Sp80038d.GCM_AE_eq]
  apply bytes_ext
  simp only [Rfc5116.encryptGCM, GCM, Vector.toList_append, bitsOfBytesMsb_append, bitsOfBytesMsb_bytesOfBitsMsb,
    Vector.toList_cast]
  exact congr (CIPH ..) (bits _) (bits _) (bits _)

theorem GCM.dec {k} (AES hk) (K : Vector Byte k) (N A C h') :
    Rfc5116.decryptGCM (AES · K) N A C = (GCM k AES hk).dec K N A C h' := by
  have congr {f f' N N' C C' A A' T T'} (e : f = f') (n : N = N') (c : C = C') (a : A = A') (t : T = T')
      (h : len(N) = 96) :
      (Sp80038d.GCM_AD f Rfc5116.lengthsGCM 128 N C A T).map (·.toList) =
      (Sp80038d.GCM_AD f' Rfc5116Second.permitted 128 N' C' A' T').map (·.toList) := by
    subst e n c a t
    simp only [Sp80038d.GCM_AD_eq, permitted.1, permitted.2.1, permitted.2.2, h, and_true]
  simp only [Rfc5116.decryptGCM, GCM]
  split
  · rfl
  refine bytes_map (congr (CIPH ..) (bits _) (bits _) (bits _) (.trans ?_ (bits _)) ?_)
  · rw [toList_first, List.take_of_length_le (by simp; omega)]
  · have := h'.1; simp only [Lengths.N, GCM] at this; rw [length_bitsOfBytesMsb]; omega

theorem appendixA : Sp80038c.appendixA 16 3 = appendixA.first := Sp80038cSecond.Agree.A.functions 16 3 12

theorem CCM.enc {k} (AES hk) (K : Vector Byte k) (N P A h h') :
    Rfc5116.encryptCCM (AES · K) 16 3 N P A h = (CCM k AES hk).enc K N P A h' := by
  have congr {f f'} {F F' : Sp80038c.Formatting (8 * 16)} {N N' P P' A A' h h'}
      (c : f = f') (e : F = F') (n : N = N') (p : P = P') (a : A = A') :
      (Sp80038c.generationEncryption f F N P A h).toList =
      (Sp80038c.generationEncryption f' F' N' P' A' h').toList := by
    subst c e n p a; rfl
  apply bytes_ext
  simp only [Rfc5116.encryptCCM, CCM, bitsOfBytesMsb_bytesOfBitsMsb, Vector.toList_cast]
  exact (congr (CIPH ..) appendixA (bits _) (bits _) (bits _)).trans (Sp80038cSecond.Agree.generationEncryption ..)

theorem CCM.dec {k} (AES hk) (K : Vector Byte k) (N A C h') :
    Rfc5116.decryptCCM (AES · K) 16 3 N A C = (CCM k AES hk).dec K N A C h' := by
  have congr {f f'} {F F' : Sp80038c.Formatting (8 * 16)} {N N' A A' C C'}
      (c : f = f') (e : F = F') (n : N = N') (a : A = A') (p : C = C') :
      (Sp80038c.decryptionVerification f F N A C).map (·.toList) =
      (Sp80038c.decryptionVerification f' F' N' A' C').map (·.toList) := by
    subst c e n p a; rfl
  simp only [Rfc5116.decryptCCM, CCM]
  exact bytes_map ((congr (CIPH ..) appendixA (bits _) (bits _) (bits _)).trans
    (Sp80038cSecond.Agree.decryptionVerification ..))

theorem ext {X : Rfc5116.AEAD} {enc dec} (e : ∀ K N P A h, X.encrypt K N P A h = enc K N P A h)
    (d : ∀ K N A C h, X.decrypt K N A C h = dec K N A C h) : X = { X with encrypt := enc, decrypt := dec } := by
  obtain rfl : @X.encrypt = @enc := by funext K N P A h; exact e K N P A h
  obtain rfl : @X.decrypt = @dec := by funext K N A C h; exact d K N A C h
  rfl

theorem AEAD_AES_128_GCM : Rfc5116.AEAD_AES_128_GCM = AEAD_AES_128_GCM.first :=
  ext (fun K N P A h => GCM.enc Fips197.AES_128 (by decide) K N P A (by bound) ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
    (fun K N A C h => GCM.dec Fips197.AES_128 (by decide) K N A C ⟨⟨h.1, h.2.1⟩, h.2.2⟩)

theorem AEAD_AES_256_GCM : Rfc5116.AEAD_AES_256_GCM = AEAD_AES_256_GCM.first :=
  ext (fun K N P A h => GCM.enc Fips197.AES_256 (by decide) K N P A (by bound) ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
    (fun K N A C h => GCM.dec Fips197.AES_256 (by decide) K N A C ⟨⟨h.1, h.2.1⟩, h.2.2⟩)

theorem AEAD_AES_128_CCM : Rfc5116.AEAD_AES_128_CCM = AEAD_AES_128_CCM.first :=
  ext (fun K N P A h => CCM.enc Fips197.AES_128 (by decide) K N P A (by bound) ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
    (fun K N A C h => CCM.dec Fips197.AES_128 (by decide) K N A C ⟨⟨h.1, h.2.1⟩, h.2.2⟩)

theorem AEAD_AES_256_CCM : Rfc5116.AEAD_AES_256_CCM = AEAD_AES_256_CCM.first :=
  ext (fun K N P A h => CCM.enc Fips197.AES_256 (by decide) K N P A (by bound) ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
    (fun K N A C h => CCM.dec Fips197.AES_256 (by decide) K N A C ⟨⟨h.1, h.2.1⟩, h.2.2⟩)

theorem registry (id) : Rfc5116.registry id = (registry id).map AEAD.first := by
  unfold Rfc5116.registry Rfc5116Second.registry
  split <;> simp [AEAD_AES_128_GCM, AEAD_AES_256_GCM, AEAD_AES_128_CCM, AEAD_AES_256_CCM]

end Agree
end Standards.Rfc5116Second
