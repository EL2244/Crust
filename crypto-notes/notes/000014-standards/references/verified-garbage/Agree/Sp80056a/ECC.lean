import Agree.Sec1
import Theorems.Sp80056a.ECC

/-! SP 800-56A, Diffie-Hellman on curves over prime fields with the cofactor 1. The hypothesis `len` says that their
length of a field element is that of C.2. Their public keys are strings `04 || X || Y`, and they refuse all others by
`Agree.Sec1.decodePublicKey`. Theirs has no generation of private keys, MQV, key derivation or key confirmation. -/
namespace Agree.Sp80056a
open Standards Standards.Sp80056a
open VG hiding Byte
open Standards.Sec1 (Interval)
open Agree.Curve (point)
open Agree.Sp800186 (domain six mul point_injective point_surjective)

/-! ## 5.5.1.2 and D -/

set_option exponentiation.threshold 521 in
/-- Of their six curves, four are approved: P-224, P-256, P-384 and P-521. -/
theorem strengths :
    six.map (fun C => ECC.strength (domain C)) = [none, some 112, some 128, some 192, some 256, none] := by
  decide +kernel

theorem lengths : ∀ C ∈ six, C.len = byteLength C.p := by decide +kernel

variable {C : Spec.Weierstrass.Curve}

/-! ## C and 5.9.1 -/

/-- All numbers that fit. -/
theorem toBytes (x n : ℕ) (h) : Spec.Weierstrass.toBytes n x = (integerToByteString x n h).toList := by
  rw [integerToByteString_eq]; exact Sec1.integerToOctets_eq ..

/-- All elements. -/
theorem fieldElement (len : C.len = byteLength C.p) (a : GF C.p) :
    Spec.Weierstrass.toBytes C.len a.val = (fieldElementToByteString (K := .prime C.p) a).toList := by
  rw [fieldElementToByteString_eq]; exact Sec1.elementToOctets_eq len a

/-- All pairs of coordinates. -/
theorem EphemPubKey (len : C.len = byteLength C.p) (x y : GF C.p) :
    Spec.EcKey.encodePoint (C := C) (.affine x y) = 4 :: ECC.EphemPubKey (K := .prime C.p) (x, y) :=
  congrArg (4 :: ·) ((congrArg₂ _ (fieldElement len x) (fieldElement len y)).trans (by simp [ECC.EphemPubKey]))

/-! ## 5.6 Key pairs -/

/-- 5.6.2.1.2, 5.6.2.1.4: all curves, numbers and points. -/
theorem publicKey (d : ℕ) (Q) : Spec.EcKey.publicKey C d = some Q ↔
    ECC.privateKey (domain C) d ∧ ECC.consistent (domain C) d (Point.val (K := .prime C.p) (point Q)) := by
  have e := mul d (Spec.Weierstrass.G C)
  simp only [Spec.EcKey.publicKey, ECC.privateKey, ECC.consistent, decide_eq_true_eq, Option.ite_none_right_eq_some,
    Option.some.injEq, Point.val_injective.eq_iff, ← point_injective.eq_iff, e]
  exact and_congr_left' (show _ ↔ 1 ≤ d ∧ d ≤ C.n - 1 by omega)

/-- 5.6.1.2: the key pairs of both methods. -/
theorem generated {s a b} {k : ECC.KeyPair (domain C)} (h : ECC.extraRandomBits (domain C) s a = some k ∨
    ECC.testingCandidates (domain C) s b = some (some k)) :
    (Spec.EcKey.publicKey C k.d).map point = some (some k.Q) := by
  rw [ECC.extraRandomBits_eq_some_iff, ECC.testingCandidates_eq_some_iff] at h
  exact (Sec1.publicKey k.d).trans (congrArg some (h.elim (·.2.1) (·.2.1)).symm)

variable (X Y : Vector Byte C.len)

/-- 5.6.2.3.4: all curves and all pairs of numbers of `len` bytes. -/
theorem partialValidation : (Spec.EcKey.decodePublicKey C (4 :: (X ++ Y).toList)).map point =
    (ECC.partialValidation (domain C) (some (natOfBytesBE X, natOfBytesBE Y))).map some := by
  ext P
  obtain ⟨Q, rfl⟩ := point_surjective P
  simp only [Option.map_eq_some_iff, point_injective.eq_iff, exists_eq_right, Sp800186.decodePublicKey_iff,
    ECC.partialValidation_eq_some_iff (domain C)]
  constructor
  · rcases Q with _ | ⟨x, y⟩ <;> rintro ⟨c, e⟩
    exacts [(nomatch e), ⟨(x, y), ⟨e.symm, c⟩, rfl⟩]
  · rintro ⟨P, ⟨e, c⟩, p⟩
    exact p ▸ ⟨c, e.symm⟩

/-- 5.6.2.3.3, 5.6.2.2.2: the same on valid parameters, for both methods. Theirs leaves out step 4 of 5.6.2.3.3, which
passes on a curve of prime order. -/
theorem validation [GF.OddPrime C.p] [(domain C).Valid] (m : ECC.Method (domain C)) :
    (Spec.EcKey.decodePublicKey C (4 :: (X ++ Y).toList)).map point =
      (m.validate (some (natOfBytesBE X, natOfBytesBE Y))).map some := by
  rw [partialValidation]
  cases m; · rfl
  have := ECC.fullValidation_isSome (D := domain C) (some (natOfBytesBE X, natOfBytesBE Y))
  rw [Sp800186.fullValidation_eq_partial _ rfl, ← ECC.partialValidation_isSome] at this
  refine congrArg _ (Option.ext fun P => ⟨fun e => ?_, fun e => ((ECC.fullValidation_eq_some_iff _).1 e).1⟩)
  obtain ⟨P', e'⟩ := Option.isSome_iff_exists.1 (this.trans (congrArg _ e))
  cases e.symm.trans ((ECC.fullValidation_eq_some_iff _).1 e').1; exact e'

/-! ## 5.7.1.2 and 6 -/

variable (len : C.len = byteLength C.p)
include len

private theorem exchange_eq (d : Interval (domain C).n) (M : Bytes) {V : Option (GF C.p × GF C.p)}
    (h : (Spec.EcKey.decodePublicKey C M).map point = V.map some) :
    Spec.Ecdh.exchange C d M = V.bind fun Q => (ECC.CDH (domain C) d Q).map (·.toList) := by
  have : 1 ≤ d.val ∧ d.val ≤ C.n - 1 := d.2
  rw [Spec.Ecdh.exchange, if_yes (by omega)]
  cases e : Spec.EcKey.decodePublicKey C M <;> cases V <;> rw [e] at h <;> try cases h
  · rfl
  rw [Option.bind_some, ECC.CDH, ← Option.some.inj h, show (domain C).h * _ = _ from Nat.one_mul _, ← mul]
  dsimp only
  cases Spec.Weierstrass.mul .. with
  | infinity => rfl
  | affine x => exact congrArg some (fieldElement len x)

/-- All curves, all keys in range and all pairs of numbers of `len` bytes. -/
theorem exchange_partial (d : Interval (domain C).n) : Spec.Ecdh.exchange C d (4 :: (X ++ Y).toList) =
    (ECC.partialValidation (domain C) (some (natOfBytesBE X, natOfBytesBE Y))).bind fun Q =>
      (ECC.CDH (domain C) d Q).map (·.toList) := exchange_eq len d _ (partialValidation X Y)

/-- The same on valid parameters, for both methods. -/
theorem exchange_valid [GF.OddPrime C.p] [(domain C).Valid] (m : ECC.Method (domain C)) (d : Interval (domain C).n) :
    Spec.Ecdh.exchange C d (4 :: (X ++ Y).toList) = (m.validate (some (natOfBytesBE X, natOfBytesBE Y))).bind fun Q =>
      (ECC.CDH (domain C) d Q).map (·.toList) := exchange_eq len d _ (validation X Y m)

/-- The primitive alone, for all curves, all keys in range and all points on the curve. -/
theorem CDH (d : Interval (domain C).n) {Q : GF C.p × GF C.p} (h : (domain C).OnCurve (some Q)) :
    Spec.Ecdh.exchange C d (4 :: ECC.EphemPubKey (K := .prime C.p) Q) = (ECC.CDH (domain C) d Q).map (·.toList) := by
  have value (a : GF C.p) : a.val = natOfBytesBE (bytesBE (.ofNat (8 * C.len) a.val)) := by
    rw [natOfBytesBE_bytesBE, BitVec.toNat_ofNat, len]
    exact (Nat.mod_eq_of_lt (a.val_lt.trans_le (Sec1.q_le (.prime C.p)))).symm
  have := (Sp800186.decodePublicKey_iff _ _ (.affine Q.1 Q.2)).2 ⟨h, congrArg some (Prod.ext (value _) (value _))⟩
  rw [Vector.toList_append, ← Curve.toBytes, ← Curve.toBytes] at this
  exact exchange_eq len d _ (V := some Q) (EphemPubKey len .. ▸ congrArg (Option.map point) this)

/-! The schemes are their operation followed by the key derivation, for all own keys, all pairs of numbers `X`, `Y`
that are received and all static keys `Q` of the other party on the curve. -/

variable {L : ℕ} (KDM : KeyDerivation L) (m : ECC.Method (domain C)) (d : Interval (domain C).n)
  (e : ECC.KeyPair (domain C)) {Q : GF C.p × GF C.p} (h : (domain C).OnCurve (some Q))

/-- 6.1.2.2, and party V of 6.2.2.2. -/
theorem ephemeralUnified_eq [GF.OddPrime C.p] [(domain C).Valid] :
    let received := some (some (natOfBytesBE X, natOfBytesBE Y))
    ephemeralUnified KDM _ m e received = (Spec.Ecdh.exchange C e.d (4 :: (X ++ Y).toList)).bind KDM ∧
    onePassDH.V KDM _ m d received = (Spec.Ecdh.exchange C d (4 :: (X ++ Y).toList)).bind KDM := by
  simp only [exchange_valid X Y len m]
  simp [ephemeralUnified, onePassDH.V, Option.bind_assoc, Option.bind_map]

include h

/-- Party U of 6.2.2.2, and 6.3.2. -/
theorem staticUnified_eq (KDM' : Bits → KeyDerivation L) (Nonce : Bits) :
    let static := 4 :: ECC.EphemPubKey (K := .prime C.p) Q
    onePassDH.U KDM _ Q e = (Spec.Ecdh.exchange C e.d static).bind KDM ∧
    staticUnified.U KDM' _ d Q Nonce = (Spec.Ecdh.exchange C d static).bind (KDM' Nonce) ∧
    staticUnified.V KDM' _ d Q (some Nonce) = (Spec.Ecdh.exchange C d static).bind (KDM' Nonce) := by
  simp only [CDH len _ h]
  simp [onePassDH.U, staticUnified.U, staticUnified.V, Option.bind_map]

/-- 6.1.1.2 and 6.2.1.2. -/
theorem fullUnified_eq [GF.OddPrime C.p] [(domain C).Valid] :
    let received := some (some (natOfBytesBE X, natOfBytesBE Y))
    let (Z, ephemeral, static) := (Spec.Ecdh.exchange C, 4 :: (X ++ Y).toList, 4 :: ECC.EphemPubKey (K := .prime C.p) Q)
    fullUnified KDM _ m d Q e received = (do KDM ((← Z e.d ephemeral) ++ (← Z d static))) ∧
    onePassUnified.U KDM _ d Q e = (do KDM ((← Z e.d static) ++ (← Z d static))) ∧
    onePassUnified.V KDM _ m d Q received = (do KDM ((← Z d ephemeral) ++ (← Z d static))) := by
  simp only [fullUnified, onePassUnified.U, onePassUnified.V, CDH len _ h, exchange_valid X Y len m,
    Option.bind_eq_bind, Option.bind_some]
  cases ECC.CDH _ d Q <;> cases m.validate _ <;> simp [Option.bind_map]

end Agree.Sp80056a
