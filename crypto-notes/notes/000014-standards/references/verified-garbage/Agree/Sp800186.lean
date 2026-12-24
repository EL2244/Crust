import Agree.Curve
import Theorems.Sp800186.Curves
import Theorems.Sp800186.Routines
import VerifiedGarbage.Spec.EcKey.Compressed
import VerifiedGarbage.Spec.P192
import VerifiedGarbage.Spec.P224
import VerifiedGarbage.Spec.P256
import VerifiedGarbage.Spec.P384
import VerifiedGarbage.Spec.P521
import VerifiedGarbage.Spec.Secp256k1

/-! SP 800-186, for Weierstrass curves over prime fields. The outside curves have no cofactor and take it to be 1.
Their validation and decompression take strings, in which the coordinates are numbers of `len` bytes. -/
namespace Agree.Sp800186
open Standards Standards.Sp800186
open VG hiding Byte
open Agree.Curve (point ofBytes)

/-- Their curve as domain parameters. -/
def domain (C : Spec.Weierstrass.Curve) : Domain (.prime C.p) where
  a := .ofNat _ C.a
  b := .ofNat _ C.b
  G := (.ofNat _ C.gx, .ofNat _ C.gy)
  n := C.n
  h := 1

/-! ## 3.2.1 and H.2 -/

set_option exponentiation.threshold 521 in
theorem curves : domain Spec.P192.curve = P192 ∧ domain Spec.P224.curve = P224 ∧ domain Spec.P256.curve = P256 ∧
    domain Spec.P384.curve = P384 ∧ domain Spec.P521.curve = P521 ∧ domain Spec.Secp256k1.curve = secp256k1 := by
  have same (C : Spec.Weierstrass.Curve) (D : Domain (.prime C.p))
      (h : (GF.ofNat _ C.a, GF.ofNat _ C.b, GF.ofNat _ C.gx, GF.ofNat _ C.gy, C.n, 1) =
        (D.a, D.b, D.G.1, D.G.2, D.n, D.h)) : domain C = D := by
    obtain ⟨⟨a, b⟩, ⟨x, y⟩, n, _⟩ := D
    cases h; rfl
  exact ⟨same Spec.P192.curve P192 (by decide +kernel), same Spec.P224.curve P224 (by decide +kernel),
    same Spec.P256.curve P256 (by decide +kernel), same Spec.P384.curve P384 (by decide +kernel),
    same Spec.P521.curve P521 (by decide +kernel), same Spec.Secp256k1.curve secp256k1 (by decide +kernel)⟩

abbrev six :=
  [Spec.P192.curve, Spec.P224.curve, Spec.P256.curve, Spec.P384.curve, Spec.P521.curve, Spec.Secp256k1.curve]

set_option exponentiation.threshold 521 in
/-- The six curves meet the hypotheses below. -/
theorem valid : ∀ C ∈ six, ∃ _ : GF.OddPrime C.p, (domain C).Valid := by
  obtain ⟨a, b, c, d, e, f⟩ := curves
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨inferInstanceAs (GF.OddPrime P192.p), a ▸ P192.valid⟩, ⟨inferInstanceAs (GF.OddPrime P224.p), b ▸ P224.valid⟩,
    ⟨inferInstanceAs (GF.OddPrime P256.p), c ▸ P256.valid⟩, ⟨inferInstanceAs (GF.OddPrime P384.p), d ▸ P384.valid⟩,
    ⟨inferInstanceAs (GF.OddPrime P521.p), e ▸ P521.valid⟩,
    ⟨inferInstanceAs (GF.OddPrime secp256k1.p), f ▸ secp256k1.valid⟩⟩

variable {C : Spec.Weierstrass.Curve}

/-! ## 3.1.1 and A.1.1, for all curves and all pairs of coordinates -/

theorem point_injective : Function.Injective (point (C := C)) := by
  rintro (_ | _) (_ | _) h <;> cases h <;> rfl

theorem point_surjective : Function.Surjective (point (C := C)) := by
  rintro (_ | ⟨x, y⟩); exacts [⟨.infinity, rfl⟩, ⟨.affine x y, rfl⟩]

theorem base : point (Spec.Weierstrass.G C) = some (domain C).G := rfl

theorem onCurve (P) : Spec.Weierstrass.onCurve C P ↔ (domain C).OnCurve (point P) := Curve.onCurve P

theorem add (P Q) : point (Spec.Weierstrass.add P Q) = (domain C).add (point P) (point Q) := Curve.add P Q

theorem mul (k P) : point (Spec.Weierstrass.mul k P) = (domain C).mul k (point P) := Curve.mul k P

/-! ## E.4 and F -/

/-- All elements. -/
theorem inverse_eq (x : GF C.p) : Spec.Weierstrass.inv x = inverse (K := .prime C.p) x := Curve.inv x

/-- All numbers below `2 ^ (8 * n)`. -/
theorem integerToBitString_eq (n x : ℕ) (h) :
    bitsOfBytesMsb (Spec.Weierstrass.toBytes n x) = (integerToBitString (8 * n) x h).toList := by
  rw [Curve.toBytes, bitsOfBytesMsb_bytesBE, integerToBitString, BitVec.ofNatLT_eq_ofNat]

/-- All strings of whole bytes. -/
theorem bitStringToInteger_eq (X : Bytes) : Spec.Weierstrass.ofBytes X = bitStringToInteger (bitsOfBytesMsb X) :=
  (ofBytes X).trans (natOfBitsMsb_bitsOfBytesMsb X).symm

/-! ## D.1.1 -/

theorem decodePublicKey_iff (X Y : Vector Byte C.len) (Q) :
    Spec.EcKey.decodePublicKey C (4 :: (X ++ Y).toList) = some Q ↔
      (domain C).OnCurve (point Q) ∧ Point.val (K := .prime C.p) (point Q) = some (natOfBytesBE X, natOfBytesBE Y) := by
  have x : List.take C.len (X.toList ++ Y.toList) = X.toList := List.take_left' (by simp)
  have y : List.drop C.len (X.toList ++ Y.toList) = Y.toList := List.drop_left' (by simp)
  rw [Spec.EcKey.decodePublicKey, if_yes ⟨by simp; omega, rfl⟩, ← onCurve]
  simp only [Vector.toList_append, List.drop_succ_cons, List.drop_zero, x, y, ofBytes]
  constructor
  · intro e; split_ifs at e with _ h; cases e; exact ⟨h, rfl⟩
  · rcases Q with _ | ⟨a, b⟩
    · exact fun h => nomatch h.2
    · rintro ⟨h, e⟩
      obtain ⟨ea, eb⟩ : a.val = natOfBytesBE X ∧ b.val = natOfBytesBE Y := Prod.ext_iff.1 (Option.some.inj e)
      simp [← ea, ← eb, h]

/-- All curves and all pairs of numbers of `len` bytes. -/
theorem partialValidation_eq (X Y : Vector Byte C.len) :
    (Spec.EcKey.decodePublicKey C (4 :: (X ++ Y).toList)).isSome =
      partialValidation (domain C).toCurve (some (natOfBytesBE X, natOfBytesBE Y)) := by
  rw [Bool.eq_iff_iff, Option.isSome_iff_exists, partialValidation_iff]
  simp only [decodePublicKey_iff]
  constructor
  · rintro ⟨_ | ⟨x, y⟩, h, e⟩
    exacts [(nomatch e), ⟨(x, y), h, e.symm⟩]
  · rintro ⟨⟨x, y⟩, h, e⟩
    exact ⟨.affine x y, h, e.symm⟩

/-- The same for valid parameters. Theirs leaves out step 2, which passes on a curve of prime order. -/
theorem fullValidation_eq [GF.OddPrime C.p] [(domain C).Valid] (X Y : Vector Byte C.len) :
    (Spec.EcKey.decodePublicKey C (4 :: (X ++ Y).toList)).isSome =
      fullValidation (domain C) (some (natOfBytesBE X, natOfBytesBE Y)) := by
  rw [fullValidation_eq_partial _ rfl, partialValidation_eq]

/-! ## D.2.1 -/

/-- All curves and all pairs of coordinates. -/
theorem compressPrime_eq (P : Spec.Weierstrass.Point C) : Spec.EcKey.encodeCompressedPoint P =
    match compressPrime (point P) with
    | none => [0]
    | some (x, t) => .ofNat 8 (2 + t) :: (bytesBE (.ofNat (8 * C.len) x.val)).toList := by
  cases P with
  | infinity => rfl
  | affine x y => rw [Spec.EcKey.encodeCompressedPoint, Curve.toBytes]; rfl

/-- All curves over a field, all numbers of `len` bytes and both bits. Theirs is a relation, and names no algorithm
for the square root. -/
theorem decompressPrime_iff [GF.OddPrime C.p] (X : Vector Byte C.len) (t : Fin 2) (Q) :
    Spec.EcKey.matchesCompressedPublicKey C (.ofNat 8 (2 + t) :: X.toList) Q ↔
      ∃ x, GF.ofNat? C.p (natOfBytesBE X) = some x ∧
        decompressPrime (domain C).weierstrass (some (x, t)) = some (point Q) := by
  simp only [decompressPrime_eq_some_iff, GF.ofNat?_eq_some]
  cases Q with
  | infinity => exact iff_of_false id fun ⟨_, _, _, e⟩ => nomatch e
  | affine x y =>
    have bit : BitVec.ofNat 8 (2 + t) = .ofNat 8 (2 + y.val % 2) ↔ GF.val y mod 2 = t := by
      have := t.isLt
      simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat, Fin.ext_iff, val_mod, GF.val]; omega
    simp only [Spec.EcKey.matchesCompressedPublicKey, onCurve, ofBytes, List.head?_cons, Option.some.injEq, bit]
    exact ⟨fun ⟨_, b, e, h⟩ => ⟨x, e, h, b ▸ rfl⟩,
      fun ⟨_, e, h, c⟩ => by cases c; exact ⟨by simp, rfl, e, h⟩⟩

end Agree.Sp800186
