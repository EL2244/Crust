import Agree.Bytes
import Theorems.Rfc7748.Functions
import Wychelean.DH.X25519.Basic

/-! RFC 7748, sections 4.1, 5 and 6.1. Theirs multiplies by Mathlib's group law over `ZMod p`, on the curve or on
a twist; ours is the ladder over `GF p`. -/
namespace Agree.Rfc7748
open Standards Standards.Rfc7748 WeierstrassCurve

/-- 4.1. -/
theorem p : X25519.p = p25519 := rfl
theorem order : X25519.basepointOrder = curve25519.order := rfl

/-- Their field elements, as ours. -/
def field : X25519.BaseField ≃+* F25519 := (GF.equivZMod (p := p25519)).symm

/-- The twist by every `d`, in Weierstrass form. -/
theorem twist (d : X25519.BaseField) :
    (X25519.Twist d).map field = (Montgomery.mk curve25519.A (field d)).toAffine := by
  simp [X25519.Twist, Montgomery.toAffine, WeierstrassCurve.map, curve25519, mul_comm, map_ofNat]

/-- 4.1: the curve, in Weierstrass form. -/
theorem curve : X25519.Curve.map field = curve25519.toAffine := by
  simp [X25519.Curve, Montgomery.toAffine, WeierstrassCurve.map, curve25519, map_ofNat]

/-- 4.1: the coordinate `u` of the base point. -/
theorem basePoint : field (X25519.uCoord X25519.BasePoint) = curve25519.P.1 := by decide +kernel

/-- 5: every list of bytes. -/
theorem decodeLittleEndian (b : List UInt8) : X25519.decodeLittleEndian b = natOfBytesLE (b.map (·.toBitVec)) := by
  induction b with
  | nil => rfl
  | cons a l ih =>
    change X25519.decodeLittleEndian l <<< 8 + a.toNat = a.toNat + 256 * natOfBytesLE (l.map _)
    rw [ih, Nat.shiftLeft_eq]; omega

/-- 5: every string of 32 bytes. -/
theorem decodeScalar (k : Vector UInt8 32) : X25519.decodeScalar k = decodeScalar25519 (bytes k) := by
  simp [X25519.decodeScalar, decodeScalar25519, decodeLittleEndian, bytes, Vector.toList_set, Vector.toList_map]

/-- 5: every string of 32 bytes. -/
theorem decodeUCoordinate (u : Vector UInt8 32) :
    field (X25519.decodeUCoordinate u) = decodeUCoordinate25519 (bytes u) := by
  rw [map_natCast]
  simp [X25519.decodeUCoordinate, decodeUCoordinate25519, decodeLittleEndian, bytes, Vector.toList_set,
    Vector.toList_map]
  rfl

/-- 5: every element of the field. -/
theorem encodeUCoordinate (u : X25519.BaseField) : bytes (X25519.encodeUCoordinate u) = (field u).bytesLE 32 := by
  have : (field u).val = u.val := Nat.mod_eq_of_lt u.val_lt
  refine Vector.ext fun i _ => BitVec.eq_of_toNat_eq ?_
  simp [X25519.encodeUCoordinate, GF.bytesLE, bytesLE, this]

/-- On a curve of theirs that is the twist by `d`, the coordinate of the multiple, over `d`, is the result of ours. -/
theorem multiple {W : WeierstrassCurve X25519.BaseField} {d} (hd : d ≠ 0)
    (hW : W.map field = (Montgomery.mk curve25519.A (field d)).toAffine) (k u : Vector UInt8 32) (P : W.toAffine.Point)
    (h : X25519.uCoord P = d * X25519.decodeUCoordinate u) :
    bytes (X25519.encodeUCoordinate (X25519.uCoord (X25519.decodeScalar k • P) / d)) = X25519 (bytes k) (bytes u) := by
  obtain ⟨f, hf⟩ : ∃ f : W.toAffine.Point →+ (Montgomery.mk curve25519.A (field d)).toAffine.Point,
      ∀ x y e, ∃ e', f (.some x y e) = .some (field x) (field y) e' := by
    rw [← hW]
    let := (field : X25519.BaseField →+* F25519).toAlgebra
    exact ⟨Affine.Point.baseChange (W' := W) _ _, fun _ _ _ => ⟨_, rfl⟩⟩
  have e (Q) : uCoordinate _ (f Q) = field (X25519.uCoord Q / d) := by
    rcases Q with _ | ⟨x, y, e⟩
    · rw [show f .zero = .zero from f.map_zero]; simp [uCoordinate, X25519.uCoord]
    · obtain ⟨_, e⟩ := hf x y e; simp [e, uCoordinate, X25519.uCoord]
  rw [X25519_eq (by simpa) _ _ (f P) (by rw [e, h, mul_div_cancel_left₀ _ hd, decodeUCoordinate]), ← map_nsmul, e,
    encodeUCoordinate, decodeScalar]

/-- 5: every nonsquare `d`, and every scalar and coordinate of 32 bytes. -/
theorem scalarMulGeneric (d : X25519.BaseField) (hd : ¬IsSquare d) (k u : Vector UInt8 32) :
    bytes (X25519.scalarMulGeneric d hd k u) = X25519 (bytes k) (bytes u) := by
  have c {u P} (h : X25519.mkCurvePoint u = some P) : X25519.uCoord P = 1 * u := by
    rw [X25519.mkCurvePoint] at h
    obtain ⟨_, e⟩ := Option.dite_none_right_eq_some.1 h
    obtain rfl := Option.some.inj e
    exact (one_mul u).symm
  have t {h0 u P} (h : X25519.mkTwistPoint d h0 u = some P) : X25519.uCoord P = d * u := by
    rw [X25519.mkTwistPoint] at h
    obtain ⟨_, e⟩ := Option.dite_none_right_eq_some.1 h
    obtain rfl := Option.some.inj e
    rfl
  rw [X25519.scalarMulGeneric]
  split
  · rw [← multiple one_ne_zero (by rw [map_one]; exact curve) k u _ (c (Option.some_get ‹_›).symm), div_one]
  · exact multiple (X25519.ne_zero_of_not_square hd) (twist d) k u _ (t (Option.some_get _).symm)

/-- 5: every scalar and coordinate of 32 bytes. -/
theorem x25519 (k u : Vector UInt8 32) : bytes (X25519.x25519 k u) = X25519 (bytes k) (bytes u) :=
  scalarMulGeneric ..

/-- 6.1: every scalar of 32 bytes. -/
theorem basepointMul (a : Vector UInt8 32) : bytes (X25519.basepointMul a) = publicKey25519 (bytes a) := by
  rw [X25519.basepointMul, x25519, show bytes (X25519.encodeUCoordinate _) = base25519 by decide +kernel]
  rfl

end Agree.Rfc7748
