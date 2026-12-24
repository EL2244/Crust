import AESIndependence.Definitions.AES

/-!
# The bytes of AES form a field

Multiplication by `y` is a polynomial in `xtime`, so any two multiplications commute, and the ring laws follow. The
inverses are exhibited in a table.
-/

namespace AESIndependence.AES

theorem xtime_xor (x y : Byte) : xtime (x ^^^ y) = xtime x ^^^ xtime y := by
  have carry : ∀ p q : Bool,
      (if p ^^ q then 0x1b else 0 : Byte) = (if p then 0x1b else 0) ^^^ if q then 0x1b else 0 := by decide
  rw [xtime, xtime, xtime, BitVec.msb_xor, carry, BitVec.shiftLeft_xor_distrib]
  ac_rfl

/-- The first `n` steps of Horner's rule. -/
def horner (x y : Byte) (n : ℕ) : Byte := (List.range n).foldl (fun z i => xtime z ^^^ if y.getMsbD i then x else 0) 0

theorem horner_succ (x y : Byte) (n : ℕ) :
    horner x y (n + 1) = xtime (horner x y n) ^^^ if y.getMsbD n then x else 0 := by
  rw [horner, List.range_succ, List.foldl_append]; rfl

theorem xor_mul (x x' y : Byte) : mul (x ^^^ x') y = mul x y ^^^ mul x' y := by
  suffices ∀ n, horner (x ^^^ x') y n = horner x y n ^^^ horner x' y n from this 8
  intro n
  induction n with
  | zero => exact (BitVec.xor_self (x := 0)).symm
  | succ n ih =>
    simp only [horner_succ, ih, xtime_xor]
    split_ifs
    · ac_rfl
    · simp

/-- A linear map that commutes with `xtime` commutes with every multiplication. -/
theorem map_mul_of_xtime (L : Byte → Byte) (additive : ∀ x y, L (x ^^^ y) = L x ^^^ L y)
    (comm : ∀ x, L (xtime x) = xtime (L x)) (x y : Byte) : L (mul x y) = mul (L x) y := by
  have zero : L 0 = 0 := by simpa using additive 0 0
  suffices ∀ n, L (horner x y n) = horner (L x) y n from this 8
  intro n
  induction n with
  | zero => exact zero
  | succ n ih => rw [horner_succ, horner_succ, additive, comm, ih, apply_ite L, zero]

theorem mul_mul_comm (x y z : Byte) : mul (mul x y) z = mul (mul x z) y :=
  map_mul_of_xtime (mul · z) (xor_mul · · z) (fun x => (map_mul_of_xtime xtime xtime_xor (fun _ => rfl) x z).symm) x y

theorem forall_byte {p : Byte → Prop} (h : ∀ n < 256, p (.ofNat 8 n)) (x : Byte) : p x := by
  simpa using h x.toNat x.isLt

theorem one_mul_byte : ∀ x, mul 1 x = x := forall_byte (by decide +kernel)

theorem mul_comm_byte (x y : Byte) : mul x y = mul y x := by simpa only [one_mul_byte] using mul_mul_comm 1 x y

/-- The inverse of each byte. -/
def inverseTable (x : Byte) : Byte := .ofNat 8 <| List.getD
  [0x00, 0x01, 0x8d, 0xf6, 0xcb, 0x52, 0x7b, 0xd1, 0xe8, 0x4f, 0x29, 0xc0, 0xb0, 0xe1, 0xe5, 0xc7,
   0x74, 0xb4, 0xaa, 0x4b, 0x99, 0x2b, 0x60, 0x5f, 0x58, 0x3f, 0xfd, 0xcc, 0xff, 0x40, 0xee, 0xb2,
   0x3a, 0x6e, 0x5a, 0xf1, 0x55, 0x4d, 0xa8, 0xc9, 0xc1, 0x0a, 0x98, 0x15, 0x30, 0x44, 0xa2, 0xc2,
   0x2c, 0x45, 0x92, 0x6c, 0xf3, 0x39, 0x66, 0x42, 0xf2, 0x35, 0x20, 0x6f, 0x77, 0xbb, 0x59, 0x19,
   0x1d, 0xfe, 0x37, 0x67, 0x2d, 0x31, 0xf5, 0x69, 0xa7, 0x64, 0xab, 0x13, 0x54, 0x25, 0xe9, 0x09,
   0xed, 0x5c, 0x05, 0xca, 0x4c, 0x24, 0x87, 0xbf, 0x18, 0x3e, 0x22, 0xf0, 0x51, 0xec, 0x61, 0x17,
   0x16, 0x5e, 0xaf, 0xd3, 0x49, 0xa6, 0x36, 0x43, 0xf4, 0x47, 0x91, 0xdf, 0x33, 0x93, 0x21, 0x3b,
   0x79, 0xb7, 0x97, 0x85, 0x10, 0xb5, 0xba, 0x3c, 0xb6, 0x70, 0xd0, 0x06, 0xa1, 0xfa, 0x81, 0x82,
   0x83, 0x7e, 0x7f, 0x80, 0x96, 0x73, 0xbe, 0x56, 0x9b, 0x9e, 0x95, 0xd9, 0xf7, 0x02, 0xb9, 0xa4,
   0xde, 0x6a, 0x32, 0x6d, 0xd8, 0x8a, 0x84, 0x72, 0x2a, 0x14, 0x9f, 0x88, 0xf9, 0xdc, 0x89, 0x9a,
   0xfb, 0x7c, 0x2e, 0xc3, 0x8f, 0xb8, 0x65, 0x48, 0x26, 0xc8, 0x12, 0x4a, 0xce, 0xe7, 0xd2, 0x62,
   0x0c, 0xe0, 0x1f, 0xef, 0x11, 0x75, 0x78, 0x71, 0xa5, 0x8e, 0x76, 0x3d, 0xbd, 0xbc, 0x86, 0x57,
   0x0b, 0x28, 0x2f, 0xa3, 0xda, 0xd4, 0xe4, 0x0f, 0xa9, 0x27, 0x53, 0x04, 0x1b, 0xfc, 0xac, 0xe6,
   0x7a, 0x07, 0xae, 0x63, 0xc5, 0xdb, 0xe2, 0xea, 0x94, 0x8b, 0xc4, 0xd5, 0x9d, 0xf8, 0x90, 0x6b,
   0xb1, 0x0d, 0xd6, 0xeb, 0xc6, 0x0e, 0xcf, 0xad, 0x08, 0x4e, 0xd7, 0xe3, 0x5d, 0x50, 0x1e, 0xb3,
   0x5b, 0x23, 0x38, 0x34, 0x68, 0x46, 0x03, 0x8c, 0xdd, 0x9c, 0x7d, 0xa0, 0xcd, 0x1a, 0x41, 0x1c] x.toNat 0

theorem mul_inverseTable : ∀ x, x ≠ 0 → mul x (inverseTable x) = 1 := forall_byte (by decide +kernel)

/-- The bytes, with exclusive or as their sum and `mul` as their product. -/
def GF256 := Byte

instance : Fintype GF256 := (inferInstance : Fintype Byte)
instance : DecidableEq GF256 := (inferInstance : DecidableEq Byte)
instance : Zero GF256 := ⟨(0 : Byte)⟩
instance : One GF256 := ⟨(1 : Byte)⟩
instance : Add GF256 := ⟨fun x y : Byte => x ^^^ y⟩
instance : Neg GF256 := ⟨id⟩
instance : Mul GF256 := ⟨mul⟩
instance : Inv GF256 := ⟨inverseTable⟩

instance : CommRing GF256 :=
  .ofMinimalAxioms (BitVec.xor_assoc (w := 8)) (fun x => BitVec.zero_xor (w := 8) (x := x))
    (fun x => BitVec.xor_self (w := 8) (x := x))
    (fun x y z : Byte => show mul (mul x y) z = mul x (mul y z) by
      rw [mul_comm_byte x y, mul_mul_comm, mul_comm_byte])
    mul_comm_byte one_mul_byte
    fun x y z : Byte => show mul x (y ^^^ z) = mul x y ^^^ mul x z by simp only [mul_comm_byte x, xor_mul]

instance : Field GF256 where
  exists_pair_ne := ⟨0, 1, show (0 : Byte) ≠ 1 by decide⟩
  mul_inv_cancel := mul_inverseTable
  inv_zero := rfl
  nnqsmul := _
  qsmul := _

theorem card_GF256 : Fintype.card GF256 = 2 ^ 8 :=
  (Fintype.card_congr (⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩ : GF256 ≃ Fin (2 ^ 8))).trans
    (Fintype.card_fin _)

/-- The 254th power is the inverse. -/
theorem inv_eq_inverseTable : ∀ x, inv x = inverseTable x := by
  have fermat (x : GF256) : (x * ·)^[254] 1 = x⁻¹ := by
    rw [mul_left_iterate_apply_one]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_succ, ← FiniteField.pow_card_sub_one_eq_one x hx, card_GF256]; rfl
  exact fermat

end AESIndependence.AES
