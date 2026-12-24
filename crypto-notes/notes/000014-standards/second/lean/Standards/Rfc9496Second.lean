import Standards.Curve

/-!
# RFC 9496, The ristretto255 and decaf448 Groups (December 2023), second text

A group element is given by an internal representation, an `Extended` point. In the notation of 2, `|` is
`||`, and TRUE and FALSE are `true` and `false`. The primes, curves and base points are those of RFC 7748,
4.1 and 4.2.
-/
namespace Standards.Rfc9496Second

/-! ## 2 Notation -/

/-- 2: `array[A:B]`. -/
def slice (array : Bytes) (A B : Nat) (h : A ≤ B ∧ B ≤ array.length := by bound) : Vector Byte (B - A) :=
  first (B - A) (array.drop A)

section
variable {p : Nat} [NeZero p]

/-- 2.1. -/
def IS_NEGATIVE (e : GF p) : Bool := e.val % 2 = 1

/-- 2.2. -/
def CT_EQ (u v : GF p) : Bool := u = v

/-- 2.2: `CT_SELECT(v IF cond ELSE u)`. -/
def CT_SELECT (v : GF p) (cond : Bool) (u : GF p) : GF p := if cond then v else u

/-- 2.2. -/
def CT_ABS (u : GF p) : GF p := if IS_NEGATIVE u then -u else u

end

/-! ## 4 ristretto255 -/

namespace Ristretto255

/-- 2: the Curve25519 prime. -/
abbrev p : Nat := 2 ^ 255 - 19
instance : NeZero p := ⟨by decide⟩

/-- 4: the group order. -/
abbrev l : Nat := 2 ^ 252 + 27742317777372353535851937790883648493
instance : NeZero l := ⟨by decide⟩

/-- 4: an internal representation. -/
abbrev Element := Extended (GF p)

/-- 4.1. -/
def D : GF p := 37095705934669439343138083508754565189542113879843219016388785533085940283555
def SQRT_M1 : GF p := 19681161376707505956807079304988542015446066515923890162744021073123829784752
def SQRT_AD_MINUS_ONE : GF p := 25063068953384623474111414158702152701244531502492656460079210482610430750235
def INVSQRT_A_MINUS_D : GF p := 54469307008909316920995813868745141605393597292927456921205312896311721017578
def ONE_MINUS_D_SQ : GF p := 1159843021668779879193775521855586647937357759715417654439879720876111806838
def D_MINUS_ONE_SQ : GF p := 40440834346308536858101042469323190826248399146238708352240133220865137265952

/-- 4: the curve of the internal representations, `-x^2 + y^2 = 1 + D x^2 y^2`. -/
def curve : Edwards (GF p) := ⟨-1, D⟩

/-- 4: the operations of 3, applied to internal representations. -/
def identity : Element := .ofAffine (0, 1)
def add (P Q : Element) : Element := curve.addExtended P Q
def neg (P : Element) : Element := P.neg
def sub (P Q : Element) : Element := add P (neg Q)
def mul (k : GF l) (P : Element) : Element := iterate add identity P k.val
def multiMul (terms : List (GF l × Element)) : Element :=
  terms.foldr (fun (k, P) sum => add (mul k P) sum) identity

/-- 4: the canonical generator, represented by the base point of the curve. -/
def generator : Element :=
  .ofAffine (15112221349535400772501151409588531511454012693041857206046113283949847762202,
    46316835694926478169428394003475163141307993866256225615783033603165251855960)

/-- 4.2. -/
def SQRT_RATIO_M1 (u v : GF p) : Bool × GF p :=
  let r := (u * v ^ 3) * (u * v ^ 7) ^ ((p - 5) / 8)
  let check := v * r ^ 2
  let correct_sign_sqrt := CT_EQ check u
  let flipped_sign_sqrt := CT_EQ check (-u)
  let flipped_sign_sqrt_i := CT_EQ check (-u * SQRT_M1)
  let r_prime := SQRT_M1 * r
  let r := CT_SELECT r_prime (flipped_sign_sqrt || flipped_sign_sqrt_i) r
  let r := CT_ABS r
  let was_square := correct_sign_sqrt || flipped_sign_sqrt
  (was_square, r)

/-- 4.3.1. -/
def decode (string : Bytes) : Option Element := do
  -- 1.
  if string.length ≠ 32 then none
  let s ← GF.ofNat? p (natOfBytesLE string)
  -- 2.
  if IS_NEGATIVE s then none
  -- 3.
  let ss := s ^ 2
  let u1 := 1 - ss
  let u2 := 1 + ss
  let u2_sqr := u2 ^ 2
  let v := -(D * u1 ^ 2) - u2_sqr
  let (was_square, invsqrt) := SQRT_RATIO_M1 1 (v * u2_sqr)
  let den_x := invsqrt * u2
  let den_y := invsqrt * den_x * v
  let x := CT_ABS (2 * s * den_x)
  let y := u1 * den_y
  let t := x * y
  -- 4.
  if was_square = false ∨ IS_NEGATIVE t ∨ y = 0 then none
  return ⟨x, y, 1, t⟩

/-- 4.3.2. -/
def encode : Element → Vector Byte 32
  | ⟨x0, y0, z0, t0⟩ =>
    -- 1.
    let u1 := (z0 + y0) * (z0 - y0)
    let u2 := x0 * y0
    let (_, invsqrt) := SQRT_RATIO_M1 1 (u1 * u2 ^ 2)
    let den1 := invsqrt * u1
    let den2 := invsqrt * u2
    let z_inv := den1 * den2 * t0
    let ix0 := x0 * SQRT_M1
    let iy0 := y0 * SQRT_M1
    let enchanted_denominator := den1 * INVSQRT_A_MINUS_D
    let rotate := IS_NEGATIVE (t0 * z_inv)
    let x := CT_SELECT iy0 rotate x0
    let y := CT_SELECT ix0 rotate y0
    let z := z0
    let den_inv := CT_SELECT enchanted_denominator rotate den2
    let y := CT_SELECT (-y) (IS_NEGATIVE (x * z_inv)) y
    let s := CT_ABS (den_inv * (z - y))
    -- 2.
    s.bytesLE 32

/-- 4.3.3. -/
def equals : Element → Element → Bool
  | ⟨x1, y1, _, _⟩, ⟨x2, y2, _, _⟩ => CT_EQ (x1 * y2) (y1 * x2) || CT_EQ (y1 * y2) (x1 * x2)

/-- 4.3.4 MAP. -/
def MAP (string : Vector Byte 32) : Element :=
  -- 1.
  let r := natOfBytesLE (string.set 31 (string[31] &&& 0x7f))
  let t := GF.ofNat p r
  -- 2.
  let r := SQRT_M1 * t ^ 2
  let u := (r + 1) * ONE_MINUS_D_SQ
  let v := (-1 - r * D) * (r + D)
  let (was_square, s) := SQRT_RATIO_M1 u v
  let s_prime := -CT_ABS (s * t)
  let s := CT_SELECT s was_square s_prime
  let c := CT_SELECT (-1) was_square r
  let N := c * (r - 1) * D_MINUS_ONE_SQ - v
  let w0 := 2 * s * v
  let w1 := N * SQRT_AD_MINUS_ONE
  let w2 := 1 - s ^ 2
  let w3 := 1 + s ^ 2
  -- 3.
  ⟨w0 * w3, w2 * w1, w1 * w3, w0 * w2⟩

/-- 4.3.4. -/
def derive (b : Vector Byte 64) : Element :=
  -- 1.
  let P1 := MAP (slice b 0 32)
  -- 2.
  let P2 := MAP (slice b 32 64)
  -- 3.
  add P1 P2

/-- 4.4. -/
def decodeScalar (string : Vector Byte 32) : Option (GF l) := GF.ofNat? l (natOfBytesLE string)
def encodeScalar (s : GF l) : Vector Byte 32 := s.bytesLE 32
def deriveScalar (b : Vector Byte 64) : GF l := GF.ofNat l (natOfBytesLE b)

end Ristretto255

/-! ## 5 decaf448 -/

namespace Decaf448

/-- 2: the edwards448 prime. -/
abbrev p : Nat := 2 ^ 448 - 2 ^ 224 - 1
instance : NeZero p := ⟨by decide +kernel⟩

/-- 5: the group order. -/
abbrev l : Nat := 2 ^ 446 - 13818066809895115352007386748515426880336692474882178609894547503885
instance : NeZero l := ⟨by decide +kernel⟩

/-- 5: an internal representation. -/
abbrev Element := Extended (GF p)

/-- 5.1. -/
def D : GF p := 726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018326358
def ONE_MINUS_D : GF p := 39082
def ONE_MINUS_TWO_D : GF p := 78163
def SQRT_MINUS_D : GF p := 98944233647732219769177004876929019128417576295529901074099889598043702116001257856802131563896515373927712232092845883226922417596214
def INVSQRT_MINUS_D : GF p := 315019913931389607337177038330951043522456072897266928557328499619017160722351061360252776265186336876723201881398623946864393857820716

/-- 5: the curve of the internal representations, `x^2 + y^2 = 1 + D x^2 y^2`. -/
def curve : Edwards (GF p) := ⟨1, D⟩

/-- 5: the operations of 3, applied to internal representations. -/
def identity : Element := .ofAffine (0, 1)
def add (P Q : Element) : Element := curve.addExtended P Q
def neg (P : Element) : Element := P.neg
def sub (P Q : Element) : Element := add P (neg Q)
def mul (k : GF l) (P : Element) : Element := iterate add identity P k.val
def multiMul (terms : List (GF l × Element)) : Element :=
  terms.foldr (fun (k, P) sum => add (mul k P) sum) identity

/-- 5: the base point of the curve. -/
def B : Element :=
  .ofAffine (224580040295924300187604334099896036246789641632564134246125461686950415467406032909029192869357953282578032075146446173674602635247710,
    298819210078481492676017930443930673437544040154080242095928241372331506189835876003536878655418784733982303233503462500531545062832660)

/-- 5: the canonical generator, represented by `2*B`. -/
def generator : Element := add B B

/-- 5.2. -/
def SQRT_RATIO_M1 (u v : GF p) : Bool × GF p :=
  let r := u * (u * v) ^ ((p - 3) / 4)
  let check := v * r ^ 2
  let was_square := CT_EQ check u
  let r := CT_ABS r
  (was_square, r)

/-- 5.3.1. -/
def decode (string : Bytes) : Option Element := do
  -- 1.
  if string.length ≠ 56 then none
  let s ← GF.ofNat? p (natOfBytesLE string)
  -- 2.
  if IS_NEGATIVE s then none
  -- 3.
  let ss := s ^ 2
  let u1 := 1 + ss
  let u2 := u1 ^ 2 - 4 * D * ss
  let (was_square, invsqrt) := SQRT_RATIO_M1 1 (u2 * u1 ^ 2)
  let u3 := CT_ABS (2 * s * invsqrt * u1 * SQRT_MINUS_D)
  let x := u3 * invsqrt * u2 * INVSQRT_MINUS_D
  let y := (1 - ss) * invsqrt * u1
  let t := x * y
  -- 4.
  if was_square = false then none
  return ⟨x, y, 1, t⟩

/-- 5.3.2. -/
def encode : Element → Vector Byte 56
  | ⟨x0, _, z0, t0⟩ =>
    -- 1.
    let u1 := (x0 + t0) * (x0 - t0)
    let (_, invsqrt) := SQRT_RATIO_M1 1 (u1 * ONE_MINUS_D * x0 ^ 2)
    let ratio := CT_ABS (invsqrt * u1 * SQRT_MINUS_D)
    let u2 := INVSQRT_MINUS_D * ratio * z0 - t0
    let s := CT_ABS (ONE_MINUS_D * invsqrt * x0 * u2)
    -- 2.
    s.bytesLE 56

/-- 5.3.3. -/
def equals : Element → Element → Bool
  | ⟨x1, y1, _, _⟩, ⟨x2, y2, _, _⟩ => CT_EQ (x1 * y2) (y1 * x2)

/-- 5.3.4 MAP. -/
def MAP (string : Vector Byte 56) : Element :=
  -- 1.
  let r := natOfBytesLE string
  let t := GF.ofNat p r
  -- 2.
  let r := -t ^ 2
  let u0 := D * (r - 1)
  let u1 := (u0 + 1) * (u0 - r)
  let (was_square, v) := SQRT_RATIO_M1 ONE_MINUS_TWO_D ((r + 1) * u1)
  let v_prime := CT_SELECT v was_square (t * v)
  let sgn := CT_SELECT 1 was_square (-1)
  let s := v_prime * (r + 1)
  let w0 := 2 * CT_ABS s
  let w1 := s ^ 2 + 1
  let w2 := s ^ 2 - 1
  let w3 := v_prime * s * (r - 1) * ONE_MINUS_TWO_D + sgn
  -- 3.
  ⟨w0 * w3, w2 * w1, w1 * w3, w0 * w2⟩

/-- 5.3.4. -/
def derive (b : Vector Byte 112) : Element :=
  -- 1.
  let P1 := MAP (slice b 0 56)
  -- 2.
  let P2 := MAP (slice b 56 112)
  -- 3.
  add P1 P2

/-- 5.4. -/
def decodeScalar (string : Vector Byte 56) : Option (GF l) := GF.ofNat? l (natOfBytesLE string)
def encodeScalar (s : GF l) : Vector Byte 56 := s.bytesLE 56
def deriveScalar (b : Vector Byte 64) : GF l := GF.ofNat l (natOfBytesLE b)

end Decaf448
end Standards.Rfc9496Second
