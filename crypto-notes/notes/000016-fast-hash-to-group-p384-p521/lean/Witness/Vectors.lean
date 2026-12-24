import Gen.Vectors
import Spec.FourthRoot

/-! # The test vectors, evaluated by the kernel on the definitions of Spec

The checks of a row. The rows are evaluated in Vectors/. -/
namespace HashToGroup.Vectors
open Standards Sp800186
open Sec1 (pointToOctets octetsToPoint)

variable {p : Nat} [NeZero p] (E : Curve (.prime p)) (L : Nat)

def string (X : Nat × Nat) : Bytes := (List.range X.1).reverse.map fun i => .ofNat 8 (X.2 / 256 ^ i)
def input (X : Nat × Nat) : Option (Vector Byte (2 * L)) :=
  if h : (string X).length = 2 * L then some ⟨(string X).toArray, h⟩ else none
def numbers (x : GF p × GF p) : Nat × Nat := (x.1.val, x.2.val)
def compress (P : Option (GF p × GF p)) : Bytes := pointToOctets (K := .prime p) true P

/-- The intermediate values and the output of DERIVE. -/
def derives : (Nat × Nat) × (Nat × Nat) × (Bool × Bool × Bool) × (Nat × Nat) → Bool
  | (X, st, flags, out) =>
    (input L X).any fun bytes =>
      numbers (mix (halves (p := p) L bytes)) = st ∧ (lines E.weierstrass (mix (halves L bytes))).1 = flags ∧
        compress (affine (DERIVE E.weierstrass L bytes)) = string out

/-- The other forms, from s and t. -/
def forms : (Nat × Nat) × (Nat × Nat) × (Bool × Bool × Bool) × (Nat × Nat) → Bool
  | (_, (s, t), _, out) =>
    let st := (GF.ofNat p s, GF.ofNat p t)
    let (X, Z) := formD E.weierstrass st
    compress (affine (formA E.weierstrass st)) = string out ∧ compress (some (formC E.weierstrass st)) = string out ∧
      compress (some (formC' E.weierstrass st)) = string out ∧
      compress (some (formAC E.weierstrass st)) = string out ∧ (compress (some (X / Z, Z))).tail = (string out).tail

def tries : (Nat × Nat) × (Nat × Nat) × Option (Nat × Nat) → Bool
  | (P, (c, z), out) =>
    match octetsToPoint E (string P) with
    | some (some P) => (TRY E.weierstrass P (c = 1, .ofNat p z)).map numbers = out
    | _ => false

def fourthRoots : (Nat × Nat) × (Nat × Nat) → Bool
  | (X, out) => (input L X).any fun bytes => compress (affine (FourthRoot.DERIVE E.weierstrass L bytes)) = string out

/-- From the point of a row, the inverse of DERIVE with the coin of the row succeeds as the row says, that of the
fourth-root map succeeds within 16 tries, and the bytes give the point. -/
def returns : (Nat × Nat) × (Nat × Nat) × Option (Nat × Nat) → Bool
  | (P, (c, z), out) =>
    match octetsToPoint E (string P) with
    | some P =>
      let pads : Pad p L × Pad p L := (.ofNat _ 0x55, .ofNat _ 0x2a)
      let bytes := INVERT E.weierstrass L 1 P (fun _ => (c = 1, .ofNat p z), pads)
      let bytes' := FourthRoot.INVERT E.weierstrass L 16 P (fun i => (.ofNat p (z + i), c = 1), pads)
      bytes.isSome = out.isSome ∧ bytes.all (fun b => affine (DERIVE E.weierstrass L b) = P) ∧
        bytes'.any fun b => affine (FourthRoot.DERIVE E.weierstrass L b) = P
    | _ => false

/-- The third value of c is accepted at P0 for the s of a row that is not good. -/
def thirdSlot : (Nat × Nat) × (Nat × Nat) × (Bool × Bool × Bool) × (Nat × Nat) → Bool
  | (_, (s, _), (good, _), _) =>
    (TRY3 E.weierstrass (P0 E.weierstrass) (2, .ofNat p s)).map numbers = if good then none else some (s, 0)

/-- At the abscissa X0, c = 0 gives s = 0, and the parity of z decides. -/
def atX0 : Bool :=
  let P := P0 E.weierstrass
  let run (y z) := (TRY E.weierstrass (P.1, y) (false, z)).map numbers
  run P.2 2 = some (0, 2) ∧ run P.2 3 = none ∧ run (-P.2) 2 = none ∧ run (-P.2) 3 = some (0, 3)

theorem atX0_384 : atX0 P384.toCurve := by decide +kernel
theorem atX0_521 : atX0 P521.toCurve := by decide +kernel

def constants : Nat × Nat × Nat := ((ETA E.weierstrass).val, (X0 E.weierstrass).val, (X1 E.weierstrass).val)

theorem constants_384 : constants P384.toCurve = constants384 := by decide +kernel
theorem constants_521 : constants P521.toCurve = constants521 := by decide +kernel
theorem rows : [derive384.length, derive521.length, try384.length, try521.length, fourthRoot384.length,
    fourthRoot521.length, hashed384.length, hashed521.length, inPower384.length, inPower521.length, totalBranch384.length,
    totalBranch521.length, totalTwice384.length, totalTwice521.length, sixthRoot384.length] =
      [30, 30, 32, 32, 51, 44, 8, 8, 51, 44, 9, 9, 9, 9, 15] := by decide +kernel

end HashToGroup.Vectors
