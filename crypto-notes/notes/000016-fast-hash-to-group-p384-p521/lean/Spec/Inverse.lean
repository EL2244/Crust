import Spec.Derive

/-! # The inverse of DERIVE

Section 5 of writeup/spec.md. A try that is not accepted returns `none`. -/
namespace HashToGroup
open Standards
open Rfc8017 (I2OSP)
open Sec1 (clog2)

variable {p : Nat} [NeZero p] (E : Weierstrass (GF p))

/-- The result is (s, t). -/
def TRY : GF p × GF p → Bool × GF p → Option (GF p × GF p)
  | (x, y), (c, z) =>
    let W := if c then ETA E / (X1 E - x) else (x - X0 E) / ETA E
    let (sq, r) := SQRT W
    if sq ∧ W ≠ 0 then
      let t := if c then CNEG r (!IS_SQUARE (y * r)) else CNEG r (odd r != !IS_SQUARE y)
      if !IS_SQUARE (g E (X0 E - ETA E * z ^ 2)) then some (z, t) else none
    else
      let s := CNEG r (odd r != c)
      let y0 := if c then y * W * s else y
      if odd z = !IS_SQUARE y0 then some (s, z) else none

/-- The point P0 of section 2. -/
def P0 : GF p × GF p := (X0 E, (SQRT (ETA E ^ 3)).2)

/-- TRY with a third value of c, which serves the preimages of P0 that have t = 0 and s not good. -/
def TRY3 (P : GF p × GF p) : Fin 3 × GF p → Option (GF p × GF p)
  | (0, z) => TRY E P (false, z)
  | (1, z) => TRY E P (true, z)
  | (2, z) => if P = P0 E ∧ !IS_SQUARE (g E (X0 E - ETA E * z ^ 2)) then some (z, 0) else none

def unmix : GF p × GF p → GF p × GF p
  | (s, t) =>
    let h1 := t - s
    let h0 := s - h1
    (h0, h1)

/-- The top bits of a half, which DERIVE clears. -/
abbrev Pad (p L : Nat) := Fin (2 ^ (8 * L - clog2 p))

/-- Both halves, big-endian, under the given top bits. -/
def write (L : Nat) : GF p × GF p → Pad p L × Pad p L → Option (Vector Byte (2 * L))
  | (h0, h1), (pad0, pad1) => do
    let a ← I2OSP (h0.val + pad0 * 2 ^ clog2 p) L
    let b ← I2OSP (h1.val + pad1 * 2 ^ clog2 p) L
    return (a ++ b).cast (Nat.two_mul L).symm

/-- The coins of k tries with coins in Ω, and the top bits. -/
abbrev Coins (p L k : Nat) (Ω : Type) := (Fin k → Ω) × Pad p L × Pad p L

/-- The first accepted pair of halves among k tries, written out. -/
def retry {Ω : Type} (L k : Nat) (attempt : Ω → Option (GF p × GF p)) (coins : Coins p L k Ω) :
    Option (Vector Byte (2 * L)) := do
  write L (← (List.ofFn coins.1).findSome? attempt) coins.2

/-- The inverse with at most k tries. The identity has no preimage. -/
def INVERT (L k : Nat) (P : Option (GF p × GF p)) (coins : Coins p L k (Bool × GF p)) :
    Option (Vector Byte (2 * L)) := do
  let P ← P
  retry L k (fun c => (TRY E P c).map unmix) coins

/-- The inverse with bits as coins: each z is read from L bytes as a half is. -/
def INVERT_BYTES (L k : Nat) (P : Option (GF p × GF p)) (coins : Coins p L k (Bool × Vector Byte L)) :
    Option (Vector Byte (2 * L)) :=
  INVERT E L k P (fun i => ((coins.1 i).1, half (coins.1 i).2.toList), coins.2)

end HashToGroup
