import Standards.Fips202.Lemmas
import Standards.Rfc9861.Fast
/-! Bytes, the field F, the hash H, and calls to G. -/
namespace ByteValidator
abbrev Byte := Fin 256
abbrev Str := List Byte
/-- Words of n bytes. -/
abbrev Wd (n : Nat) := {s : Str // s.length = n}
/-- The low k bytes of n, least first; a string as a number; zeros. -/
def le : Nat → Nat → Str
  | 0, _ => []
  | k + 1, n => Fin.ofNat 256 n :: le k (n / 256)
def val : Str → Nat
  | [] => 0
  | b :: s => b + 256 * val s
def zero (n : Nat) : Str := List.replicate n 0
/-- Bit i of a lane; the lane at bytes 8i..8i+7. -/
def ubit (x : UInt64) (i : Nat) : Bool := x.toNat.testBit i
def lane (s : Str) (i : Nat) : UInt64 := .ofNat (val ((s.drop (8 * i)).take 8))

/-- F = GF(2)[x]/(x^128 + x^7 + x^2 + x + 1); bit i is the coefficient of x^i. -/
structure F where
  lo : UInt64
  hi : UInt64
  deriving DecidableEq, Inhabited
namespace F
instance : Zero F := ⟨⟨0, 0⟩⟩
instance : One F := ⟨⟨1, 0⟩⟩
instance : Add F := ⟨fun a b => ⟨a.lo ^^^ b.lo, a.hi ^^^ b.hi⟩⟩
def bit (a : F) (i : Nat) : Bool := if i < 64 then ubit a.lo i else ubit a.hi (i - 64)
def mulX (a : F) : F := ⟨a.lo <<< 1 ^^^ if a.bit 127 then 0x87 else 0, a.hi <<< 1 ^^^ a.lo >>> 63⟩
def mul (a b : F) : F := (List.range 128).foldr (fun i r => r.mulX + if b.bit i then a else 0) 0
/-- Word i (16 bytes) of a string. -/
def word (s : Str) (i : Nat) : F := ⟨lane s (2 * i), lane s (2 * i + 1)⟩
end F

/-- States of Keccak-p[1600, 12], the permutation of TurboSHAKE: lane x + 5y. -/
abbrev St := Vector UInt64 25
section
open Standards Standards.Fips202
/-- A state as the array of FIPS 202, and back. -/
def St.arr (a : St) : StateArray 1600 := array fun x y z => ubit a[x.1 + 5 * y.1]! z
def St.of (A : StateArray 1600) : St := .ofFn fun j => .ofNat (natOfBitsLsb A[j.1 % 5][j.1 / 5])
/-- The offsets of ρ, and the constants of the last twelve rounds. -/
def RO : List Nat := (List.range 25).map fun j => offset (.ofNat 5 j) (.ofNat 5 (j / 5)) % 64
def RC : List UInt64 := (List.range 12).map fun r : Nat => .ofNat (natOfBitsLsb ((List.range 64).map (Fips202.RC 1600 (12 + r))))
/-- st a r is the state before round r (no constant is added after the twelfth), mid a r the one after its χ. -/
def lin (a : St) : St := .of (π (ρ (θ a.arr)))
def chi (b : St) : St := .of (χ b.arr)
def st (a : St) : Nat → St
  | 0 => a
  | r + 1 => if r < 12 then .of (Rnd (st a r).arr (12 + r)) else chi (lin (st a r))
def mid (a : St) (r : Nat) : St := chi (lin (st a r))
def perm (a : St) : St := .of (toStateArray (KECCAK_p 1600 12 (toBitString a.arr)))
/-- TurboSHAKE256 of RFC 9861 with domain byte 1F: the padded input, n bytes of output, and 64 bytes. -/
def pad (s : Str) : Str := (Rfc9861.pad 136 (s.map .ofFin) 0x1F).map (·.toFin)
def xof (s : Str) (n : Nat) : Str := let y := Rfc9861.TurboSHAKE256 (s.map .ofFin) 0x1F n; .ofFn fun i : Fin n => y[i].toFin
def H (s : Str) : Str := xof s 64
end
/-- The inputs of the permutation calls that absorb s, and the last state, from which the output is read (xof_bit). -/
def absorb (a : St) (s : Str) : St := .ofFn fun i => a[i] ^^^ if i.1 < 17 then lane s i else 0
def chain : Nat → St → Str → List St × St
  | 0, a, _ => ([], a)
  | k + 1, a, s => let x := absorb a s; let r := chain k (perm x) (s.drop 136); (x :: r.1, r.2)
def sponge (s : Str) : List St × St := chain (s.length / 136 + 1) (.replicate 25 0) (pad s)
/-- A framed call: data, zero fill, the 7-byte word i + 2^51 t. The tag t has five bits: ledger and wallet tags count up from 1, as in the flat design; the proofs' column, node and digest tags are 28 to 30, under 31, which escapes to a subtag. -/
def frame (t i : Nat) (d : Str) : Str := d ++ zero ((264 - d.length % 136) % 136) ++ le 7 (i + 2 ^ 51 * t)

/-- G is called on 128 bytes and answers 64. A point is a call with its output counter 0; an answer holds all 512 blocks;
call p j is the real call for block j: last calls of long inputs count in bytes 4-7, rounds of seals in byte 7. -/
abbrev Pt := Str
abbrev Ans := Fin 512 → Wd 64
abbrev Log := Pt → Option Ans
def call (p : Pt) (j : Nat) : Str :=
  if j = 0 then p else if p[0]! < 32 then p.take 4 ++ le 4 j ++ p.drop 8 else p.take 7 ++ le 1 j ++ p.drop 8
end ByteValidator
