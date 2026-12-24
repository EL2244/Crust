import Gen.Keys
import Proof.Program.Lift
/-! # The operations of field.h: kinds and magnitudes -/
namespace HashToGroup.Program

def one (k : Nat) (r : Nat → Nat) : List Nat → Option (List Nat)
  | [i] => if i ≤ k then some [r i] else none
  | _ => none

def two (k l : Nat) (r : Nat → Nat → Nat) : List Nat → Option (List Nat)
  | [i, j] => if i ≤ k ∧ j ≤ l then some [r i j] else none
  | _ => none

def cmovMag : List Nat → Option (List Nat)
  | [i, j, _] => if i ≤ 63 ∧ j ≤ 63 then some [max i j] else none
  | _ => none

def sigs : List (Key × Sig) := [
  (.mask_not, ⟨[.mask], [.mask], upTo [0] [0]⟩),
  (.mask_and, ⟨[.mask, .mask], [.mask], upTo [0, 0] [0]⟩),
  (.mask_or, ⟨[.mask, .mask], [.mask], upTo [0, 0] [0]⟩),
  (.mask_xor, ⟨[.mask, .mask], [.mask], upTo [0, 0] [0]⟩),
  (.mask_select, ⟨[.mask, .mask, .mask], [.mask], upTo [0, 0, 0] [0]⟩),
  (.fe_mul, ⟨[.fe, .fe], [.fe], upTo [8, 8] [1]⟩),
  (.fe_sqr, ⟨[.fe], [.fe], upTo [8] [1]⟩),
  (.fe_sqrn, ⟨[.fe, .num], [.fe], upTo [1, 1024] [3]⟩),
  (.fe_add, ⟨[.fe, .fe], [.fe], two 31 31 (· + ·)⟩),
  (.fe_sub, ⟨[.fe, .fe], [.fe], two 31 1 fun i _ => i + 2⟩),
  (.fe_neg, ⟨[.fe], [.fe], upTo [1] [2]⟩),
  (.fe_cmov, ⟨[.fe, .fe, .mask], [.fe], cmovMag⟩),
  (.fe_carry, ⟨[.fe], [.fe], upTo [63] [1]⟩),
  (.fe_mul_small, ⟨[.fe, .num], [.fe], upTo [8, 4096] [1]⟩),
  (.fe_is_zero, ⟨[.fe], [.mask], upTo [8] [0]⟩),
  (.fe_is_odd, ⟨[.fe], [.mask], upTo [8] [0]⟩),
  (.fe_is_square, ⟨[.fe], [.mask], upTo [8] [0]⟩),
  (.fe_is_square2, ⟨[.fe, .fe], [.mask, .mask], upTo [8, 8] [0, 0]⟩),
  (.fe_inv, ⟨[.fe], [.fe], upTo [8] [1]⟩),
  (.fe_inv_is_square, ⟨[.fe], [.fe, .mask], upTo [8] [1, 0]⟩),
  (.fe_from_bytes, ⟨[.bytes], [.fe], upTo [0] [1]⟩),
  (.fe_from_wide, ⟨[.wide], [.fe], upTo [0] [1]⟩),
  (.top_bit, ⟨[.bytes], [.mask], upTo [0] [0]⟩),
  (.fe_to_bytes, ⟨[.fe], [.bytes], upTo [8] [0]⟩),
  (.fe2_load, ⟨[.fe, .fe], [.pair], upTo [8, 8] [1]⟩),
  (.fe2_store, ⟨[.pair], [.fe, .fe], upTo [3] [3, 3]⟩),
  (.fe2_mul, ⟨[.pair, .pair], [.pair], upTo [3, 3] [1]⟩),
  (.fe2_sqrn, ⟨[.pair, .num], [.pair], upTo [1, 1024] [3]⟩),
  (.put_words, ⟨[.fe], [.fe], one 8 id⟩)]

/-- The operations with their numbers in a table. -/
def prims (s : List Shape) : List (Nat × Key × Sig) := sigs.filterMap fun e => (s.lookup e.1).map fun x => (x.1, e)

def width (limbs len wide pair : Nat) : Kind → Nat
  | .fe => limbs | .pair => pair | .mask => 1 | .num => 1 | .bytes => len | .wide => wide

/-- Where a program differs between the curves. -/
inductive Which | p384 | p521

def Which.pick {α : Type} : Which → α → α → α
  | .p384, a, _ => a
  | .p521, _, b => b

end HashToGroup.Program
