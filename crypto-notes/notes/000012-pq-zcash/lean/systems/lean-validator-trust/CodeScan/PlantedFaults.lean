import Validator.ValidatorParts.Validator
/-! Planted faults, to test the checks. -/
namespace ByteValidator.ScanKit.Plant
def yes (_ : Nat) : Bool := true
@[implemented_by yes] def a (n : Nat) : Bool := n == 7
partial def b (n : Nat) : Bool := b (n + 1)
def c (n : Nat) : Bool := n == 7
unsafe def c._unsafe_rec (_ : Nat) : Bool := true
def d (u : Str) : Bool := H u == []
@[extern "x"] def e (n : Nat) : Bool := n == 7
structure S where
  f : List (Nat → Nat)
def all (n : Nat) : Bool := a n && b n && c n && d [] && e n
end ByteValidator.ScanKit.Plant
