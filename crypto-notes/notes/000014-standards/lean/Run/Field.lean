import Run.Value
import Standards.Field

/-! The first argument of each operation is the modulus. -/
namespace Run.Field
open Standards

/-- An operation on `n` elements of `GF p`. -/
def op (name : String) (n : Nat) (f : {p : Nat} → [NeZero p] → Vector (GF p) n → List Value) : Op :=
  (name, fun
    | .int (.ofNat (p + 1)) :: args => do
      let xs ← args.mapM fun | .int (.ofNat x) => GF.ofNat? (p + 1) x | _ => none
      some (f (← vector? n xs))
    | _ => none)

def elem {p : Nat} (x : GF p) : Value := .int x.val

def ops : List Op := [
  op "gf" 2 fun x => [elem (x[0] + x[1]), elem (x[0] - x[1]), elem (x[0] * x[1]), elem (x[0] / x[1]),
    elem (-x[0]), elem x[0]⁻¹, elem (x[0] ^ x[1].val), elem (x[0] + 1000)],
  ("gf-of", fun
    | [.int (.ofNat (p + 1)), .int (.ofNat n)] =>
      some [elem (GF.ofNat (p + 1) n), (GF.ofNat? (p + 1) n).elim .fail elem]
    | _ => none),
  ("gf-elements", fun | [.int (.ofNat p)] => some ((GF.elements p).map elem) | _ => none),
  ("gf-bytes", fun
    | [.int (.ofNat p), .int (.ofNat x), .int (.ofNat n)] =>
      if h : _ then do some [.bytes ((← GF.ofNat? p x).bytesLE n h)] else none
    | _ => none),
  ("powMod", fun
    | [.int (.ofNat (n + 1)), .int (.ofNat x), .int (.ofNat k)] => some [.int (powMod x k (n + 1))]
    | _ => none),
  ("IsPrime", fun
    | [.int (.ofNat p)] => have : Decidable (IsPrime p) := by unfold IsPrime; infer_instance
      some [.int (if IsPrime p then 1 else 0)]
    | _ => none)]

end Run.Field
