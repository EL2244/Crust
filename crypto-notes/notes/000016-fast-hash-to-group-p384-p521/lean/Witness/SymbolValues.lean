import Spec.Derive
import Spec.Symbol

/-! # Values of the model of the symbol, evaluated by the kernel -/
namespace HashToGroup.Small
open Standards

/-- Six words of P-384 and nine of P-521, least significant first. -/
def words (n x : Nat) : List (BitVec 64) := (List.range n).map fun i => .ofNat 64 (x >>> (64 * i))

def symbols {p : Nat} [NeZero p] (S : Symbol.Field) (n : Nat) (a : GF p) : Bool :=
  let mask : BitVec 64 := if IS_SQUARE a then .allOnes 64 else 0
  Symbol.invertIsSquare (words n a.val) S = (mask, words n a⁻¹.val) ∧ Symbol.isSquare (words n a.val) S = mask

theorem symbol_384 : symbols Symbol.P384 6 Sp800186.P384.G.1 ∧ symbols Symbol.P384 6 (-Sp800186.P384.G.1) := by
  decide +kernel
theorem symbol_521 : symbols Symbol.P521 9 Sp800186.P521.G.1 ∧ symbols Symbol.P521 9 (-Sp800186.P521.G.1) := by
  decide +kernel

end HashToGroup.Small
