import Validator.ValidatorParts.Appr
import Validator.ValidatorParts.Lay
/-! The places that an approval opens. -/
namespace ByteValidator
/-- From the 222 bytes of the third coin, rising. -/
def apPlaces (s : Str) : List Nat := let X := tab 37 fun i => val (sl s (6 * i) 4)
  ((List.range 37).map fun i => 16 * arrN (X[·]!) (i + 1) i + val (sl s (6 * i + 4) 1) % 16).mergeSort
end ByteValidator
