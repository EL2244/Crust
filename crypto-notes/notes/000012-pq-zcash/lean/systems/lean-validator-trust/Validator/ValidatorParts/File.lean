import Validator.ValidatorParts.Base
/-! A seal program as data. Lane id = 2 (25 call + lane), plus 1 for an output; NOL = none. -/
namespace ByteValidator
def NOL : Nat := 2 ^ 32 - 1
/-- t = 0: view (map, ln); t = 1: kc + Σ xs + Σ c w + Σ u v; t = 2, 4, 5: public word k. -/
structure Wire where
  (t map k src : Nat)
  ln : List Nat
  kc : F
  xs : List Nat
  ls : List (Nat × F)
  ps : List (Nat × Nat)
  deriving Inhabited
structure PFile where
  (ncall npub recl emap : Nat)
  W : Array Wire
  az : Array Nat
  /-- 128 images a map -/
  mp : Array V
  /-- six lane ids and a constant a row -/
  fx : Array (List Nat × F)
  deriving Inhabited
end ByteValidator
