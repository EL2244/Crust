import Bisection.Certificate.Kernel
import Bisection.Certificate.Weights

/-! # The weights, computed once

The weights are rounded down to 40 bits and stored. Of the noise we keep what lies within about six standard
deviations. -/

namespace Bisection.Certificate

/-- From the scale `2 ^ 60` to the scale `2 ^ 40`. -/
def toWeight (n : Nat) : Nat := n / 2 ^ 20 % 2 ^ 40

/-- The largest `z` for which we use `noise x z`. It is near `x / β + 12`. -/
def lastSum (x : Int) : Int := (141577 * x + 1250000) / 100000

/-- The largest `y` for which we use `noise y z`. It is near `β z + 8.5`. -/
def lastValue (z : Int) : Int := (70633 * z + 900000) / 100000

/-- For `x` from -176 to 176, the weights `noise x z` with `z` going down from `lastSum x`. -/
def computeSumWeights : Stored :=
  (List.range 353).map fun i : Nat => (List.range 25).map fun k : Nat =>
    toWeight (noiseBelow (i - 176) (lastSum (i - 176) - k))

/-- For `z` from -264 to 264, the weights `noise y z` with `y` going down from `lastValue z`. -/
def computeValueWeights : Stored :=
  (List.range 529).map fun i : Nat => (List.range 18).map fun k : Nat =>
    toWeight (noiseBelow (lastValue (i - 264) - k) (i - 264))

def labels : List Label := [.pinnedBlue, .blue, .red, .pinnedRed]

/-- For each label `l`, the weights `chance l s` for `s` from -448 to 448. -/
def computeLabelWeights : Stored :=
  labels.map fun l => (List.range 897).map fun i : Nat => toWeight (chanceBelow l (i - 448))

store sumWeights := computeSumWeights
store valueWeights := computeValueWeights
store labelWeights := computeLabelWeights

@[csimp] theorem sumWeights_eq : sumWeights = computeSumWeights := by decide +kernel
@[csimp] theorem valueWeights_eq : valueWeights = computeValueWeights := by decide +kernel
@[csimp] theorem labelWeights_eq : labelWeights = computeLabelWeights := by decide +kernel

/-- The weight `chance l (i - 448)`. -/
def labelWeight (l : Label) (i : Nat) : Nat := nth (nth labelWeights (labels.idxOf l) []) i 0

end Bisection.Certificate
