import ConcreteGap.Cut.Certificate.Packed

/-!
# The weights of the lattice, in fixed point

These are rational copies of the constants in `Rule/Coarse.lean`, and lower bounds for its filters, its weights and the
probabilities of the types. Everything is rounded down, and the tails of the Gaussians are left out.
-/

namespace ConcreteGap.Certificate

/-- A little more than π. -/
def piAbove : Rat := 314159265359 / 100000000000

/-- An exponent, in units of `2⁻⁵⁴` and rounded up. -/
def exponent (x : Rat) : Nat := (x * 2 ^ 54).floor.toNat + 1

/-- At most `2⁹⁶ exp (-x)`, if `e` is `x` in these units. It is `(1 - x / n) ^ n` for `n = 64⁷`. -/
def expBelow (e : Nat) : Nat := Nat.rec (Nat.sub (2 ^ 96) e) (fun _ y => Nat.shiftRight (Nat.pow y 64) (96 * 63)) 7

/-- At most the square root of `x`, found bit by bit. -/
def sqrtBelow (x : Rat) : Rat :=
  let square := (x * 2 ^ 100).floor.toNat
  let root : Nat := Nat.rec (motive := fun _ => Nat → Nat) id
    (fun k lower r => bif Nat.ble ((r + 2 ^ k) ^ 2) square then lower (r + 2 ^ k) else lower r) 56 0
  Nat.cast root / 2 ^ 50

/-- The integral from 0 to `x` of the first `n` terms of the series of `exp (-x² / 2)`, and the next term. -/
def bellSeries (x : Rat) : Nat → Rat × Rat
  | 0 => (0, 1)
  | n + 1 =>
    let (integral, term) := bellSeries x n
    (integral + term * x / (2 * n + 1 : Nat), term * (-(x * x) / 2) / (n + 1 : Nat))

/-- `x` in units of `2⁻⁶⁴`. -/
def fixed (x : Rat) : Nat := (x * 2 ^ 64).floor.toNat

/-- At most `2 ^ scale * c * exp (-e / 2⁵⁴)`. -/
def scaledExp (scale : Nat) (c : Rat) (e : Nat) : Nat := Nat.shiftRight (Nat.mul (fixed c <<< scale) (expBelow e)) 160

/-- A field and its lattice, with the ranges of the sums. -/
structure Grid extends Format where
  (b₁ b₂ σ h keep : Rat)
  /-- The number of positive types that are not pinned. -/
  N : Nat
  /-- The number of positive fine points at which a vertex may be unpinned. -/
  rows : Nat
  /-- The largest coarse value of an unpinned vertex that we follow. -/
  columns : Nat
  /-- How many coarse points a pinned neighbor is followed beyond its mean. -/
  reach : Nat
  /-- How many fine points a filter reaches on each side. -/
  filterReach : Nat
  /-- How many types the noise reaches on each side. -/
  typeReach : Nat

namespace Grid
variable (G : Grid)

def vEdge : Rat := 1 - (G.b₁ / (1 + G.b₂)) ^ 2
def vDiff : Rat := (1 + G.b₂) / 2 * G.vEdge
def vMean : Rat := (1 - 2 * G.b₂) * G.vDiff
def precision : Rat := 1 / G.vEdge + (G.b₁ ^ 2 + 3 * G.b₂ ^ 2) / G.vMean
def μ : Rat := G.b₁ * (1 + 2 * G.b₂) / (2 * G.b₂)
def step : Rat := G.μ * G.h / 2
def vFilter : Rat := 2 * G.vMean / (3 * G.b₂)
def δ : Rat := (1 - 2 * G.b₂) / (4 * G.vDiff) * (1 - G.b₁ ^ 2 / (4 * G.b₂))
def point (i : Int) : Rat := (i + 1 / 2) * G.h

/-- The share of the fine point `i` that goes to the coarse point `k`. -/
def filter (i k : Int) : Nat :=
  scaledExp G.tapScale (G.step * sqrtBelow (1 / (2 * piAbove * G.vFilter)))
    (exponent ((G.point i - k * G.step) ^ 2 / (2 * G.vFilter)))

/-- The weight of an edge from the fine point `i` to the fine point `row - rows`. There are many of these, so the exponent is
found in natural numbers, from `z² - b₁ z z₀ + b₂ z₀² = (b₁/2) (z - z₀)² + (1 - b₁/2) z² - (b₁/2 - b₂) z₀²`. -/
def weight (i row : Nat) : Nat :=
  let unit := G.h ^ 2 / (4 * G.vDiff)
  let distance := Nat.add (Nat.sub (Nat.add i G.rows) row) (Nat.sub row (Nat.add i G.rows))
  scaledExp G.scale (G.h * sqrtBelow (1 / (2 * piAbove * (2 * G.b₂ * G.vDiff)))) <| Nat.sub
    (Nat.add (Nat.mul (exponent (G.b₁ / 2 * unit)) (Nat.pow distance 2))
      (Nat.mul (exponent ((1 - G.b₁ / 2) / 4 * unit)) (Nat.pow (Nat.add (Nat.mul 2 i) 1) 2)))
    ((G.b₁ / 2 - G.b₂) * G.point (row - G.rows) ^ 2 / (4 * G.vDiff) * 2 ^ 54).floor.toNat

/-- The weight of a vertex at the fine point `i`. -/
def vertexWeight (i : Int) : Nat := scaledExp G.tapScale (G.keep ^ 4 * (2 / G.μ)) (exponent (G.δ * G.point i ^ 2))

/-- The probability that a standard Gaussian lies between `a` and `b`. -/
def chanceBetween (a b : Rat) : Nat :=
  fixed (sqrtBelow (1 / (2 * piAbove * 1)) * ((bellSeries b 100).1 - (bellSeries a 100).1))

/-- The entry `d` is the probability that a vertex at the fine point `i` has the type `i + d - typeReach`. -/
def chances : List Nat := tabulate (2 * G.typeReach + 1) fun d =>
  chanceBetween ((d - G.typeReach - 1 / 2) * G.h / G.σ) ((d - G.typeReach + 1 / 2) * G.h / G.σ)

/-! ## The ranges

A coarse step is about 1.41 fine ones. Lists over the coarse points begin at `-margin`. -/

/-- How many coarse points a filter reaches on each side. -/
def margin : Nat := G.filterReach * 71 / 100 + 1

/-- The first entry of such a list that reaches the fine point `j`. -/
def firstColumn (j : Nat) : Nat := (71 * j + 85 + 100 * G.margin - 71 * G.filterReach) / 100

/-- The first positive fine point that reaches the entry `c`. -/
def firstRow (c : Nat) : Nat := Nat.sub (Nat.div (Nat.mul (Nat.sub c G.margin) 141) 100) G.filterReach

/-- The filter from the coarse points to the fine point `j`. -/
def toFine (j : Nat) : List Nat :=
  G.safe (tabulate (G.filterReach * 142 / 100 + 1) fun t => G.filter j ((G.firstColumn j + t : Nat) - G.margin))

/-- The filter from the positive fine points to the coarse point `c - margin`. -/
def toCoarse (c : Nat) : List Nat :=
  let k : Int := c - G.margin
  G.safe (tabulate (k * 141 / 100 + G.filterReach + 1 - G.firstRow c).toNat fun t => G.filter (G.firstRow c + t : Nat) k)

end Grid

/-- A grid, with its filters and probabilities stored as numerals. -/
structure Weights extends Grid where
  (storedChances storedToFine storedToCoarse : Table)

namespace Weights
variable (G : Weights)

/-- The probability that a vertex at the fine point `i` is pinned to the positive side. -/
def pinnedChance (i : Nat) : Nat := total (drop (nth [] G.storedChances 0) (G.N + G.typeReach - i))

/-- The weight of a neighbor with a positive value, if the share `share i` of the fine point `i` is counted. The parent is at
the fine point `row - rows`, and the entry `c` is for the coarse value `c - margin`. -/
def neighborWeights (share : Nat → Nat) (row : Nat) : List Nat :=
  let count := (2 * row + 5) / 3 + G.reach + G.margin - 2 * G.rows / 3
  let fine := tabulate (count * 3 / 2) fun i => Nat.mod (Nat.shiftRight (Nat.mul (share i) (G.weight i row)) 64) (2 ^ G.bits)
  tabulate count fun c => dot (nth [] G.storedToCoarse c) (drop fine (G.firstRow c))

/-- The law of the unpinned types at the fine point `i`, times the weight of the vertex, as a block. The type `τ` goes into
the slot `place τ`. -/
def types (i : Int) (place : Int → Int) : Nat :=
  let type (d : Nat) : Int := i + d - G.typeReach
  let count := 2 * G.typeReach + 1
  dot (G.safe (tabulate count fun d =>
      if -G.N ≤ type d ∧ type d < G.N ∧ 0 ≤ place (type d) then
        (nth 0 (nth [] G.storedChances 0) d * G.vertexWeight i) >>> 64
      else 0))
    (tabulate count fun d => 1 <<< (G.width * (place (type d)).toNat))

end Weights
end ConcreteGap.Certificate
