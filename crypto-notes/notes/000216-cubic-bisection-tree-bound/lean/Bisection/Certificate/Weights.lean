import Bisection.Rule.Messages

/-! # The weights, in integers

Integer bounds for the real weights `density`, `noise` and `chance` of `Bisection.Rule.Grid`. An integer `n` "at the
scale `2 ^ k`" stands for `n / 2 ^ k`. That these are bounds is proved in `Bisection.Certificate.WeightBounds`. -/

namespace Bisection

namespace Weights

/-! ## The Gaussian density, from `(1 + t / n) ^ n ≤ exp t` with `n = 2 ^ 54` -/

/-- The 64th power at the scale `2 ^ 120`, rounded down. -/
def pow64 (x : Nat) : Nat := (x.pow 64).shiftRight 7560

/-- The power with the exponent `64 ^ 9 = 2 ^ 54` at the scale `2 ^ 120`, rounded down. -/
def raise (x : Nat) : Nat := pow64 (pow64 (pow64 (pow64 (pow64 (pow64 (pow64 (pow64 (pow64 x))))))))

/-- A lower bound for the standard Gaussian density at `a / d`, at the scale `2 ^ 120`. The last factor is just below
`1 / √(2π)`. -/
def pdfBelow (a d : Nat) : Nat := raise (2 ^ 120 - (2 ^ 65 * a ^ 2 / d ^ 2 + 1)) * 398942280401432 / 10 ^ 15

/-- An upper bound for the standard Gaussian density at `a / d`, at the scale `2 ^ 120`. -/
def pdfAbove (a d : Nat) : Nat := 2 ^ 240 * 398942280401433 / (10 ^ 15 * raise (2 ^ 120 + 2 ^ 65 * a ^ 2 / d ^ 2)) + 1

/-! ## The Gaussian distribution function, from `Φ(x) = 1/2 + φ(x) (x + x³/3 + x⁵/(3·5) + ⋯)` -/

/-- The denominator of the sum of the terms `0, …, k` of the series, at a multiple of `1 / 10000`. -/
def seriesDenominator : Nat → Nat
  | 0 => 10000
  | k + 1 => seriesDenominator k * (10000 ^ 2 * (2 * k + 3))

/-- The numerator of the sum of the terms `0, …, k` of the series at `a / 10000`. -/
def seriesNumerator (a : Nat) : Nat → Nat
  | 0 => a
  | k + 1 => ((seriesNumerator a k).mul (10000 ^ 2 * (2 * k + 3))).add (a.pow (2 * k + 3))

/-- `p` times the first 129 terms of the series at `a / 10000`, rounded down. -/
def timesSeries (p a : Nat) : Nat := p * seriesNumerator a 128 / seriesDenominator 128

/-- A lower bound for `Φ(a / 10000)` at the scale `2 ^ 120`, for `a ≤ 80000`. The `2 ^ 60` covers the rest of the
series. -/
def headBelow (a : Nat) : Nat := 2 ^ 119 - 2 ^ 60 + timesSeries (pdfBelow a 10000) a

/-- A lower bound for `Φ(-a / 10000)` at the scale `2 ^ 120`, for `a ≤ 80000`. -/
def tailBelow (a : Nat) : Nat := 2 ^ 119 - 2 ^ 60 - (timesSeries (pdfAbove a 10000) a + 1)

/-- A lower bound for `Φ(n / 10000)` at the scale `2 ^ 120`. -/
def cdfBelow (n : Int) : Nat :=
  if n < -80000 then 0 else if n < 0 then tailBelow n.natAbs else if n < 80000 then headBelow n.natAbs
  else headBelow 80000

end Weights

open Weights

/-- A lower bound for `density x`, at the scale `2 ^ 60`. -/
def densityBelow (x : Int) : Nat := pdfBelow x.natAbs 32 / 2 ^ 65

/-- An upper bound for `density x`, at the scale `2 ^ 60`. -/
def densityAbove (x : Int) : Nat := pdfAbove x.natAbs 32 / 2 ^ 65 + 1

/-- A lower bound for `noise x z`, at the scale `2 ^ 60`. It uses `δ / τ = 2 / 3` and the first 18 decimals of `β`. -/
def noiseBelow (x z : Int) : Nat :=
  pdfBelow ((10 ^ 18 * x - 706329503268481628 * z).natAbs + z.natAbs) (15 * 10 ^ 17) * (2 * 999999998 ^ 2) /
    (3 * 10 ^ 18 * 2 ^ 60)

/-- A lower bound for `chance l s`, at the scale `2 ^ 60`. In units of `σ / 10000`, a step of the grid is 2500 and the
thresholds between the labels are -143750, -2552 and 143750. -/
def chanceBelow : Label → Int → Nat
  | .pinnedBlue, s => cdfBelow (-143750 - 2500 * s) / 2 ^ 60
  | .blue, s => (cdfBelow (2500 * s + 143750) + cdfBelow (-2552 - 2500 * s) - 2 ^ 120) / 2 ^ 60
  | .red, s => (cdfBelow (2500 * s + 2552) + cdfBelow (143750 - 2500 * s) - 2 ^ 120) / 2 ^ 60
  | .pinnedRed, s => cdfBelow (2500 * s - 143750) / 2 ^ 60

end Bisection
