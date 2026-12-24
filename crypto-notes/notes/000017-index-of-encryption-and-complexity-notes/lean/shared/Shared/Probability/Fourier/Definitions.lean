import Shared.Probability.Definitions

/-!
# Fourier analysis on the Boolean cube

The cube is `ι → B`, with bits `B = Bool` or `B = ZMod 2`, under the uniform law. The conventions are those of
O'Donnell's *Analysis of Boolean Functions*. A Boolean function `f` is studied through `fun x => bitSign (f x)`.
-/

noncomputable section

/-- A type of bits. -/
class BitType (B : Type) where
  /-- Which of the two bits is "true". -/
  toBool : B ≃ Bool

instance : BitType Bool := ⟨Equiv.refl _⟩
instance : BitType (ZMod 2) := ⟨fun b => b = 1, fun b => if b then 1 else 0, by decide, by decide⟩

variable {ι : Type*} {B : Type} [BitType B]

/-- `(-1)ᵇ`: the bit `true` or `1` has sign `-1`, and the bit `false` or `0` has sign `1`. -/
def bitSign (b : B) : ℝ := if BitType.toBool b then -1 else 1

namespace Cube

/-- The character `χ_S(x)`, the sign of the parity of the bits in `S`. -/
def chi (S : Finset ι) (x : ι → B) : ℝ := ∏ i ∈ S, bitSign (x i)

/-- The point `x` with bit `i` flipped. -/
def flipAt [DecidableEq ι] (i : ι) (x : ι → B) : ι → B :=
  Function.update x i (BitType.toBool.symm (!BitType.toBool (x i)))

variable [Fintype ι] [Finite B] [Nonempty B]

/-- The Fourier coefficient `f̂(S) = E[f χ_S]`. -/
def coeff (f : (ι → B) → ℝ) (S : Finset ι) : ℝ := (unif (ι → B)).ex fun x => f x * chi S x

/-- `f` is a real polynomial of degree at most `d`. -/
def DegreeLE (f : (ι → B) → ℝ) (d : ℕ) : Prop := ∀ S : Finset ι, d < S.card → coeff f S = 0

/-- The Fourier weight at level `k`: the sum of `f̂(S)²` over `|S| = k`. -/
def levelWeight (f : (ι → B) → ℝ) (k : ℕ) : ℝ := ∑ S ∈ Finset.univ.powersetCard k, coeff f S ^ 2

/-- The Fourier growth `L_{1,k}`: the sum of `|f̂(S)|` over `|S| = k`. -/
def levelL1 (f : (ι → B) → ℝ) (k : ℕ) : ℝ := ∑ S ∈ Finset.univ.powersetCard k, |coeff f S|

/-- The influence of coordinate `i`. If `f` has values `±1`, it is the probability that flipping bit `i` changes `f`. -/
def influence [DecidableEq ι] (f : (ι → B) → ℝ) (i : ι) : ℝ :=
  (unif (ι → B)).ex fun x => ((f x - f (flipAt i x)) / 2) ^ 2

/-- The noise operator `T_ρ`, which multiplies `f̂(S)` by `ρ^|S|`. -/
def noiseOp (ρ : ℝ) (f : (ι → B) → ℝ) (x : ι → B) : ℝ := ∑ S : Finset ι, ρ ^ S.card * coeff f S * chi S x

/-- The Fourier coefficient of a function on `F₂ⁿ` at a vector `y`, which is `E[f(x) (-1)^⟨y, x⟩]`. -/
def coeffAt (f : (ι → ZMod 2) → ℝ) (y : ι → ZMod 2) : ℝ := (unif (ι → ZMod 2)).ex fun x => f x * bitSign (y ⬝ᵥ x)

end Cube

/-- The bias of a law on `F₂ⁿ` under the linear test `y`, which is `E[(-1)^⟨y, x⟩]`. -/
def Law.bias [Fintype ι] (μ : Law (ι → ZMod 2)) (y : ι → ZMod 2) : ℝ := μ.ex fun x => bitSign (y ⬝ᵥ x)

/-- The law is `ε`-biased: every nonzero linear test has bias at most `ε`. -/
def Law.SmallBias [Fintype ι] (μ : Law (ι → ZMod 2)) (ε : ℝ) : Prop := ∀ y, y ≠ 0 → |μ.bias y| ≤ ε
