import LatticeGap.Definitions.Scheme
import Shared.Probability.Basic
/-!
# The distributions that are simulated (Sections 11.2 and 11.3)

In each of them the variance of the noise is `ν` times that of the scheme.
-/
noncomputable section
namespace LatticeGap
open Complexity Matrix Real

variable (n q : ℕ) [NeZero q]

/-- One entry of noise, blurred by a random multiple of `q / 2 ^ h`. -/
def blurredNoise (h : ℕ) (ν : ℝ) : Law (ZMod q) :=
  (unif (ZMod (2 ^ h))).bind fun i => floorGaussian q (q * i.val / 2 ^ h) (width n q * √ν)

/-- A public key `(A, e + As)` whose noise has been blurred `h` times. This is the paper's `W_h`. -/
def blurredKey (h : ℕ) (ν : ℝ) : Law (Mat n q × Vec n q) :=
  let χ := (blurredNoise n q h ν).iid (Fin (side n))
  (unif (Mat n q)).bind fun A => χ.bind fun e => χ.map fun s => (A, e + A *ᵥ s)

/-- A uniform public key, with Bob's message for the bit `μ`. -/
def underUniformKey (μ : F2) (ν : ℝ) : Law ((Mat n q × Vec n q) × Vec n q × ZMod 256) :=
  let χ := (floorGaussian q 0 (width n q * √ν)).iid (Fin (side n))
  (unif (Mat n q)).bind fun A => (unif (Vec n q)).bind fun b => χ.bind fun f => χ.bind fun r =>
    (floorGaussian 256 (256 * ((b ⬝ᵥ r).val / q + μ.val / 2)) (256 * (width n q / √q) * √ν)).map fun c =>
      ((A, b), f + Aᵀ *ᵥ r, c)

end LatticeGap
