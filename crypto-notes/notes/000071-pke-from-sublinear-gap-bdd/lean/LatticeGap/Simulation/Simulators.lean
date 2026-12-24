import LatticeGap.Simulation.Query
import LatticeGap.LatticeAlgorithms.DualGaussian
/-!
# The two simulators (Section 11)

A `Query` holds the lattice `L`, the target `t` and the parity query `p`. The target is written in the basis of `L`, and
dual vectors in the dual basis, so `⟨v, t⟩` is a plain dot product.

Neither simulator has to abort: when a linear system has no solution, which is rare, `Law.cond` returns a uniform value.
-/
noncomputable section
namespace LatticeGap
open Complexity Matrix Real

variable {n : ℕ} (q : Modulus n) (Q : Query n)

instance : Fact q.val.Prime := ⟨q.prime⟩

/-- A noisy linear equation in the closest point, modulo `q`. Its coefficients are those of a Gaussian vector `v` from
`2 ^ (-h) (L* + χ p)`, for a random bit `χ`. Its right side is `⌊⟨v, t⟩ + e + ζ⌋`, where `e` is fresh noise and `ζ` is a
random multiple of `q / 2 ^ h`. -/
def equation (h : ℕ) : Law ((Fin n → ZMod q.val) × ZMod q.val) :=
  (unif F2).bind fun χ => (unif (ZMod (2 ^ h))).bind fun i =>
    (dualGaussian Q.gram (2 ^ h * width n q.val / √2) fun a => χ.val * (Q.mask a).val / 2).bind fun u =>
      let v (a : Fin n) : ℤ := 2 * u a + χ.val * (Q.mask a).val
      let centre : ℚ := (∑ a, v a * (Q.target a).val) / 2 ^ (h + 1) + q.val * i.val / 2 ^ h
      (floorGaussian q.val centre (width n q.val * √Q.τ.val)).map fun ω => (fun a => v a / 2 ^ (h + 1), ω)

/-- `k` independent equations, as a matrix of coefficients and a vector of right sides. -/
def equations (h : ℕ) : Law (Matrix (Fin (side n)) (Fin n) (ZMod q.val) × Vec n q.val) :=
  ((equation q Q h).iid (Fin (side n))).map fun E => (.of fun i => (E i).1, fun i => (E i).2)

/-- The simulator for a public key. It draws two blocks of equations, takes the ratio `A` of their matrices, and uses
`A` to eliminate the closest point. -/
def keySimulator (h : ℕ) : Law (Mat n q.val × Vec n q.val) :=
  (equations q Q h).bind fun E₁ => (equations q Q h).bind fun E₂ =>
    ((unif (Mat n q.val)).cond fun A => E₁.1 + A * E₂.1 = 0).map fun A => (A, E₁.2 + A *ᵥ E₂.2)

/-- The vector `b` and the number `c` of a simulated ciphertext. They come from a block `(V, ω)` of equations and one
more Gaussian vector `u / q + p`, which is wide enough to be uniform by itself. -/
def lastSteps (V : Matrix (Fin (side n)) (Fin n) (ZMod q.val)) (ω : Vec n q.val) : Law (Vec n q.val × ZMod 256) :=
  (dualGaussian Q.gram (√q.val * width n q.val / √2) fun a => q.val * (Q.mask a).val / 2).bind fun u =>
    ((unif (Vec n q.val)).cond fun b => b ᵥ* V = ofInt u).bind fun b =>
      let centre : ℚ := (b ⬝ᵥ ω).val / q.val - ∑ a, (u a / q.val + (Q.mask a).val / 2) * (Q.target a).val
      (floorGaussian 256 (256 * centre) (256 * (width n q.val / √q.val) * √Q.τ.val)).map fun c => (b, c)

/-- The simulator for a ciphertext under a uniform key. Bob's vector is made just as a public key is. -/
def cipherSimulator : Law ((Mat n q.val × Vec n q.val) × Vec n q.val × ZMod 256) :=
  (equations q { Q with mask := 0 } 0).bind fun E₁ => (equations q { Q with mask := 0 } 0).bind fun E₂ =>
    ((unif (Mat n q.val)).cond fun A => E₁.1 + A * E₂.1 = 0).bind fun A =>
      (lastSteps q Q E₂.1 E₂.2).map fun p => ((Aᵀ, p.1), E₁.2 + A *ᵥ E₂.2, p.2)

end LatticeGap
