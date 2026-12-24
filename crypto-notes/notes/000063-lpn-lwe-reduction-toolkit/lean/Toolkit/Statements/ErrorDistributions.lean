import Toolkit.Definitions.Reductions
import Shared.Probability.Gaussian.Definitions
/-! # Statements of Section 6: other error distributions -/
namespace Toolkit
noncomputable section
open Matrix

/-! ## One problem that is hard if either LWE or LPN is -/

/-- The distribution of `u + w (x₀ + 2 x₁ + ⋯ + 2 ^ (k - 1) x_{k-1})`, where `u` is uniform on `a, …, a + w - 1` and the `xᵢ`
are independent bits that equal 1 with probability `τ` (for `0 ≤ τ ≤ 1`). -/
def smallPlusSparseError (a : ℤ) (w : ℕ) [NeZero w] (k : ℕ) (τ : ℝ) : Law ℤ :=
  conv (interval a w) (((lpnError (ZMod 2) τ).iid (Fin k)).map fun x => w * ∑ i : Fin k, 2 ^ i.val * ((x i).val : ℤ))

/-- Reading a bit as a residue modulo `q` is one step. -/
abbrev ReadsBits (B : Operations) (q : ℕ) := Computes B (fun x : ZMod 2 => (x.val : ZMod q)) 1

/-- **Theorem 6.1.** Let `q = 2 ^ k w`. Two sources of the same size reduce to LWE with that error: (a) LWE with the small
error `u` alone, and (b) binary LPN with error rate `τ`. -/
def SmallPlusSparse : Prop :=
  ∀ (B : Operations) (n m q w k c : ℕ) [NeZero q] [NeZero w] [Arith B (ZMod q)] (a : ℤ) (τ : ℝ),
    q = 2 ^ k * w → 1 ≤ k → ReadsBits B q → Draws B (inRing (ZMod q) (interval a w)) 1 → Draws B (lpnError (ZMod 2) τ) c →
    let target := LWE n m q (smallPlusSparseError a w k τ)
    Reduces B (LWE n m q (interval a w)).adv target.adv (steps := k * (m + 1) * (c + 8)) (bound := fun ε => ε) ∧
    Reduces B (LPN (ZMod 2) n m τ).adv target.adv
      (programs := k) (steps := (m + 1) * (10 * n + k * (c + 8) + 22)) (bound := fun ε => k * ε)

/-- The numerical case: a small error uniform on `[-8, 7]`, and twelve sparse bits above it. -/
def SmallPlusSparse.Sized : Prop :=
  ∀ (B : Operations) [Arith B (ZMod (2 ^ 16))], ReadsBits B (2 ^ 16) →
    Draws B (inRing (ZMod (2 ^ 16)) (interval (-8) 16)) 1 → Draws B (lpnError (ZMod 2) (1 / 256)) 16 →
    let target := LWE (2 ^ 15) (2 ^ 16) (2 ^ 16) (smallPlusSparseError (-8) 16 12 (1 / 256))
    Reduces B (LWE (2 ^ 15) (2 ^ 16) (2 ^ 16) (interval (-8) 16)).adv target.adv (steps := 2 ^ 25) (bound := fun ε => ε) ∧
    Reduces B (LPN (ZMod 2) (2 ^ 15) (2 ^ 16) (1 / 256)).adv target.adv
      (programs := 12) (steps := 2 ^ 35) (bound := fun ε => 12 * ε)

/-! ## Error-free samples -/

/-- The paper's `χ^{+J}`: an error from `χ`, followed by `J` zeros. -/
def withZeros {R : Type} [Zero R] {m : ℕ} (χ : Law (Fin m → R)) (J : ℕ) : Law (Fin (m + J) → R) :=
  χ.map fun e => Fin.append e 0

/-- The paper's `ν`: the fraction of the elements of `R` that are not units. -/
def nonUnits (R : Type) [Ring R] [Finite R] : ℝ := (unif R).pr fun x => ¬ IsUnit x

/-- **Lemma 6.2.** `J` more unknowns buy `J` error-free samples, (a) over a local ring and (b) over any finite
commutative ring, if `J ≤ n`. -/
def ErrorFreeSamples : Prop :=
  ∀ (B : Operations) (R : Type) [CommRing R] [Finite R] [Arith B R] (n m J : ℕ) (χ : Law (Fin m → R)),
    let target := Plain R (n + J) (m + J) (withZeros χ J)
    (∀ ρ c, LocalWithResidue R ρ → Draws B (uniformGL R (Fin (n + J))) c →
      ReducesBoth B (Plain R n m χ) target
        (steps := c + 2 * (m + J + 1) * (n + J + 2) ^ 2) (bound := fun ε => ε + (ρ : ℝ)⁻¹ ^ n / (ρ - 1))) ∧
    (J ≤ n →
      ReducesBoth B (Plain R n m χ) target
        (steps := (m + J + 3) * (4 * J + 8) * (n + J + 4)) (bound := fun ε => ε + 2 * J * nonUnits R ^ (n - J + 1)))

/-! ## Any nearby distribution, with two calls -/

/-- **Equation (6.1).** The gap of the solver `D` at a fixed secret and error. -/
def gap {R m n : Type} [Ring R] [Finite R] [Fintype m] [Fintype n]
    (D : Samples R m n → Law Bool) (s : n → R) (e : m → R) : ℝ :=
  (unif (Matrix m n R) >>= fun A => D (A, A *ᵥ s + e)).pr (· = true) - (unif (Samples R m n) >>= D).pr (· = true)

/-- **Lemma 6.3.** With two error-free samples and two calls, one program has an advantage of at least half the mean
square of the gap. -/
def MeanSquareGap : Prop :=
  ∀ (B : Operations) (R : Type) [CommRing R] [Finite R] [Arith B R] (n m c : ℕ), Draws B (unif Bool) c →
    ∃ W : (Samples R (Fin m) (Fin n) → Law Bool) → Samples R (Fin (m + 2)) (Fin n) → Law Bool,
      Calls B W 2 (2 * c + 12 * (m + 4) * (n + 3)) ∧
      ∀ σ χ D,
        (σ.ex fun s => χ.ex fun e => gap D s e ^ 2) / 2 ≤ { Plain R n (m + 2) (withZeros χ 2) with secret := σ }.adv (W D)

/-- The Rényi divergence of order two satisfies `R₂(χ' ‖ χ) ≤ K`: the support of `χ'` lies in that of `χ`, and
`∑ χ'(x)² / χ(x) ≤ K`. -/
def Renyi₂ {α : Type} (χ' χ : Law α) (K : ℝ) : Prop :=
  χ'.support ⊆ χ.support ∧ (χ'.ex fun x => χ'.mass x / χ.mass x) ≤ K

/-- **Theorem 6.4.** Two more unknowns and two calls allow any nearby distributions of the error and the secret, with a
square root in the bound. The divergences `K` and `L` are those of whole vectors. -/
def OtherLaw : Prop :=
  ∀ (B : Operations) (R : Type) [CommRing R] [Finite R] [Arith B R] (ρ n m c c' : ℕ)
    (χ χ' : Law (Fin m → R)) (σ : Law (Fin (n + 2) → R)) (K L : ℝ),
    LocalWithResidue R ρ → Renyi₂ χ' χ K → Renyi₂ σ (unif _) L →
    Draws B (unif Bool) c → Draws B (uniformGL R (Fin (n + 2))) c' →
    Reduces B (Plain R n m χ).adv { Plain R (n + 2) m χ' with secret := σ }.adv
      (calls := 2) (steps := 2 * c + c' + 2 * (m + 3) * (n + 8) ^ 2)
      (bound := fun ε => √(2 * K * L * (ε + (ρ : ℝ)⁻¹ ^ n / (ρ - 1))))

/-- The case in Table 1: the error vector is conditioned on an event of probability at least `1 / K`. -/
def OtherLaw.Conditioned : Prop :=
  ∀ (B : Operations) (R : Type) [CommRing R] [Finite R] [Arith B R] (ρ n m c c' : ℕ)
    (χ : Law (Fin m → R)) (E : (Fin m → R) → Prop) (K : ℝ),
    LocalWithResidue R ρ → 0 < K → 1 / K ≤ χ.pr E → Draws B (unif Bool) c → Draws B (uniformGL R (Fin (n + 2))) c' →
    Reduces B (Plain R n m χ).adv (Plain R (n + 2) m (χ.cond E)).adv
      (calls := 2) (steps := 2 * c + c' + 2 * (m + 3) * (n + 8) ^ 2)
      (bound := fun ε => √(2 * K * (ε + (ρ : ℝ)⁻¹ ^ n / (ρ - 1))))

/-- The numerical case: 2048 binomial errors, conditioned on any event of probability at least one half. -/
def OtherLaw.Sized : Prop :=
  ∀ (B : Operations) [Arith B (ZMod (2 ^ 16))] (E : (Fin 2048 → ZMod (2 ^ 16)) → Prop),
    let source := LWE 1022 2048 (2 ^ 16) (Bin 8)
    1 / 2 ≤ source.error.pr E → Draws B (unif Bool) 1 → Draws B (uniformGL (ZMod (2 ^ 16)) (Fin 1024)) (2 ^ 34) →
    Reduces B source.adv (Plain _ 1024 2048 (source.error.cond E)).adv
      (calls := 2) (steps := 2 ^ 35) (bound := fun ε => 2 * √(ε + 2⁻¹ ^ 1022))

/-! ## Simple samplers, with one call -/

/-- **Theorem 6.5.** Let `ψ'` be a combination of shifts of `ψ`, with weights `μ` of either sign, up to a remainder of total
mass `β`. Then independent errors from `ψ` reduce to independent errors from `ψ'`, with `J` more unknowns. -/
def CheapSampler : Prop :=
  ∀ (B : Operations) (R : Type) [CommRing R] [Fintype R] [Arith B R] (n m J c : ℕ) (ψ ψ' : Law R) (μ : R → ℝ) (β L θ : ℝ),
    ∑ x, |ψ'.mass x - ∑ t, μ t * ψ.mass (x - t)| ≤ β → ∑ t, |μ t| + β ≤ L → J ≤ n → 1 ≤ θ → (∀ p, Draws B (coin p) c) →
    ReducesBoth B (Plain R n m (ψ.iid _)) (Plain R (n + J) m (ψ'.iid _))
      (steps := 2 * m * Fintype.card R * (c + 17) + (m + J + 3) * (4 * J + 17) * (n + J + 7))
      (bound := fun ε => L ^ m * (ε + 2 * J * nonUnits R ^ (n - J + 1)) + (L + β * (θ - 1)) ^ m / θ ^ (J + 1))

/-- The width `σ`, about 3.2, for which the Gaussian weight `exp (-x² / 2σ²)` is the paper's `(20 / 21) ^ x²`. -/
def gaussianWidth : ℝ := √(1 / (2 * Real.log (21 / 20)))

/-- The discrete Gaussian of that width, cut to `[-b, b]`. -/
def gaussian (b : ℕ) : Law ℤ := truncatedGaussian gaussianWidth b

/-- `ψ` is the discrete Gaussian of that width, modulo `2 ^ 16`. It may be taken on all the integers, or on `[-46, 46]`
as in the paper's numerical case. -/
def TrueGaussian (ψ : Law (ZMod (2 ^ 16))) : Prop :=
  ψ = discreteGaussianMod (2 ^ 16) gaussianWidth ∨ ψ = inRing _ (gaussian 46)

/-- The numerical case: cutting the Gaussian to `[-13, 13]` takes 18 more unknowns, and replacing it by a sum of coin flips
takes 106. -/
def CheapSampler.Sized : Prop :=
  ∀ (B : Operations) [Arith B (ZMod (2 ^ 16))] (ψ : Law (ZMod (2 ^ 16))), TrueGaussian ψ → (∀ p, Draws B (coin p) 1) →
    ReducesBoth B (Plain _ 1024 2048 (ψ.iid _)) (LWE (1024 + 18) 2048 (2 ^ 16) (gaussian 13))
      (steps := 2 ^ 33) (bound := fun ε => 1.14 * ε + 2⁻¹ ^ 128) ∧
    ReducesBoth B (Plain _ 1024 2048 (ψ.iid _)) (LWE (1024 + 106) 2048 (2 ^ 16) (Bin 21))
      (steps := 2 ^ 33) (bound := fun ε => 2.48 * ε + 2⁻¹ ^ 128)

/-- Why the numerical case needs an idea. The Gaussian on `[-46, 46]` has standard deviation 3.2, and among 2048 draws
from it there is a 4.6% chance that one lies beyond the cut. -/
def GaussianTails : Prop :=
  let ψ := gaussian 46
  |√(ψ.ex fun x => (x : ℝ) ^ 2) - 3.2| ≤ 0.005 ∧ |((ψ.iid (Fin 2048)).pr fun e => ∃ i, 13 < |e i|) - 0.046| ≤ 0.0005

end
end Toolkit
