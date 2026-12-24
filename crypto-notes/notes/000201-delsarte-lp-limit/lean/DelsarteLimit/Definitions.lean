import Mathlib
import Shared.Algebra.Codes.Defs

/-! # Delsarte's program, the curve, ripples and biases

A sequence `(A₀, …, A_N)` is a function `A : ℕ → ℝ`, whose values beyond `N` play no part. -/

noncomputable section

open Finset Polynomial Real

namespace DelsarteLimit

/-! ## The program (Section 1.1) -/

/-- The number of codewords at distance `w` from an average codeword. -/
def distanceDistribution {N : ℕ} (code : Finset (Fin N → Bool)) (w : ℕ) : ℝ :=
  #{pair ∈ code ×ˢ code | hammingDist pair.1 pair.2 = w} / #code

/-- The size `|A|` of a sequence. -/
def size (N : ℕ) (A : ℕ → ℝ) : ℝ := ∑ w ∈ range (N + 1), A w

/-- The dual sequence: the coefficients of the MacWilliams transform `|A|⁻¹ ∑ A_w (1 + t)^(N - w) (1 - t)^w`. -/
def dual (N : ℕ) (A : ℕ → ℝ) (j : ℕ) : ℝ :=
  (∑ w ∈ range (N + 1), A w * ((1 + X) ^ (N - w) * (1 - X) ^ w : ℝ[X]).coeff j) / size N A

/-- Delsarte's constraints. -/
structure Feasible (N : ℕ) (A : ℕ → ℝ) : Prop where
  zero : A 0 = 1
  nonneg : ∀ w, 0 ≤ A w
  dual_nonneg : ∀ j, 0 ≤ dual N A j

/-- The sequence `A` has distance at least `d`. -/
def HasDistance (A : ℕ → ℝ) (d : ℝ) : Prop := ∀ w : ℕ, 0 < w → w < d → A w = 0

/-- The value of Delsarte's program: the largest size of a feasible sequence of distance at least `δ N`. -/
def LP (N : ℕ) (δ : ℝ) : ℝ := sSup (size N '' {A | Feasible N A ∧ HasDistance A (δ * N)})

/-! ## The curve (Section 1.2) -/

/-- The complete elliptic integral of the first kind. It diverges at `k = 1`, where its value never matters. -/
def ellipticK (k : ℝ) : ℝ := ∫ θ in 0..π / 2, 1 / √(1 - k ^ 2 * sin θ ^ 2)

/-- The complete elliptic integral of the second kind. -/
def ellipticE (k : ℝ) : ℝ := ∫ θ in 0..π / 2, √(1 - k ^ 2 * sin θ ^ 2)

/-- The distance `α(k)`, which runs from `0` up to `1/2 - 1/π`. -/
def alpha (k : ℝ) : ℝ := 1 / 2 - ellipticE k / π

/-- The distance `β(k)`, which runs from `1/2` down to `1/2 - 1/π`. -/
def beta (k : ℝ) : ℝ := 1 / 2 - (ellipticE k - (1 - k ^ 2) * ellipticK k) / (π * k)

/-- The rate `R(k)`, which runs from `0` up to `1/2`. -/
def rate (k : ℝ) : ℝ := (∫ x in 0..k, ellipticK √(1 - x ^ 2) * (ellipticK x - ellipticE x) / x) / (π * log 2)

/-- The curve `R*`, defined by `R*(β(k)) = R(k)` and `R*(α(k)) = 1 - R(k)` for `0 < k ≤ 1`.
The statement `CurveShape` says that these equations hold, and determine it on `(0, 1/2)`. -/
def curve (δ : ℝ) : ℝ :=
  if δ < 1 / 2 - 1 / π then 1 - rate (Function.invFunOn alpha (Set.Ioc 0 1) δ)
  else rate (Function.invFunOn beta (Set.Ioc 0 1) δ)

/-! ## What the largest sequences look like (Sections 2 to 4)

The two main theorems do not mention the remaining definitions. -/

/-- `A` is a feasible sequence of distance at least `δ N` and rate at least `R*(δ) - η`. -/
structure NearCurve (δ η : ℝ) (N : ℕ) (A : ℕ → ℝ) : Prop where
  feasible : Feasible N A
  distance : HasDistance A (δ * N)
  large : (2 : ℝ) ^ ((curve δ - η) * N) ≤ size N A

/-- The binomial sequence of the same size as `A`, which is what a random code would give. -/
def binomialEntry (N : ℕ) (A : ℕ → ℝ) (w : ℕ) : ℝ := size N A * N.choose w / 2 ^ N

/-- Up to weight `N / 2`, no entry but the zeroth is more than `K` times binomial. -/
def AtMostBinomial (N : ℕ) (A : ℕ → ℝ) (K : ℝ) : Prop := ∀ w, 0 < w → 2 * w ≤ N → A w ≤ K * binomialEntry N A w

/-- The strength of the ripple of frequency `θ` at weight `x N`: divide the entries by the binomial ones, and take their
Fourier coefficient in a binomial window around `x N`. It is `|F(s)| / V(|s|)` of Section 13,
at `s = e^(iθ) x / (1 - x)`. -/
def ripple (N : ℕ) (A : ℕ → ℝ) (x θ : ℝ) : ℝ :=
  ‖∑ w ∈ Icc 1 N, (N.choose w * x ^ w * (1 - x) ^ (N - w) * (A w / binomialEntry N A w) : ℝ) *
    Complex.exp (w * θ * Complex.I)‖

/-- The relative distance `x ≤ 1/2` exceeds the Elias–Bassalygo distance at rate `R`, which is `2 ρ (1 - ρ)` for the
`ρ < 1/2` whose entropy is `1 - R` bits. -/
def BeyondElias (R x : ℝ) : Prop := ∃ ρ ∈ Set.Ioc (0 : ℝ) (1 / 2), x = 2 * ρ * (1 - ρ) ∧ 1 - R < binEntropy ρ / log 2

/-- The bias at frequency `m` of the inner product between two sets of vectors is at least `b` (Section 12).
We may first multiply by a phase that depends on the one vector and a phase that depends on the other. -/
def BiasAtLeast {p N : ℕ} (m : ZMod p) (S T : Finset (Fin N → ZMod p)) (b : ℝ) : Prop :=
  ∃ f g : (Fin N → ZMod p) → ℂ, (∀ x, ‖f x‖ ≤ 1) ∧ (∀ y, ‖g y‖ ≤ 1) ∧
    b ≤ ‖∑ x ∈ S, ∑ y ∈ T, f x * g y * Complex.exp (2 * π * Complex.I * (m * (x ⬝ᵥ y)).val / p)‖ / (#S * #T)

end DelsarteLimit
