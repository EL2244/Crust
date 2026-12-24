import DelsarteLimit.Definitions

/-! # The limit of Delsarte's linear program, and why binary codes fall short of it

The paper's two theorems are `Limit` and `Gap`, which are proved in `Main.lean`. The README says where the other
statements are proved. -/

open Filter Topology Real Set

namespace DelsarteLimit

/-- Delsarte's bound (Section 1.1). The distance distribution of a code is a solution of the program, so no code is
larger than the program's value. -/
def DelsarteBound : Prop :=
  ∀ (N : ℕ) (δ : ℝ) (code : Finset (Fin N → Bool)),
    code.Nonempty → Code.DistanceAtLeast (code : Set (Fin N → Bool)) (δ * N) →
    Feasible N (distanceDistribution code) ∧ HasDistance (distanceDistribution code) (δ * N) ∧
      size N (distanceDistribution code) = code.card ∧ code.card ≤ LP N δ

/-- As `k` goes from `0` to `1`, `α` increases from `0` to `1/2 - 1/π`, `β` decreases from `1/2` to `1/2 - 1/π`,
and `R` increases from `0` to `1/2` (Section 1.2). -/
def Branches : Prop :=
  StrictMonoOn alpha (Ioc 0 1) ∧ alpha '' Ioc 0 1 = Ioc 0 (1 / 2 - 1 / π) ∧
    StrictAntiOn beta (Ioc 0 1) ∧ beta '' Ioc 0 1 = Ico (1 / 2 - 1 / π) (1 / 2) ∧
    StrictMonoOn rate (Ioc 0 1) ∧ rate '' Ioc 0 1 = Ioc 0 (1 / 2)

/-- The two branches cover `(0, 1/2)` and join into a continuous decreasing curve, which has rate `1/2` at distance
`1/2 - 1/π` (Section 1.2). -/
def CurveShape : Prop :=
  alpha '' Ioc 0 1 ∪ beta '' Ioc 0 1 = Ioo 0 (1 / 2) ∧
    (∀ k ∈ Ioc 0 1, curve (beta k) = rate k ∧ curve (alpha k) = 1 - rate k) ∧
    ContinuousOn curve (Ioo 0 (1 / 2)) ∧ StrictAntiOn curve (Ioo 0 (1 / 2)) ∧ curve (1 / 2 - 1 / π) = 1 / 2

/-- The rate has the closed form in which Salmon gives the curve (Section 1.2). -/
def ClosedForm : Prop :=
  ∀ k ∈ Ioc (0 : ℝ) 1, rate k * log 2 =
    log 2 / 2 - log k / 4 - (1 - k ^ 2) * ellipticK k * ellipticK √(1 - k ^ 2) / (2 * π)

/-- At a distance of one quarter, the curve has the value `0.3496` to four places. -/
def AtAQuarter : Prop := |curve (1 / 4) - 0.3496| < 0.00005

/-- **Theorem 1.1.** The rate of Delsarte's program tends to the curve. -/
def Limit : Prop :=
  ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), Tendsto (fun N : ℕ => logb 2 (LP N δ) / N) atTop (𝓝 (curve δ))

/-- **Theorem 1.2.** Binary codes, linear or not, stay strictly below the curve. -/
def Gap : Prop :=
  ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∃ c > 0, ∀ᶠ N : ℕ in atTop, ∀ code : Finset (Fin N → Bool),
    Code.DistanceAtLeast (code : Set (Fin N → Bool)) (δ * N) → code.card ≤ (2 : ℝ) ^ ((curve δ - c) * N)

/-- So the program overestimates the size of the best code by an exponential factor. -/
def Overestimate : Prop :=
  ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∃ c > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ code : Finset (Fin N → Bool),
    Code.DistanceAtLeast (code : Set (Fin N → Bool)) (δ * N) → (2 : ℝ) ^ (c * N) * code.card ≤ LP N δ

/-! ## How the program is fooled -/

/-- **Proposition 9.1.** Take the histogram of a random code of any rate below the curve, and erase its short distances.
It becomes feasible again if we change the other entries by exponentially small fractions. -/
def Erasure : Prop :=
  ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ R ∈ Ioo 0 (curve δ), ∃ c > 0, ∀ᶠ N : ℕ in atTop, ∃ A,
    Feasible N A ∧ HasDistance A (δ * N) ∧ size N A = 2 ^ (R * N) ∧
      ∀ w : ℕ, δ * N ≤ w → |A w - binomialEntry N A w| ≤ exp (-c * N) * binomialEntry N A w

/-! ## Why codes fall short

The paper speaks of sequences of rate `R*(δ) + o(1)` and of factors `e^o(N)`. Here the quantifiers are written out. -/

/-- A sequence on the curve never exceeds a random code by an exponential factor, up to weight `N / 2`
(Proposition 10.4 and Lemma 13.2). -/
def NoExcess : Prop :=
  ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ ε > 0, ∃ η > 0, ∀ᶠ N : ℕ in atTop, ∀ A,
    NearCurve δ η N A → AtMostBinomial N A (exp (ε * N))

/-- A sequence on the curve has ripples whose spacing drifts (Proposition 11.1 and Lemma 13.2). The ripple of frequency
`θ` lies at weight `x(θ) N`, where `x` rises from the minimum distance to beyond the Elias–Bassalygo distance. At
distance `β(k)` it rises to `1/2` and the frequency to `arcsin k`; at distance `α(k)` it rises to the paper's `J₁` and
the frequency to `π/2`. On no interval of frequencies are these ripples exponentially faint. -/
def Ripples : Prop :=
  ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∃ Θ ∈ Ioc 0 (π / 2), ∃ x : ℝ → ℝ,
    ContinuousOn x (Icc 0 Θ) ∧ StrictMonoOn x (Icc 0 Θ) ∧ x 0 = δ ∧ BeyondElias (curve δ) (x Θ) ∧
    (∀ k ∈ Ioc 0 1, (δ = beta k → Θ = arcsin k ∧ x Θ = 1 / 2) ∧
      (δ = alpha k → Θ = π / 2 ∧ x Θ = 1 / 2 - √(1 - k ^ 2) * ellipticK k / π)) ∧
    ∀ θ₁ θ₂, 0 ≤ θ₁ → θ₁ < θ₂ → θ₂ ≤ Θ → ∀ ε > 0, ∃ η > 0, ∀ᶠ N : ℕ in atTop, ∀ A,
      NearCurve δ η N A → ∃ θ ∈ Icc θ₁ θ₂, exp (-ε * N) ≤ ripple N A (x θ) θ

/-- Hence, for every large prime `p`, a sequence on the curve is biased modulo `p` at some weight `x₀ N` in a fixed
range beyond the Elias–Bassalygo distance: arbitrarily close to that weight, it has a ripple of frequency exactly
`2 π m / p` that is not exponentially faint. (Here `p` need not even be prime.) -/
def CurveIsBiased : Prop :=
  ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∃ x₁ x₂ : ℝ, BeyondElias (curve δ) x₁ ∧ x₂ < 1 / 2 ∧ ∀ᶠ p : ℕ in atTop,
    ∃ x₀ ∈ Icc x₁ x₂, ∃ m : ℕ, ¬ p ∣ m ∧ ∀ c > 0, ∃ η > 0, ∀ᶠ N : ℕ in atTop, ∀ A, NearCurve δ η N A →
      ∃ x, |x - x₀| ≤ c ∧ exp (-c * N) < ripple N A x (2 * π * m / p)

/-- **Lemma 12.1.** A bias of the inner product at one nonzero frequency gives a bias at the lowest frequency. -/
def BiasSpreads : Prop :=
  ∀ p : ℕ, p.Prime → ∀ γ > 0, ∃ ζ > 0, ∀ᶠ N : ℕ in atTop, ∀ (S T : Finset (Fin N → ZMod p)) (m : ZMod p), m ≠ 0 →
    BiasAtLeast m S T (exp (-ζ * N)) → BiasAtLeast 1 S T (exp (-γ * N))

/-- **Theorem 13.1.** Beyond the Elias–Bassalygo distance, a code that is at most binomial has no ripple of frequency
`2 π m / p` for a large prime `p`, nor one of nearly that frequency. -/
def CodesAreUnbiased : Prop :=
  ∀ R ∈ Ioo (0 : ℝ) 1, ∀ x₁ x₂ : ℝ, BeyondElias R x₁ → x₂ < 1 / 2 → ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ x₀ ∈ Icc x₁ x₂, ∀ m : ℕ, ¬ p ∣ m → ∃ c > 0, ∀ᶠ N : ℕ in atTop, ∀ code : Finset (Fin N → Bool),
      (2 : ℝ) ^ (R * N) ≤ code.card → AtMostBinomial N (distanceDistribution code) (exp (c * N)) →
      ∀ x θ, |x - x₀| ≤ c → |θ - 2 * π * m / p| ≤ c → ripple N (distanceDistribution code) x θ ≤ exp (-c * N)

end DelsarteLimit
