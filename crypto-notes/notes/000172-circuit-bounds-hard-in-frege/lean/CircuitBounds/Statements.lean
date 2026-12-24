import CircuitBounds.Definitions
/-!
# What is proved

Everything is unconditional, and holds for every function `f`. A refutation counts as short if its size is polynomial in
the length `2 ^ n` of the truth table. `Checks.lean` shows that the formula means what it should, and that bounded-depth Frege
does refute it if `f` is hard. So do the other systems, by `TryingEveryCircuit`.
-/
namespace CircuitBounds
open ProofSystems Filter

/-! ## Bounded-depth Frege -/

/-- **Theorem 1.1.** If (Cn)^(25d) ≤ s ≤ 2^n, every depth-`d` refutation of Circuit_s(f) has at least 2^(s^(1/(25d)) / C)
distinct subformulas. -/
def FregeLowerBound : Prop :=
  ∀ F : Frege.System, ∃ C : ℝ, 0 < C ∧ ∀ d n s : ℕ, 0 < d → 0 < n → (C * n) ^ (25 * d) ≤ s → s ≤ 2 ^ n →
    ∀ f : Input n → Bool, NeedsFregeSize F d (circuitFormula s f) (2 ^ ((s : ℝ) ^ (1 / (25 * d) : ℝ) / C))

/-- **A lower bound of `n ^ c` gates has no short proof of depth below `c / 25`.** -/
def NoShortFregeProofs : Prop :=
  ∀ (F : Frege.System) (d k : ℕ) (c : ℝ), 0 < d → 25 * d < c → ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, (n : ℝ) ^ c ≤ s →
    ∀ f : Input n → Bool, NeedsFregeSize F d (circuitFormula s f) ((2 ^ n) ^ k)

/-- **No superpolynomial lower bound has a short proof in bounded-depth Frege.** -/
def NoShortProofsOfSuperpolynomialBounds : Prop :=
  ∀ (F : Frege.System) (d k : ℕ) (s : ℕ → ℕ), Shared.Superpolynomial s → ∀ᶠ n : ℕ in atTop,
    ∀ f : Input n → Bool, NeedsFregeSize F d (circuitFormula (s n) f) ((2 ^ n) ^ k)

/-- **To remove the limit `c / 25`, for even one `c`, would prove a superpolynomial lower bound for Frege systems of
unrestricted depth** (Section 6). It would be enough to reach the size `2 ^ n`, for exactly `n ^ c` gates, in one complete
system `G`. -/
def RemovingTheLimit : Prop :=
  ∀ (G : Frege.System) basis, G.Complete basis → .const false ∈ basis →
  (∃ c : ℕ, ∀ d : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ f : Input n → Bool, NeedsFregeSymbols G basis d (circuitFormula (n ^ c) f) (2 ^ n)) →
  ∀ F : Frege.System, ¬PolynomiallyBounded F

/-- **So would an exponent `ε d = ω(1/d)` in the place of `1 / (25d)`**, even for `s ≥ (Cn)^(r d)` with any function `r`. -/
def ImprovingTheExponent : Prop :=
  ∀ (G : Frege.System) basis, G.Complete basis → .const false ∈ basis →
  (∃ (ε : ℕ → ℝ) (r : ℕ → ℕ) (C : ℝ), Tendsto (fun d : ℕ => d * ε d) atTop atTop ∧ 0 < C ∧
    ∀ d n s : ℕ, 0 < d → 0 < n → (C * n) ^ r d ≤ s → s ≤ 2 ^ n →
      ∀ f : Input n → Bool, NeedsFregeSymbols G basis d (circuitFormula s f) (2 ^ ((s : ℝ) ^ ε d / C))) →
  ∀ F : Frege.System, ¬PolynomiallyBounded F

/-! ## Sum-of-squares, polynomial calculus and resolution -/

/-- **Theorem 1.2.** If s ≥ C n log² n log log n, every refutation of Circuit_s(f) has size at least
2^(s / (C log² s log log s)). -/
def AlgebraicLowerBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n s : ℕ, 4 ≤ n → C * n * Λ n ≤ s →
    ∀ f : Input n → Bool, NeedsAlgebraicSize (circuitFormula s f) (2 ^ (s / (C * Λ s)))

/-- **Even a lower bound of n log³ n gates has no short proof in these systems.** -/
def NoShortAlgebraicProofs : Prop :=
  ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, n * Real.logb 2 n ^ 3 ≤ s →
    ∀ f : Input n → Bool, NeedsAlgebraicSize (circuitFormula s f) ((2 ^ n) ^ k)

/-- Each of the three systems can try every circuit, in size 2^O(s log s) if n ≤ s. So Theorem 1.2 is tight up to the
logarithms in the exponent. -/
def TryingEveryCircuit : Prop :=
  ∀ (n s : ℕ) (f : Input n → Bool), ¬(circuitFormula s f).Satisfiable →
    let S := (n + s + 2) ^ (26 * s)
    (∃ R : SumOfSquares (circuitFormula s f), R.size ≤ S) ∧
    (∀ (K : Type) [Field K], ∃ lines,
      PolynomialCalculus.Refutation ((circuitFormula s f).twinEquations K) lines ∧ monomialCount lines ≤ S) ∧
    ∃ lines, Resolution.Refutation (circuitFormula s f) lines ∧ lines.length ≤ S

/-! ## The wide clauses are not the reason (Remark 9.5) -/

/-- Theorem 1.1 for the 4-CNF. -/
def SplitFregeLowerBound : Prop :=
  ∀ F : Frege.System, ∃ C : ℝ, 0 < C ∧ ∀ d n s : ℕ, 0 < d → 0 < n → (C * n) ^ (25 * d) ≤ s → s ≤ 2 ^ n →
    ∀ f : Input n → Bool, NeedsFregeSize F d (splitFormula s f) (2 ^ ((s : ℝ) ^ (1 / (25 * d) : ℝ) / C))

/-- Theorem 1.2 for the 4-CNF. -/
def SplitAlgebraicLowerBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n s : ℕ, 4 ≤ n → C * n * Λ n ≤ s →
    ∀ f : Input n → Bool, NeedsAlgebraicSize (splitFormula s f) (2 ^ (s / (C * Λ s)))

end CircuitBounds
