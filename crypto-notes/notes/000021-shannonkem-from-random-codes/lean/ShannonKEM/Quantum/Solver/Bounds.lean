import ShannonKEM.Quantum.Solver.Batches
/-!
# What the solver shows about a test

If the runs of a test do not help to decode, then it behaves almost alike on syndromes and on uniform
vectors. Runs are cheaper in large batches, so the assumption allows for more of them there. A *scale*
`(ω, cost)` says that a run in a batch of `2^ω` has the relative price `cost`.
-/
noncomputable section
namespace ShannonKEM.KEM
variable {B : Type}

/-- The problem stays hard at each scale, if the budget is `N`. -/
def SD.IsHardAtScales (p : SD) (test : Bits B → ℝ) (scales : List (ℕ × ℚ)) (N : ℝ) : Prop :=
  ∀ s ∈ scales, p.IsHardInBatches test (2 ^ s.1) (N / s.2)

/-- The probabilities are within `d`, and syndromes lower the square root by at most `d`. They may raise it
by a little more, since only costly single runs can find a rare event that a few syndromes cause. -/
structure Alike (d real uniform : ℝ) : Prop where
  abs_le : |real - uniform| ≤ d
  sqrt_uniform_le : √uniform ≤ √real + d
  sqrt_real_le : √real ≤ √uniform + 2 * d

namespace Params
variable (P : Params) (p : SD) (w : ℕ) (scales : List (ℕ × ℚ)) (N d : ℝ)

/-- **The key steps** move a test by at most `d`. The vectors of the key may have any distribution whose
density is close to 1, which allows for the overlap test. -/
def KeySteps : Prop :=
  ∀ (test : Bits P.KeyData → ℝ) (μ : Law (Fin P.ℓA → P.SecretVector)),
    (∀ x, 0 ≤ test x ∧ test x ≤ 1) → p.IsHardAtScales (mixed P.keyCell w test) scales N →
    (∀ e, μ.mass e ≤ 1011 / 1000 * (P.uniformVectors P.ℓA).mass e) →
    let real := (unif (Table (Fin P.k) (Fin P.k))).ex fun A => μ.ex fun e =>
      test ((fun (c, r) => A c r) ⧺ fun (i, c) => e i (.inl c) + A c ⬝ᵥ (e i ∘ .inr))
    let uniform := (unif (Bits P.KeyData)).ex test
    |real - uniform| ≤ d ∧ √real ≤ 1006 / 1000 * √uniform + 2 * d

/-- **The slot steps**: the same for one syndrome in each slot. -/
def SlotSteps : Prop :=
  ∀ test : Bits P.SlotData → ℝ,
    (∀ x, 0 ≤ test x ∧ test x ≤ 1) → p.IsHardAtScales (mixed P.slotCell w test) scales N →
    Alike d
      ((unif (Table (Fin P.k ⊕ Fin P.ℓA) (Fin P.k))).ex fun C => (P.uniformVectors P.slots).ex fun e =>
        test ((fun (r, c) => C r c) ⧺ fun (s, r) => syndrome (.of C) (e s) r))
      ((unif (Bits P.SlotData)).ex test)

end Params

/-- **A square-root bound.** With a budget that lies a factor `2^bits t²` below the baseline, for `t` up to
`most`, the steps have the size `δ t`, unless that is too small for the spare rows to resolve. -/
def SD.HasSquareRootBound (p : SD) (Steps : (N d : ℝ) → Prop) (bits : ℕ) (most δ : ℚ) (floor : ℕ) : Prop :=
  ∀ t d : ℝ, 0 < t → t ≤ most → 0 ≤ d → (δ * t) ^ 2 + 1 / 2 ^ floor ≤ d ^ 2 →
    Steps (p.quantumBaseline / (2 ^ bits * t ^ 2)) d

end ShannonKEM.KEM
