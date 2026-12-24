import SearchToDecision.Invariants.Eventually
import SearchToDecision.Invariants.ColumnOperations
import SearchToDecision.Analysis.Gowers
import SearchToDecision.Analysis.NoiseSpectrum

/-!
# The hypothesis of a round, and its two cases (Section 11.3)

Each statement says that some invariant of cost `s` with at most `H` marked columns has a certain property. The paper calls them
`St`, `Big` and `Pt`.
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter Matrix
open Fintype (card)

namespace Setting
variable {F : Type} [Field F] [Fintype F] [Bits F] (X : Setting F) (H : ℕ) (s : ℝ)

/-- After `D` steps, the standard deviation of some invariant is still above `r^(-D)`. -/
def NoiseStable (D r : ℕ) : Prop :=
  ∃ (y : X.Mat → ℝ) (B : Finset X.Col), X.Invariant y B s ∧ B.card ≤ H ∧ 1 / r ^ (2 * D) < Var (T D y)

/-- After seven steps, the variance of some invariant is at least `r^(-p)`. -/
def LargeNorm (p r : ℕ) : Prop :=
  ∃ (f : X.Mat → ℝ) (B : Finset X.Col), X.Invariant f B s ∧ B.card ≤ H ∧ 1 / r ^ p ≤ Var (T 7 f)

/-- A fraction `r^(-p)` of the codes are one column operation away from many points at which some invariant is not uniform. -/
def OftenNotUniform (p ω r : ℕ) : Prop :=
  ∃ (f : X.Mat → ℝ) (B : Finset X.Col) (m : ℕ), X.Invariant f B s ∧ B.card ≤ H ∧ 2 ^ m ≤ r ^ ω ∧
    1 / r ^ p ≤ ℙ[Y : X.Mat, 1 / r ^ ω ≤ ℙ[v : X.Col × X.Col × F, ¬UniformAt (1 / r ^ ω) m f (Y * columnOp v)]]

variable {X H s}

/-- The decay can only slow down, so noise stability persists for more steps. -/
theorem NoiseStable.more_steps {D D' r : ℕ} (stable : X.NoiseStable H s D r) (pos : 0 < r) (le : D ≤ D') :
    X.NoiseStable H s D' r := by
  obtain ⟨y, B, hy, few, slow⟩ := stable
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' le
  have later := variance_T_le_mul y (r := (r : ℝ) ^ 2) (by positivity) (variance_le_one _ hy.abs_le) (by rwa [← pow_mul]) L
  refine ⟨y, B, hy, few, ?_⟩
  rw [mul_add, add_comm, pow_add, ← div_div, div_lt_iff₀' (by positivity), pow_mul _ 2 L]
  exact slow.trans_le later

end Setting

end SearchToDecision
