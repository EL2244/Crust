import EarlyWarning.Definitions.Decoding
import EarlyWarning.Definitions.Programs

/-!
# The assumption (Section 5.1)
-/

noncomputable section
namespace EarlyWarning
open Matrix

/-- The probability that a randomized algorithm decodes `t` errors. -/
def decodes (A : ParityCheck × Syndrome → Law ErrorVector) : ℝ :=
  randomCode.ex fun H => (χ t).ex fun e => (A (H, H *ᵥ e)).pr (· = e)

/-- Every decoder for `t` errors has work factor at least `W`. **Assumption 5.4** is this for `W = 2 ^ 162`. The set `ops` holds the
operations on words that a program may use besides the built-in ones. -/
def DecodingCosts (ops : Set (ℕ → ℕ → ℕ)) (W : ℝ) : Prop := ∀ A T, RunsIn ops A T → decodes A ≤ T / W

/-- The advantage of `D` in telling the syndrome of `v` errors from a uniform vector (Definition 5.2). -/
def distinguishes (D : ParityCheck × Syndrome → Law Bool) (v : ℕ) : ℝ :=
  |(randomCode.ex fun H => (χ v).ex fun e => (D (H, H *ᵥ e)).pr (· = true)) -
    randomCode.ex fun H => (unif Syndrome).ex fun u => (D (H, u)).pr (· = true)|

end EarlyWarning
