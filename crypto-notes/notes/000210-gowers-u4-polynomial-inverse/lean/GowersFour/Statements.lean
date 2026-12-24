import GowersFour.Definitions
/-!
# What is proved

The space `𝔽_pⁿ` is `Fin n → ZMod p`. None of the statements has a hypothesis about the literature. The three theorems
that the paper cites (entropic Balog–Szemerédi–Gowers, polynomial Freiman–Ruzsa and the inverse theorem for `U³`) are
proved in this project.
-/

open BigOperators Finset

namespace GowersFour

/-- **Theorem 1.1(a).** For odd `p`, a bounded function with `U⁴` norm at least `δ` has correlation at least `δ ^ C`
with the phase of a cubic. The exponent does not depend on the dimension. -/
def InverseTheoremOdd : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ C : ℕ, ∀ (n : ℕ) (δ : ℝ) (f : (Fin n → ZMod p) → ℂ),
    0 < δ → δ ≤ 1 / 2 → OneBounded f → δ ≤ gowersNorm 4 f →
      ∃ P : MvPolynomial (Fin n) (ZMod p), P.totalDegree ≤ 3 ∧ δ ^ C ≤ correlation f fun x => ω (P.eval x)

/-- **Theorem 1.1(b).** For `p = 2` the same holds with a non-classical cubic. For `t` in `ℝ/ℤ`, the phase
`t.toCircle` is `exp (2πi t)`. -/
def InverseTheoremTwo : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (δ : ℝ) (f : (Fin n → ZMod 2) → ℂ),
    0 < δ → δ ≤ 1 / 2 → OneBounded f → δ ≤ gowersNorm 4 f →
      ∃ P : (Fin n → ZMod 2) → UnitAddCircle, IsNonclassicalCubic P ∧ δ ^ C ≤ correlation f fun x => (P x).toCircle

/-- **Corollary 1.2.** For odd `p`, a function that passes the test of fourth derivatives with advantage at least `ε`
agrees with some cubic with advantage at least `ε ^ C`. Here `dens` is the density of a subset of `𝔽_pⁿ`. -/
def CubicTest : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ C : ℕ, ∀ (n : ℕ) (ε : ℝ) (F : (Fin n → ZMod p) → ZMod p),
    0 < ε → 1 / p + ε ≤ 𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, (dens {x | ∂ d (∂ c (∂ b (∂ a F))) x = 0} : ℝ) →
      ∃ P : MvPolynomial (Fin n) (ZMod p), P.totalDegree ≤ 3 ∧ 1 / p + ε ^ C ≤ dens {x | F x = P.eval x}

/-- **Theorem 1.3, the linearity test in the rank metric.** A matrix-valued map that is additive up to average rank `ρ`
is within average rank `10⁷ ρ` of a linear map. -/
def RankLinearityTest : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n l m : ℕ) (φ : (Fin n → ZMod p) → Matrix (Fin l) (Fin m) (ZMod p)),
    ∃ L : (Fin n → ZMod p) →ₗ[ZMod p] Matrix (Fin l) (Fin m) (ZMod p),
      𝔼 a, ((φ a - L a).rank : ℝ) ≤ 10 ^ 7 * 𝔼 a, 𝔼 b, ((φ a + φ b - φ (a + b)).rank : ℝ)

/-- **Corollary 7.5**, the theorem of Kazhdan and Ziegler with a linear bound: the same in the worst case. -/
def WorstCaseLinearityTest : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n l m r : ℕ) (φ : (Fin n → ZMod p) → Matrix (Fin l) (Fin m) (ZMod p)),
    (∀ a b, (φ a + φ b - φ (a + b)).rank ≤ r) →
      ∃ L : (Fin n → ZMod p) →ₗ[ZMod p] Matrix (Fin l) (Fin m) (ZMod p),
        ∀ a, (φ a - L a).rank ≤ (2 * 10 ^ 7 + 1) * r

/-- **Theorem 2.1, Freiman–Ruzsa in the rank metric.** If `φ` respects at least `p ^ (3n - r)` additive quadruples of
`A` up to rank `r ≥ 1`, then it is within rank `C r` of an affine map on at least `p ^ (n - C r)` points of `A`. The
values of `φ` outside `A` play no part. -/
def RankFreimanRuzsa : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ C : ℝ, ∀ (n l m : ℕ) (r : ℝ) (A : Set (Fin n → ZMod p))
    (φ : (Fin n → ZMod p) → Matrix (Fin l) (Fin m) (ZMod p)), 1 ≤ r →
    (p : ℝ) ^ (3 * n - r) ≤ Set.ncard {(a₁, a₂, a₃, a₄) | (a₁ ∈ A ∧ a₂ ∈ A ∧ a₃ ∈ A ∧ a₄ ∈ A) ∧
        a₁ + a₂ = a₃ + a₄ ∧ (φ a₁ + φ a₂ - φ a₃ - φ a₄).rank ≤ r} →
      ∃ (L : (Fin n → ZMod p) →ₗ[ZMod p] Matrix (Fin l) (Fin m) (ZMod p)) (M : Matrix (Fin l) (Fin m) (ZMod p)),
        (p : ℝ) ^ (n - C * r) ≤ Set.ncard {a | a ∈ A ∧ (φ a - (L a + M)).rank ≤ C * r}

end GowersFour
