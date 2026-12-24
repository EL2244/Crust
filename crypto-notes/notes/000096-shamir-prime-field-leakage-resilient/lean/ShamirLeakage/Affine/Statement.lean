import ShamirLeakage.Background.RandomPoly
import ShamirLeakage.Definitions.Relations

/-! # The statement that the top coefficients are affine (Lemma 15.3) -/

namespace ShamirLeakage

open Finset Polynomial ComplexConjugate

/-- For every direction `y` in `A`, the derivative `u(x + y) conj v(x)` correlates with a phase whose coefficient in
some fixed top degree is `top y`. -/
def IsTopCoefficient {p : ℕ} [Fact p.Prime] (d : ℕ) (η : ℝ) (A : Set (ZMod p)) (top : ZMod p → ZMod p) : Prop :=
  ∃ (D : ℕ) (u v : ZMod p → ℂ), 1 ≤ D ∧ D ≤ d ∧ (∀ x, ‖u x‖ ≤ 1) ∧ (∀ x, ‖v x‖ ≤ 1) ∧
    ∀ y ∈ A, ∃ W : (ZMod p)[X], W.natDegree ≤ D ∧ W.coeff D = top y ∧ η ≤ ‖corr (fun x => u (x + y) * conj (v x)) W‖

/-- Suppose that for a `2 ^ (-E k)` fraction of the directions `h`, the parties' top coefficients `top z (h(z))` form a
linear relation with modulus `Q`. Then on a `2 ^ (-E' k)` fraction, almost all of them are affine in `h(z)`. -/
def AffineHolds (d E E' k : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (I : Finset (ZMod p)), IsConfiguration I d k →
    ∀ (Z Q : (ZMod p)[X]) (r : ℕ), (∀ z ∈ I, Z.eval z ≠ 0) → k / 2 ≤ r → Q ≠ 0 → Q.natDegree ≤ k / 200 →
    ∀ (G : (ZMod p)[X] → Prop) (top : ZMod p → ZMod p → ZMod p), 2⁻¹ ^ (E * k) ≤ (randomMultiple Z r).pr G →
      (∀ z ∈ I, Q.eval z ≠ 0 → IsTopCoefficient d (2⁻¹ ^ E) {y | ∃ h, G h ∧ h.eval z = y} (top z)) →
      (∀ h, G h → Orthogonal I (fun z => top z (h.eval z)) Q (k - k / 100)) →
      ∃ (T : Finset (ZMod p)) (c c' : ZMod p → ZMod p), #T ≤ 3 * (k / (1000 * (d + 1))) ∧
        2⁻¹ ^ (E' * k) ≤ (randomMultiple Z r).pr fun h =>
          G h ∧ ∀ z ∈ I, Q.eval z ≠ 0 → z ∉ T → top z (h.eval z) = c z * h.eval z + c' z

end ShamirLeakage
