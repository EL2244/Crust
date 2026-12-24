import DelsarteLimit.Contours.Definitions
import DelsarteLimit.Excess.Identity

/-! # The test function (Section 10.2)

We integrate the MacWilliams identity against `(1 + t) Φ(t)`, where `Φ(-t) = s Φ(t)` for a sign `s`. The substitution
`t ↦ -t` folds the left half of the ring onto the right, so each term becomes a sum of two. For Section 11 we allow a
further factor, `e^(N ψ)` on the right half and `e^(-N ψ)` on the left. -/

noncomputable section

open Set Real ComplexConjugate

namespace DelsarteLimit.Sheet

variable (U : Sheet) (e : Edge) {N j : ℕ} {s ρ : ℝ} {q : ℂ} {ψ : ℂ → ℂ}

/-- A monomial after the substitution `t ↦ -t`. -/
def mirror (N j : ℕ) (q : ℂ) : Edge → ℂ
  | .inner => U.P₀ .inner q ^ (N - j) * (-U.P₁ .inner q) ^ j
  | .outer => U.P₁ .outer q ^ (N - j) * U.P₀ .outer q ^ j

/-- The factor `(1 + t) t^ν`. -/
def right (ν : ℝ) (q : ℂ) : ℂ := Complex.exp (ν * U.turn q) * U.P₀ .outer q

/-- The factor `(1 - t) t^ν`. -/
def left (ν : ℝ) (q : ℂ) : ℂ := Complex.exp (ν * U.turn q) * U.P₁ .outer q

/-- The exponent `ν` that makes the two halves of the test function agree on the cut. -/
def twist (N : ℕ) (s : ℝ) : ℝ := -(-s * Complex.exp (2 * U.phase * Complex.I) ^ (N + 1)).arg / π

/-- A term of the identity, without its coefficient, multiplied by the test function and folded. -/
def term (N : ℕ) (s : ℝ) (ψ : ℂ → ℂ) (e : Edge) (j : ℕ) (q : ℂ) : ℂ :=
  U.right (U.twist N s) q * Complex.exp (N * ψ q) * U.monomial e N j q +
    s * (U.left (U.twist N s) q * Complex.exp (-(N * ψ q)) * U.mirror N j q e)

theorem twist_mem (N : ℕ) (s : ℝ) : U.twist N s ∈ Icc (-1) 1 := by
  rw [mem_Icc, ← abs_le, twist, abs_div, abs_neg, abs_of_pos pi_pos, div_le_one pi_pos]
  exact Complex.abs_arg_le_pi _

/-- The equation that `twist` is chosen to solve. -/
theorem exp_twist (hs : |s| = 1) :
    Complex.exp (-(U.twist N s * π * Complex.I)) = -s * Complex.exp (2 * U.phase * Complex.I) ^ (N + 1) := by
  have unit : ‖-s * Complex.exp (2 * U.phase * Complex.I) ^ (N + 1)‖ = 1 := by simp [Complex.norm_exp, hs]
  rw [← Complex.ofReal_mul, twist, div_mul_cancel₀ _ pi_ne_zero]
  generalize -s * Complex.exp (2 * U.phase * Complex.I) ^ (N + 1) = z at unit
  simpa [unit] using Complex.norm_mul_exp_arg_mul_I z

/-- On the cut, `t ↦ -t` is complex conjugation. -/
theorem conj_on_cut (hq : q ∈ cut U.σ) :
    let ω := Complex.exp (2 * U.phase * Complex.I)
    ω * conj (U.P₀ .inner q) = U.P₀ .inner q ∧ ω * conj (U.P₁ .inner q) = -U.P₁ .inner q ∧
      ω * conj (U.P₀ .outer q) = U.P₁ .outer q ∧ ω * conj (U.P₁ .outer q) = U.P₀ .outer q := by
  intro ω
  obtain ⟨h₀, h₁⟩ := U.on_cut q hq
  have rotate : conj (Complex.exp (-U.phase * Complex.I)) = ω * Complex.exp (-U.phase * Complex.I) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1; simp; ring
  have ne := Complex.exp_ne_zero (-U.phase * Complex.I)
  generalize Complex.exp (-U.phase * Complex.I) = z at *
  have c₀ : conj (U.P₀ .inner q * z) = U.P₀ .inner q * z := Complex.conj_eq_iff_im.2 h₀
  have c₁ : conj (U.P₁ .inner q * z) = -(U.P₁ .inner q * z) :=
    Complex.ext (by rw [Complex.conj_re, Complex.neg_re, h₁, neg_zero]) rfl
  rw [map_mul, rotate] at c₀ c₁
  have e₀ : ω * conj (U.P₀ .inner q) = U.P₀ .inner q := mul_right_cancel₀ ne (by linear_combination c₀)
  have e₁ : ω * conj (U.P₁ .inner q) = -U.P₁ .inner q := mul_right_cancel₀ ne (by linear_combination c₁)
  rw [show U.P₀ .outer q = _ from U.P₀_other .inner q, show U.P₁ .outer q = _ from U.P₁_other .inner q]
  generalize (2 : ℝ) ^ (-U.rate .inner) = κ
  simp only [map_mul, map_add, map_sub, Complex.conj_ofReal]
  exact ⟨e₀, e₁, by linear_combination κ * e₀ + κ * e₁, by linear_combination κ * e₀ - κ * e₁⟩

theorem regular_monomial (N j : ℕ) : Regular U.ρ (U.monomial e N j) := ((U.regular₀ e).pow _).mul ((U.regular₁ e).pow _)

theorem regular_mirror (N j : ℕ) : Regular U.ρ (U.mirror N j · e) := by
  cases e
  · exact ((U.regular₀ _).pow _).mul ((U.regular₁ _).neg.pow _)
  · exact ((U.regular₁ _).pow _).mul ((U.regular₀ _).pow _)

/-- The folded terms extend to the whole ring, because they are imaginary on the cut. -/
theorem admissible_term (hs : |s| = 1) (hρ : ρ ≤ U.ρ) (hψ : Admissible U.σ ρ ψ) (hj : j ≤ N) :
    Admissible U.σ ρ (U.term N s ψ e j) := by
  constructor
  · have power := (U.regular_turn.const_mul (U.twist N s)).exp
    have exponent : Regular ρ fun q => N * ψ q := by simpa using hψ.1.const_mul N
    exact ((((power.mul (U.regular₀ _)).mono hρ).mul exponent.exp).mul ((U.regular_monomial e N j).mono hρ)).add
      (((((power.mul (U.regular₁ _)).mono hρ).mul exponent.neg.exp).mul ((U.regular_mirror e N j).mono hρ)).const_mul s)
  intro q hq
  -- On the cut, each factor of the left half is conjugate to that of the right half, up to a phase.
  obtain ⟨a₀, a₁, b₀, b₁⟩ := U.conj_on_cut hq
  have twist := U.exp_twist (N := N) hs
  generalize Complex.exp (2 * U.phase * Complex.I) = ω at *
  have mirror : U.mirror N j q e = (ω * conj (U.P₀ e q)) ^ (N - j) * (ω * conj (U.P₁ e q)) ^ j := by
    cases e <;> simp only [mirror, a₀, a₁, b₀, b₁]
  have multiplier : Complex.exp (-(N * ψ q)) = conj (Complex.exp (N * ψ q)) := by
    rw [← Complex.exp_conj]; congr 1; apply Complex.ext <;> simp [hψ.2 q hq]
  have power : conj (Complex.exp (U.twist N s * U.turn q)) =
      -s * ω ^ (N + 1) * Complex.exp (U.twist N s * U.turn q) := by
    rw [← twist, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp [U.turn_cut q hq]
    ring
  -- The phases multiply to `-1`.
  let X := U.right (U.twist N s) q * Complex.exp (N * ψ q) * U.monomial e N j q
  have : U.term N s ψ e j q = X - conj X := by
    simp only [X, term, mirror, multiplier, left, right, monomial, map_mul, map_pow, power]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_sub_cancel_left]
    generalize U.P₁ e q = v
    rw [← b₀]
    ring
  rw [this, Complex.sub_re, Complex.conj_re, sub_self]

variable {U}

/-- The MacWilliams identity, multiplied by the test function and folded. -/
theorem Identity.sum_term (I : U.Identity N) (e : Edge) (s : ℝ) (ψ : ℂ → ℂ) (q : ℂ) :
    ∑ j ∈ Finset.range (N + 1), I.coeff e j * U.term N s ψ e j q =
      ∑ j ∈ Finset.range (N + 1), I.coeff e.other j * U.term N s ψ e.other j q := by
  have h₀ := U.P₀_other .inner q
  have h₁ := U.P₁_other .inner q
  have direct := I.sum_eq .inner (U.P₀ .inner q) (U.P₁ .inner q)
  have folded := I.sum_eq .inner (U.P₀ .inner q) (-U.P₁ .inner q)
  rw [← h₀, ← h₁] at direct
  rw [← sub_eq_add_neg, sub_neg_eq_add, ← h₀, ← h₁] at folded
  have expand (e) : ∑ j ∈ Finset.range (N + 1), I.coeff e j * U.term N s ψ e j q =
      U.right (U.twist N s) q * Complex.exp (N * ψ q) * ∑ j ∈ Finset.range (N + 1), I.coeff e j * U.monomial e N j q +
      s * U.left (U.twist N s) q * Complex.exp (-(N * ψ q)) *
        ∑ j ∈ Finset.range (N + 1), I.coeff e j * U.mirror N j q e := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [term]; ring
  rw [expand, expand]
  simp only [Edge.other] at direct folded
  cases e <;> simp only [Edge.other, monomial, mirror, direct, folded]

end DelsarteLimit.Sheet
