import EquivalenceEncryption.Implementation.Cosine
import EquivalenceEncryption.Implementation.Rejection
import EquivalenceEncryption.Scheme.Noise
import Shared.Cryptography.Noise.Sampling
import Shared.Probability.Coupling

/-! # Sampling the noise (Lemma 8.5)

Draw `y` uniformly, and accept it with a probability proportional to `χ y`. Since `χ ≤ B / p`, about one attempt in `B` succeeds. -/

noncomputable section
namespace EquivalenceEncryption
open Complexity Cryptography

/-! ## Accepting with a given probability -/

section Attempt
variable {X : Type} [Fintype X] [Nonempty X] {μ : Law X} {N : ℕ}

/-- A uniform `x`, and a bit that is 1 with a probability proportional to the weight of `x` under `μ`. -/
def weightedAttempt (μ : Law X) (N : ℕ) : Law (X × F2) :=
  (unif X).bind fun x => (bernoulliBit (Fintype.card X / N * μ.mass x)).map fun accept => (x, accept)

variable (pos : 0 < N) (bound : ∀ x, Fintype.card X * μ.mass x ≤ N)
include pos bound

theorem ex_weightedAttempt (φ : X → ℝ) : ((weightedAttempt μ N).ex fun z => if z.2 = 1 then φ z.1 else 0) = μ.ex φ / N := by
  have size : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have nonneg (x : X) : 0 ≤ Fintype.card X / N * μ.mass x := mul_nonneg (div_nonneg size.le N.cast_nonneg) (μ.mass_nonneg x)
  have le_one (x : X) : Fintype.card X / N * μ.mass x ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one (Nat.cast_pos.2 pos)]
    exact bound x
  rw [weightedAttempt, Law.ex_bind, ex_unif, μ.ex_eq_sum_mass, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Law.ex_map, ex_bernoulliBit (nonneg x) (le_one x)]
  simp only [ite_true, zero_ne_one, ite_false, mul_zero, add_zero, zero_add]
  field_simp

theorem pr_weightedAttempt : (weightedAttempt μ N).pr (·.2 = 1) = 1 / N := by
  rw [Law.pr_eq, ex_weightedAttempt pos bound fun _ => 1, Law.ex_const]

/-- An accepted `x` has the distribution `μ`. -/
theorem weightedAttempt_accepted : ((weightedAttempt μ N).cond (·.2 = 1)).map (·.1) = μ := by
  have positive : (0 : ℝ) < N := Nat.cast_pos.2 pos
  refine Law.ext' fun φ => ?_
  rw [Law.ex_map, Law.ex_cond (by rw [pr_weightedAttempt pos bound]; positivity), ex_weightedAttempt pos bound,
    pr_weightedAttempt pos bound]
  field_simp

end Attempt

/-! ## The weights of the noise -/

section Weights
variable {p : OddPrime} {B : ℕ}

theorem stdAddChar_eq_turns (b : ℕ) (y : 𝔽 p) :
    ZMod.stdAddChar (b * y : 𝔽 p) = ⟨cosTurns ((b * y.val : ℕ) / p.val), sinTurns ((b * y.val : ℕ) / p.val)⟩ := by
  have angle : ZMod.stdAddChar (b * y : 𝔽 p) = Complex.exp ((2 * Real.pi * ((b * y.val : ℕ) / p.val : ℚ) : ℝ) * Complex.I) := by
    rw [show b * y = (b * y.val : ℤ) by simp, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  exact angle ▸ Complex.ext (Complex.exp_ofReal_mul_I_re _) (Complex.exp_ofReal_mul_I_im _)

/-- Equation (8.1), in terms of the sines and cosines of rational angles. -/
theorem χ_eq_turns (B : ℕ) (y : 𝔽 p) :
    let re := ∑ b ∈ Finset.Icc 1 B, sinTurns (b / (2 * (B + 1))) * cosTurns ((b * y.val : ℕ) / p.val)
    let im := ∑ b ∈ Finset.Icc 1 B, sinTurns (b / (2 * (B + 1))) * sinTurns ((b * y.val : ℕ) / p.val)
    χ B y = (2 / (p.val * (B + 1)) : ℚ) * (re * re + im * im) := by
  have half (b : ℕ) : Real.sin (Real.pi * b / (B + 1)) = sinTurns (b / (2 * (B + 1))) := by
    rw [sinTurns]
    congr 1
    push_cast
    field_simp
  simp only [χ, half, stdAddChar_eq_turns, Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  push_cast
  rfl

/-- At the finitely many lengths where the prime is too small for any `B`, we have `B = 0`, and the noise is uniform. -/
theorem mass_noise_eq_ite (small : 2 * B < p.val) (y : 𝔽 p) :
    (noise p B).mass y = if B = 0 then ((1 / p.val : ℚ) : ℝ) else χ B y := by
  split_ifs with zero
  · rw [noise, dite_eq_right (by simp [χ, zero]), mass_unif]
    simp
  · exact mass_noise (Nat.pos_of_ne_zero zero) small y

theorem card_mul_mass_noise_le (small : 2 * B < p.val) (y : 𝔽 p) : Fintype.card (𝔽 p) * (noise p B).mass y ≤ (B + 1 : ℕ) := by
  have positive : (0 : ℝ) < p.val := Nat.cast_pos.2 p.prime.pos
  rw [mass_noise_eq_ite small, ZMod.card, ← le_div_iff₀' positive]
  split_ifs with zero
  · simp [zero]
  · exact (χ_le B y).trans (by gcongr; omega)

end Weights

/-! ## Running times -/

universe u
variable {α : Type u} {e : α → Tree}

/-- A coin whose bias can be computed can be tossed: round the bias to `j` binary digits, and compare it with `j` fair coins. -/
theorem papprox_bernoulliBit {x : α → ℝ} (hx : PReal e x) (nonneg : ∀ a, 0 ≤ x a) (le_one : ∀ a, x a ≤ 1) :
    PApprox e fun a => bernoulliBit (x a) := by
  obtain ⟨m, hm, close⟩ := hx.exists_dyadic nonneg le_one
  refine ⟨fun a => bernoulliBit (m a / 2 ^ (a.2 + 1)), psample_dyadic hm (by polytime), fun a => Close.map ?_ _⟩
  rw [← statDist_le_iff, statDist_coin (by positivity) (close a).1 (nonneg a.1) (le_one a.1)]
  exact (close a).2

/-- **The noise can be sampled** in time polynomial in `B` and `log p`. -/
theorem papprox_noise {p : α → OddPrime} {B : α → ℕ} (small : ∀ a, 2 * B a < (p a).val) (hp : PTime e p) (hB : PTime e B) :
    PApprox e fun a => noise (p a) (B a) := by
  have bound (a : α) := card_mul_mass_noise_le (small a)
  have weight : PReal (ext e fun a => 𝔽 (p a)) fun x => (noise (p x.1) (B x.1)).mass x.2 := by
    have value : BTime (ext e fun a => 𝔽 (p a)) fun x => x.2.val := btime_val .var
    simp only [mass_noise_eq_ite (small _), χ_eq_turns]
    polytime
  have scale : PReal e fun a => Fintype.card (𝔽 (p a)) / (B a + 1 : ℕ) :=
    (PReal.ratCast (q := fun a => (p a).val / (B a + 1)) (by polytime)).congr fun _ => by simp
  have accept := papprox_bernoulliBit ((scale.pull _ ptree_ext).mul weight)
    (fun _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Law.mass_nonneg ..))
    fun x => (div_mul_eq_mul_div ..).trans_le (div_le_one_of_le₀ (bound x.1 x.2) (Nat.cast_nonneg _))
  have attempt : PApprox e fun a => weightedAttempt (noise (p a) (B a)) (B a + 1) :=
    (PApprox.unif (puniform_field hp)).bind (accept.map (f := fun x bit => (x.2, bit)) (by polytime))
  have accepted := papprox_cond (E := fun _ z => z.2 = 1) attempt (by polytime) hB.succ fun a => by
    rw [pr_weightedAttempt (B a).succ_pos (bound a), mul_one_div_cancel (by positivity)]
  exact (accepted.map (f := fun _ z => z.1) (by polytime)).congr fun a => (weightedAttempt_accepted (B a).succ_pos (bound a)).symm

end EquivalenceEncryption
