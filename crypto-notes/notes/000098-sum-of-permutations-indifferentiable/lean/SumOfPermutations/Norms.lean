import Shared.Probability.Basic
import Shared.Probability.Concentration.Jensen

/-!
# Averages and root mean squares (Section 7)

Averages over the vertices or the colors are Mathlib's `𝔼 v, f v`. The mean of a random variable under a law is `μ.ex f`.
-/

noncomputable section
namespace SumOfPermutations
open scoped BigOperators

variable {Ω : Type*} {μ : Law Ω} {f g : Ω → ℝ} {a b c : ℝ}

/-- The root mean square of `f` under `μ`. -/
def rms (μ : Law Ω) (f : Ω → ℝ) : ℝ := √(μ.ex fun ω => f ω ^ 2)

@[inherit_doc rms] scoped notation "‖" f "‖₂" => rms (unif _) f

theorem rms_nonneg (μ : Law Ω) (f : Ω → ℝ) : 0 ≤ rms μ f := Real.sqrt_nonneg _

theorem rms_sq (μ : Law Ω) (f : Ω → ℝ) : rms μ f ^ 2 = μ.ex fun ω => f ω ^ 2 :=
  Real.sq_sqrt (μ.ex_nonneg _ fun _ => sq_nonneg _)

theorem rms_le (hc : 0 ≤ c) (h : (μ.ex fun ω => f ω ^ 2) ≤ c ^ 2) : rms μ f ≤ c := Real.sqrt_le_iff.2 ⟨hc, h⟩

theorem rms_mono (h : ∀ ω ∈ μ.support, |f ω| ≤ |g ω|) : rms μ f ≤ rms μ g :=
  Real.sqrt_le_sqrt (μ.ex_mono_support fun ω hω => sq_le_sq.2 (h ω hω))

@[simp] theorem rms_const (μ : Law Ω) (c : ℝ) : rms μ (fun _ => c) = |c| := by
  rw [rms, Law.ex_const, Real.sqrt_sq_eq_abs]

@[simp] theorem rms_abs (μ : Law Ω) (f : Ω → ℝ) : rms μ (fun ω => |f ω|) = rms μ f := by simp only [rms, sq_abs]

theorem rms_const_mul (μ : Law Ω) (c : ℝ) (f : Ω → ℝ) : rms μ (fun ω => c * f ω) = |c| * rms μ f := by
  simp only [rms, mul_pow, Law.ex_const_mul]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- The Cauchy–Schwarz inequality. -/
theorem abs_ex_mul_le (μ : Law Ω) (f g : Ω → ℝ) : |μ.ex fun ω => f ω * g ω| ≤ rms μ f * rms μ g := μ.abs_ex_mul_le_sqrt f g

theorem ex_abs_le_rms (μ : Law Ω) (f : Ω → ℝ) : (μ.ex fun ω => |f ω|) ≤ rms μ f := μ.ex_abs_le_sqrt_ex_sq f

/-- Minkowski's inequality. -/
theorem rms_add_le (μ : Law Ω) (f g : Ω → ℝ) : rms μ (fun ω => f ω + g ω) ≤ rms μ f + rms μ g := by
  refine rms_le (add_nonneg (rms_nonneg _ _) (rms_nonneg _ _)) ?_
  simp only [add_sq, mul_assoc, Law.ex_add, Law.ex_const_mul, rms_sq]
  linarith [(le_abs_self _).trans (abs_ex_mul_le μ f g)]

theorem rms_le_add {g' : Ω → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ ω ∈ μ.support, |f ω| ≤ a * |g ω| + b * |g' ω| + c) : rms μ f ≤ a * rms μ g + b * rms μ g' + c := by
  refine (rms_mono fun ω hω => (h ω hω).trans (le_abs_self _)).trans ((rms_add_le _ _ _).trans ?_)
  have := rms_add_le μ (fun ω => a * |g ω|) fun ω => b * |g' ω|
  simp only [rms_const_mul, rms_abs, abs_of_nonneg ha, abs_of_nonneg hb] at this
  rw [rms_const, abs_of_nonneg hc]
  linarith

theorem rms_le_mul_add (ha : 0 ≤ a) (hc : 0 ≤ c) (h : ∀ ω ∈ μ.support, |f ω| ≤ a * |g ω| + c) :
    rms μ f ≤ a * rms μ g + c := by
  simpa using rms_le_add (g := g) (g' := g) ha le_rfl hc fun ω hω => by simpa using h ω hω

/-! ## The uniform law -/

variable {ι : Type*} [Fintype ι]

theorem ex_expect (μ : Law Ω) (f : Ω → ι → ℝ) : (μ.ex fun ω => 𝔼 i, f ω i) = 𝔼 i, μ.ex fun ω => f ω i := by
  simp only [Fintype.expect_eq_sum_div_card, Law.ex_div_const, Law.ex_sum]

variable [Nonempty ι]

theorem ex_unif_eq_expect (f : ι → ℝ) : (unif ι).ex f = 𝔼 i, f i := by rw [ex_unif, Fintype.expect_eq_sum_div_card]

theorem pr_unif_eq_expect (E : ι → Prop) [DecidablePred E] : (unif ι).pr E = 𝔼 i, if E i then 1 else 0 := by
  rw [Law.pr_eq, ex_unif_eq_expect]

theorem rms_unif (f : ι → ℝ) : ‖f‖₂ = √(𝔼 i, f i ^ 2) := by rw [rms, ex_unif_eq_expect]

theorem rms_unif_sq (f : ι → ℝ) : ‖f‖₂ ^ 2 = 𝔼 i, f i ^ 2 := by rw [rms_sq, ex_unif_eq_expect]

theorem rms_unif_le {f : ι → ℝ} (hc : 0 ≤ c) (h : 𝔼 i, f i ^ 2 ≤ c ^ 2) : ‖f‖₂ ≤ c := rms_le hc (by rwa [ex_unif_eq_expect])

theorem abs_expect_mul_le (f g : ι → ℝ) : |𝔼 i, f i * g i| ≤ ‖f‖₂ * ‖g‖₂ := by
  simpa only [ex_unif_eq_expect] using abs_ex_mul_le (unif ι) f g

theorem expect_abs_le_rms (f : ι → ℝ) : 𝔼 i, |f i| ≤ ‖f‖₂ := by
  simpa only [ex_unif_eq_expect] using ex_abs_le_rms (unif ι) f

end SumOfPermutations
