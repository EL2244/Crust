import EKEX.Geometry.Isometries
import Shared.Probability.Concentration.Chebyshev

/-! # Averaging a function over the isometries that fix a subspace

If the isometries keep a distribution, the average is an orthogonal projection. The more they have to fix, the more of the
function is left. -/

noncomputable section
namespace EKEX.Geometry
open Finset LinearCode
variable {p : ℕ} [Modulus p] {I Ω : Type} [Fintype I] [MulAction (Isom p I) Ω] {W W' : Code p I} {g : Isom p I}
  {μ : Law Ω} {f φ : Ω → ℝ}

/-- The isometries that fix `W` keep the distribution `μ`. -/
def Stable (W : Code p I) (μ : Law Ω) : Prop := ∀ g, Fixes W g → ∀ f : Ω → ℝ, (μ.ex fun ω => f (g • ω)) = μ.ex f

/-- The isometries that fix `W` keep the function `f`. -/
def Invariant (W : Code p I) (f : Ω → ℝ) : Prop := ∀ g, Fixes W g → ∀ ω, f (g • ω) = f ω

/-- The mean of `f` after a uniform isometry that fixes `W`. -/
def average (W : Code p I) (f : Ω → ℝ) (ω : Ω) : ℝ := (fixing W).ex fun g => f (g • ω)

/-- The mean of a function of codes after a uniform isometry of the coordinates in `B`. -/
abbrev averageOn (B : Finset I) (f : Code p I → ℝ) : Code p I → ℝ := average (space p B).dual f

theorem Stable.mono (s : Stable W μ) (le : W ≤ W') : Stable W' μ := fun g a => s g (a.mono le)
theorem Invariant.mono (i : Invariant W f) (le : W ≤ W') : Invariant W' f := fun g a => i g (a.mono le)
theorem stable_fixing (W : Code p I) : Stable W (fixing W) := fun _ a => fixing_left a

theorem Stable.pr (s : Stable W μ) (a : Fixes W g) (E : Ω → Prop) : (μ.pr fun ω => E (g • ω)) = μ.pr E := by
  classical exact s g a fun ω => if E ω then 1 else 0

theorem Stable.variance (s : Stable W μ) (a : Fixes W g) (f : Ω → ℝ) : (μ.variance fun ω => f (g • ω)) = μ.variance f := by
  rw [← Law.variance_map, show (μ.map fun ω => g • ω) = μ from Law.ext' (s g a)]

theorem invariant_average (W : Code p I) (f : Ω → ℝ) : Invariant W (average W f) := fun g a ω => by
  simpa only [mul_smul, average] using fixing_right a fun k => f (k • ω)

theorem Invariant.average_eq (i : Invariant W f) : average W f = f :=
  funext fun ω => (fixing_congr fun g a => i g a ω).trans (Law.ex_const _ _)

theorem average_conj (g : Isom p I) (W : Code p I) (f : Ω → ℝ) (ω : Ω) :
    average (g • W) f (g • ω) = average W (fun ω => f (g • ω)) ω := by
  rw [average, ← fixing_conj]; simp only [average, mul_smul, inv_smul_smul]

theorem average_average (le : W ≤ W') (f : Ω → ℝ) : average W (average W' f) = average W f := funext fun ω => by
  refine (Law.ex_comm ..).trans ((fixing_congr fun g a => ?_).trans (Law.ex_const _ _))
  simpa only [mul_smul, average] using fixing_left (a.mono le) fun k => f (k • ω)

theorem average_sub (W : Code p I) (f φ : Ω → ℝ) (ω : Ω) :
    average W (fun ω => f ω - φ ω) ω = average W f ω - average W φ ω := Law.ex_sub ..

theorem average_mem {l u : ℝ} (b : ∀ ω, l ≤ f ω ∧ f ω ≤ u) (ω : Ω) : l ≤ average W f ω ∧ average W f ω ≤ u :=
  ⟨Law.const_le_ex _ fun _ => (b _).1, Law.ex_le_const _ fun _ => (b _).2⟩

namespace Stable

theorem ex_mul_average (s : Stable W μ) (i : Invariant W φ) (f : Ω → ℝ) :
    (μ.ex fun ω => φ ω * average W f ω) = μ.ex fun ω => φ ω * f ω := by
  simp only [average, ← Law.ex_const_mul]
  refine (Law.ex_comm ..).trans ((fixing_congr fun g a => ?_).trans (Law.ex_const _ _))
  simpa only [i g a] using s g a fun ω => φ ω * f ω

theorem ex_average (s : Stable W μ) (f : Ω → ℝ) : μ.ex (average W f) = μ.ex f := by
  simpa using s.ex_mul_average (φ := fun _ => 1) (fun _ _ _ => rfl) f

theorem covariance_average (s : Stable W μ) (i : Invariant W φ) (f : Ω → ℝ) :
    μ.covariance φ (average W f) = μ.covariance φ f := by
  rw [Law.covariance_eq, Law.covariance_eq, s.ex_mul_average i, s.ex_average]

/-- Pythagoras. -/
theorem ex_sub_average_sq (s : Stable W μ) (f : Ω → ℝ) :
    (μ.ex fun ω => (f ω - average W f ω) ^ 2) = μ.variance f - μ.variance (average W f) := by
  rw [μ.ex_congr (ψ := fun ω => f ω ^ 2 - 2 * (average W f ω * f ω) + average W f ω ^ 2) fun _ => by ring, Law.ex_add,
    Law.ex_sub, Law.ex_const_mul, ← s.ex_mul_average (invariant_average W f), Law.variance_eq, Law.variance_eq,
    s.ex_average]
  simp only [sq]; ring

theorem variance_average_le (s : Stable W μ) (f : Ω → ℝ) : μ.variance (average W f) ≤ μ.variance f :=
  sub_nonneg.1 (s.ex_sub_average_sq f ▸ μ.ex_nonneg _ fun _ => sq_nonneg _)

theorem variance_average_mono (s : Stable W μ) (le : W ≤ W') (f : Ω → ℝ) :
    μ.variance (average W f) ≤ μ.variance (average W' f) :=
  average_average le f ▸ s.variance_average_le (average W' f)

theorem ex_average_sub_sq (s : Stable W μ) (le : W ≤ W') (f : Ω → ℝ) :
    (μ.ex fun ω => (average W' f ω - average W f ω) ^ 2) = μ.variance (average W' f) - μ.variance (average W f) := by
  simpa only [average_average le] using s.ex_sub_average_sq (average W' f)

end Stable

/-- Close distributions give a bounded function nearly the same variance. -/
theorem variance_le_of_close {α : Type} {μ ν : Law α} {ε : ℝ} {f : α → ℝ} (c : Close ε μ ν)
    (b : ∀ a, 0 ≤ f a ∧ f a ≤ 1) : μ.variance f ≤ ν.variance f + ε := by
  have lo := ν.const_le_ex fun a => (b a).1
  have hi := ν.ex_le_const fun a => (b a).2
  have := (abs_le.1 (c.abs_ex_sub_le (φ := fun a => (f a - ν.ex f) ^ 2) (fun _ => sq_nonneg _) fun a =>
    sq_le_one_iff_abs_le_one _ |>.2 (abs_le.2 ⟨by linarith [b a], by linarith [b a]⟩))).2
  exact (μ.variance_le_ex_sub_sq f (ν.ex f)).trans (sub_le_iff_le_add'.1 this)

end EKEX.Geometry
