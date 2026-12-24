import Shared.Probability.Basic
import Shared.Probability.Fourier.CharacterSums
/-!
# Samples whose coefficients are spread out

A sample is a pair of a vector of coefficients modulo `q` and an error. All that the simulators need to know about its
law is a bound on the Fourier transform of the coefficients that holds for each value of the error separately. This is
the finite form of the paper's identity (9.3), and Lemmas 9.6 and 9.7 follow from it without any mention of Gaussians.
-/
noncomputable section
namespace LatticeGap
open Matrix
open ZMod (stdAddChar)

/-- Upper bounds on a density control the statistical distance (equation 9.4). -/
theorem close_of_density_le {Ω α : Type} [Fintype α] (ρ : Law Ω) (X : Ω → α) (good : Ω → Prop) {ν : Law α} {F : α → ℝ}
    (one_le : ∀ a, 1 ≤ F a) (h : ∀ a, (ρ.pr fun ω => good ω ∧ X ω = a) ≤ ν.mass a * F a) :
    Close ((ρ.pr fun ω => ¬ good ω) + (ν.ex F - 1)) (ρ.map X) ν := by
  classical
  refine close_of_pr_le fun P => ?_
  have split := ρ.pr_le_add (E := fun ω => P (X ω)) (F := fun ω => ¬ good ω)
    (G := fun ω => ∃ a ∈ Finset.univ.filter P, good ω ∧ X ω = a) fun ω hP => by
      by_cases g : good ω <;> simp [g, hP]
  have union := (ρ.pr_exists_mem_le (Finset.univ.filter P) fun a ω => good ω ∧ X ω = a).trans
    (Finset.sum_le_sum fun a _ => h a)
  have excess : ∑ a ∈ Finset.univ.filter P, ν.mass a * (F a - 1) ≤ ∑ a, ν.mass a * (F a - 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ =>
      mul_nonneg (ν.mass_nonneg a) (sub_nonneg.2 (one_le a))
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, Law.sum_mass, ← Law.ex_eq_sum_mass, ← Law.pr_eq_sum] at excess
  rw [Law.pr_map]
  linarith

theorem le_norm_ofReal (x : ℝ) : x ≤ ‖(x : ℂ)‖ := Complex.re_le_norm x

variable {n q : ℕ} [NeZero q] {E : Type} {f g : (Fin n → ZMod q) → ℝ} {χ : Law E} {μ : Law ((Fin n → ZMod q) × E)}

/-- The law `μ` of a sample lies below weights `W` whose Fourier transform, for each error `r`, is at most `f` times the
probability of `r` under `χ`. -/
def IsSpread (μ : Law ((Fin n → ZMod q) × E)) (f : (Fin n → ZMod q) → ℝ) (χ : Law E) : Prop :=
  ∃ W : (Fin n → ZMod q) → E → ℝ, (∀ v r, μ.mass (v, r) ≤ W v r) ∧
    ∀ y r, ‖∑ v, (W v r : ℂ) * stdAddChar (y ⬝ᵥ v)‖ ≤ χ.mass r * f y

namespace IsSpread

theorem mono (h : IsSpread μ f χ) (le : ∀ y, f y ≤ g y) : IsSpread μ g χ :=
  let ⟨W, below, bound⟩ := h
  ⟨W, below, fun y r => (bound y r).trans (mul_le_mul_of_nonneg_left (le y) (χ.mass_nonneg r))⟩

/-- A mixture of spread laws is spread. -/
theorem bind {α : Type} (ρ : Law α) {μ : α → Law ((Fin n → ZMod q) × E)} {χ : α → Law E}
    (h : ∀ a, IsSpread (μ a) f (χ a)) : IsSpread (ρ.bind μ) f (ρ.bind χ) := by
  choose W below bound using h
  refine ⟨fun v r => ρ.ex fun a => W a v r, fun v r => ρ.ex_mono fun a => below a v r, fun y r => ?_⟩
  simp only [Law.mass_bind, Law.ex_eq_sum_support, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine norm_sum_le_of_le _ fun a _ => ?_
  rw [← Finset.mul_sum, norm_mul, Complex.norm_of_nonneg (ρ.mass_nonneg a)]
  exact mul_le_mul_of_nonneg_left (bound a y r) (ρ.mass_nonneg a)

/-- Scaling and shifting the coefficients scales the frequencies. -/
theorem affine (h : IsSpread μ f χ) {a a' : ZMod q} (inverse : a' * a = 1) (c : Fin n → ZMod q) :
    IsSpread (μ.map fun x => (a • x.1 + c, x.2)) (fun y => f (a • y)) χ := by
  obtain ⟨W, below, bound⟩ := h
  let σ : (Fin n → ZMod q) ≃ (Fin n → ZMod q) := ⟨fun v => a • v + c, fun v => a' • (v - c),
    fun v => by simp [smul_smul, inverse], fun v => by simp [smul_smul, mul_comm a, inverse]⟩
  refine ⟨fun v => W (σ.symm v), fun v r => ?_, fun y r => ?_⟩
  · exact (μ.pr_mono fun x (h : (σ x.1, x.2) = (v, r)) => by cases h; simp).trans (below (σ.symm v) r)
  · have phase (v) : y ⬝ᵥ σ v = (a • y) ⬝ᵥ v + y ⬝ᵥ c := by simp [σ, dotProduct_add]
    rw [← σ.sum_comp]
    simp only [Equiv.symm_apply_apply, phase, AddChar.map_add_eq_mul, ← mul_assoc, ← Finset.sum_mul, norm_mul,
      AddChar.norm_apply, mul_one]
    exact bound _ r

variable [Fintype E]

theorem nonneg (h : IsSpread μ f χ) (y : Fin n → ZMod q) : 0 ≤ f y := by
  obtain ⟨W, -, bound⟩ := h
  simpa [← Finset.sum_mul] using Finset.sum_nonneg (s := .univ) fun r _ => (norm_nonneg _).trans (bound y r)

omit [Fintype E] in
/-- A bound on the probability of an event whose indicator, times `N`, is a sum of waves. -/
theorem mul_pr_and_le {ι : Type} [Fintype ι] (h : IsSpread μ f χ) (P : (Fin n → ZMod q) → Prop) [DecidablePred P]
    (N : ℕ) (y : ι → Fin n → ZMod q) (phase : ι → ZMod q)
    (waves : ∀ v, ∑ i, stdAddChar (y i ⬝ᵥ v + phase i) = if P v then (N : ℂ) else 0) (r : E) :
    N * (μ.pr fun x => P x.1 ∧ x.2 = r) ≤ χ.mass r * ∑ i, f (y i) := by
  obtain ⟨W, below, bound⟩ := h
  have union : (μ.pr fun x => P x.1 ∧ x.2 = r) ≤ ∑ v ∈ Finset.univ.filter P, W v r :=
    (μ.pr_mono fun x h => ⟨x.1, by simpa using h.1, Prod.ext rfl h.2⟩).trans <|
      (μ.pr_exists_mem_le (Finset.univ.filter P) fun v x => x = (v, r)).trans (Finset.sum_le_sum fun v _ => below v r)
  have expand : ((N * ∑ v ∈ Finset.univ.filter P, W v r : ℝ) : ℂ) =
      ∑ i, (∑ v, (W v r : ℂ) * stdAddChar (y i ⬝ᵥ v)) * stdAddChar (phase i) := by
    simp only [Finset.sum_mul, mul_assoc, ← AddChar.map_add_eq_mul]
    rw [Finset.sum_comm, Finset.sum_filter, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.mul_sum, waves]
    split_ifs <;> simp [mul_comm]
  refine (mul_le_mul_of_nonneg_left union N.cast_nonneg).trans ((le_norm_ofReal _).trans ?_)
  rw [expand, Finset.mul_sum]
  exact norm_sum_le_of_le _ fun i _ => by simpa only [norm_mul, AddChar.norm_apply, mul_one] using bound (y i) r

/-- The same bound, whatever the error is. -/
theorem mul_pr_le {ι : Type} [Fintype ι] (h : IsSpread μ f χ) (P : (Fin n → ZMod q) → Prop) [DecidablePred P] (N : ℕ)
    (y : ι → Fin n → ZMod q) (waves : ∀ v, ∑ i, stdAddChar (y i ⬝ᵥ v) = if P v then (N : ℂ) else 0) :
    N * (μ.pr fun x => P x.1) ≤ ∑ i, f (y i) :=
  calc N * (μ.pr fun x => P x.1) ≤ N * ∑ r, μ.pr fun x => P x.1 ∧ x.2 = r :=
        mul_le_mul_of_nonneg_left ((μ.pr_mono fun x h => ⟨x.2, h, rfl⟩).trans
          (μ.pr_exists_le fun r x => P x.1 ∧ x.2 = r)) N.cast_nonneg
    _ ≤ ∑ r, χ.mass r * ∑ i, f (y i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun r _ => h.mul_pr_and_le P N y 0 (by simpa using waves) r
    _ = _ := by rw [← Finset.sum_mul, χ.sum_mass, one_mul]

theorem one_le_zero (h : IsSpread μ f χ) : 1 ≤ f 0 := by
  simpa using h.mul_pr_le (fun _ => True) 1 (fun _ : Unit => 0) (by simp)

/-- The probability that the coefficients lie in a given hyperplane. -/
theorem mul_pr_hyperplane_le (h : IsSpread μ f χ) (y : Fin n → ZMod q) :
    q * (μ.pr fun x => y ⬝ᵥ x.1 = 0) ≤ ∑ i : ZMod q, f (i • y) :=
  h.mul_pr_le (y ⬝ᵥ · = 0) q (· • y) fun v => by
    simpa using AddChar.sum_mulShift (y ⬝ᵥ v) (ZMod.isPrimitive_stdAddChar q)

/-- **Lemma 9.6.** If the nonzero frequencies have little weight, then the coefficients are uniform, and the error is
independent of them. -/
theorem close_unif (h : IsSpread μ f χ) : Close (∑ y, f y - 1) μ ((unif (Fin n → ZMod q)).prod χ) := by
  have density (a : (Fin n → ZMod q) × E) :
      (μ.pr fun x => True ∧ x = a) ≤ ((unif (Fin n → ZMod q)).prod χ).mass a * ∑ y, f y := by
    have bound := h.mul_pr_and_le (· = a.1) (q ^ n) (fun y => y) (fun y => -(y ⬝ᵥ a.1)) (fun v => by
      simpa [sub_eq_zero, ← sub_eq_add_neg, dotProduct_comm] using
        (ZMod.isPrimitive_stdAddChar q).sum_dotProduct (v - a.1)) a.2
    have pos : (0 : ℝ) < (q ^ n : ℕ) := Nat.cast_pos.2 (pow_pos (NeZero.pos q) n)
    rw [Law.mass_prod, mass_unif, Fintype.card_fun, ZMod.card, Fintype.card_fin, mul_assoc, one_div,
      le_inv_mul_iff₀ pos]
    simpa only [true_and, Prod.ext_iff] using bound
  simpa using close_of_density_le μ (fun x => x) (fun _ => True)
    (fun _ => h.one_le_zero.trans (Finset.single_le_sum (fun y _ => h.nonneg y) (Finset.mem_univ 0))) density

end IsSpread
end LatticeGap
