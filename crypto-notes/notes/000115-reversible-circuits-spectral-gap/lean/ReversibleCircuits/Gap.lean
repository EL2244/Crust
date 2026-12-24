import ReversibleCircuits.Averaging
/-!
# Bounding a spectral gap

An eigenfunction bounds the gap from above. For a walk that picks a group at random and applies a uniform element of it, the
mean squared loss bounds the gap from below, as in formula (2.1).
-/
noncomputable section
namespace ReversibleCircuits
open Equiv Function Matrix

variable {n t : ℕ} {μ : RandomPerm n} {f : Tuple n t → ℝ} {c γ : ℝ}

/-- No step lengthens a function. -/
theorem l2Norm_transition_le (μ : RandomPerm n) (f : Tuple n t → ℝ) : l2Norm (transition μ t *ᵥ f) ≤ l2Norm f := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (l2Norm_nonneg f) ?_
  simp only [l2Norm_sq_real, transition_mulVec]
  refine (Finset.sum_le_sum fun y _ => μ.ex_sq_le _).trans_eq ?_
  simp only [← Law.ex_sum, sum_smul_tuple _ fun x => f x ^ 2, Law.ex_const]

theorem biasNorm_nonneg (μ : RandomPerm n) (t : ℕ) : 0 ≤ biasNorm μ t := ContinuousLinearMap.opNorm_nonneg _

/-- `biasNorm μ t` is the least `c` such that a step leaves every bias with at most `c` times its length. -/
theorem biasNorm_le_iff (hc : 0 ≤ c) : biasNorm μ t ≤ c ↔ ∀ f, IsBias f → l2Norm (transition μ t *ᵥ f) ≤ c * l2Norm f := by
  simp only [l2Norm_eq_norm_toLp]
  exact (ContinuousLinearMap.opNorm_le_iff hc).trans ⟨fun h f hf => h ⟨.toLp 2 f, hf⟩, fun h f => h _ f.2⟩

theorem IsBias.l2Norm_step_le (hf : IsBias f) (μ : RandomPerm n) :
    l2Norm (transition μ t *ᵥ f) ≤ biasNorm μ t * l2Norm f := (biasNorm_le_iff (biasNorm_nonneg μ t)).1 le_rfl f hf

theorem spectralGap_nonneg (μ : RandomPerm n) (t : ℕ) : 0 ≤ spectralGap μ t :=
  sub_nonneg.2 ((biasNorm_le_iff zero_le_one).2 fun f _ => by simpa using l2Norm_transition_le μ f)

/-- A bias that fades slowly bounds the gap from above. -/
theorem IsBias.spectralGap_le (hf : IsBias f) (nonzero : f ≠ 0) (eigen : transition μ t *ᵥ f = (1 - γ) • f) :
    spectralGap μ t ≤ γ := by
  have := hf.l2Norm_step_le μ
  rw [eigen, l2Norm_real_smul] at this
  exact sub_le_comm.1 ((le_abs_self _).trans (le_of_mul_le_mul_right this (l2Norm_pos.2 nonzero)))

/-- Draw `i` from `ν`, and apply a uniform element of the group `X i`. -/
def groupWalk {ι : Type} (ν : Law ι) (X : ι → Subgroup (Perm (Str n))) : RandomPerm n := ν.bind fun i => uniformIn (X i)

theorem transition_groupWalk {ι : Type} (ν : Law ι) (X : ι → Subgroup (Perm (Str n))) (f : Tuple n t → ℝ) (y : Tuple n t) :
    (transition (groupWalk ν X) t *ᵥ f) y = ν.ex fun i => (average (X i) t *ᵥ f) y := by
  simp only [average, transition_mulVec, groupWalk, Law.ex_bind]

theorem dotProduct_groupWalk {ι : Type} (ν : Law ι) (X : ι → Subgroup (Perm (Str n))) (f g : Tuple n t → ℝ) :
    g ⬝ᵥ transition (groupWalk ν X) t *ᵥ f = ν.ex fun i => (average (X i) t *ᵥ g) ⬝ᵥ average (X i) t *ᵥ f := by
  have twice (i) : (average (X i) t *ᵥ g) ⬝ᵥ average (X i) t *ᵥ f = g ⬝ᵥ average (X i) t *ᵥ f := by
    have P := isStarProjection_average (X i) t
    rw [← vecMul_transpose, show (average (X i) t)ᵀ = _ from P.conjTranspose_eq, ← dotProduct_mulVec, P.mulVec_mulVec_self]
  simp only [twice]
  simp only [dotProduct, Law.ex_sum, Law.ex_const_mul, transition_groupWalk]

/-- **The lower bound in (2.1).** If a random group removes on average a share `γ` of the squared length of every bias, then the
gap is at least `γ`. -/
theorem le_spectralGap {ι : Type} {ν : Law ι} {X : ι → Subgroup (Perm (Str n))} (le_one : γ ≤ 1)
    (share : ∀ f : Tuple n t → ℝ, IsBias f → γ * l2Norm f ^ 2 ≤ ν.ex fun i => loss (X i) f ^ 2) :
    γ ≤ spectralGap (groupWalk ν X) t := by
  have kept {f} (hf : IsBias f) : (ν.ex fun i => l2Norm (average (X i) t *ᵥ f) ^ 2) ≤ (1 - γ) * l2Norm f ^ 2 := by
    have := ν.ex_congr fun i => (isStarProjection_average (X i) t).l2Norm_sq_add_l2Norm_sq f
    simp only [Law.ex_add, Law.ex_const, ← loss_eq] at this
    linarith [share f hf]
  have nonneg := sub_nonneg.2 le_one
  refine le_sub_comm.1 ((biasNorm_le_iff nonneg).2 fun f hf => ?_)
  -- Let `g` be `f` after a step. Then `|g|² = 𝔼 ⟨P g, P f⟩`, and we apply Cauchy–Schwarz twice.
  have hg := hf.step (groupWalk ν X)
  have mean := dotProduct_groupWalk ν X f
  generalize transition (groupWalk ν X) t *ᵥ f = g at *
  have first : l2Norm g ^ 2 ≤ ν.ex fun i => l2Norm (average (X i) t *ᵥ g) * l2Norm (average (X i) t *ᵥ f) := by
    rw [← dotProduct_self_eq_l2Norm_sq, mean]
    exact ν.ex_mono fun i => dotProduct_le_l2Norm_mul _ _
  have second : l2Norm g ^ 2 ≤ (1 - γ) * l2Norm f * l2Norm g := by
    refine first.trans (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((ν.ex_mul_sq_le _ _).trans ?_))
    exact (mul_le_mul (kept hg) (kept hf) (ν.ex_nonneg _ fun _ => sq_nonneg _) (by positivity)).trans_eq (by ring)
  rcases (l2Norm_nonneg g).eq_or_lt with zero | pos
  · rw [← zero]; positivity
  · exact le_of_mul_le_mul_right (by rwa [sq] at second) pos

/-! ## How far a permutation moves a function -/

/-- The paper's `|π f - f|`. -/
def moved (f : Tuple n t → ℝ) (π : Perm (Str n)) : ℝ := l2Norm (f - fun x => f (π • x))

theorem moved_nonneg (f : Tuple n t → ℝ) (π : Perm (Str n)) : 0 ≤ moved f π := l2Norm_nonneg _

theorem moved_one (f : Tuple n t → ℝ) : moved f 1 = 0 := by simp [moved]

theorem moved_mul_le (f : Tuple n t → ℝ) (π σ : Perm (Str n)) : moved f (π * σ) ≤ moved f π + moved f σ := by
  refine (l2Norm_sub_le_add_sub f (fun x => f (σ • x)) _).trans_eq ((add_comm ..).trans ?_)
  rw [moved, ← l2Norm_smul_tuple σ (f - fun x => f (π • x))]
  rfl

theorem moved_inv (f : Tuple n t → ℝ) (π : Perm (Str n)) : moved f π⁻¹ = moved f π := by
  rw [moved, moved, ← l2Norm_smul_tuple π, l2Norm_sub_comm f]
  exact congrArg _ (funext fun x => by simp)

/-- What the quadratic form of a step falls short by is half the mean squared distance that the step moves the function. -/
theorem dotProduct_sub_transition (μ : RandomPerm n) (f : Tuple n t → ℝ) :
    f ⬝ᵥ f - f ⬝ᵥ transition μ t *ᵥ f = (μ.ex fun π => moved f π ^ 2) / 2 := by
  have expand (π : Perm (Str n)) : moved f π ^ 2 = 2 * f ⬝ᵥ f - 2 * ∑ x, f x * f (π⁻¹ • x) := by
    have same := sum_smul_tuple π⁻¹ fun x => f x ^ 2
    rw [← moved_inv, moved, l2Norm_sq_real, dotProduct]
    simp only [Pi.sub_apply, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, same, ← sq]
    ring
  simp only [expand, Law.ex_sub, Law.ex_const, Law.ex_const_mul, Law.ex_sum]
  simp only [dotProduct, transition_mulVec]
  ring

theorem sq_loss_le_of_moved {X : Subgroup (Perm (Str n))} {B : ℝ} (h : ∀ π ∈ X, moved f π ≤ B) :
    loss X f ^ 2 ≤ B ^ 2 / 2 := by
  rw [sq_loss, sub_mulVec, one_mulVec, dotProduct_sub, average, dotProduct_sub_transition, uniformIn, ex_law]
  gcongr
  exact Law.ex_le_const _ fun π => pow_le_pow_left₀ (moved_nonneg ..) (h π π.2) 2

/-- An element of a group moves a function by at most twice what the group removes. -/
theorem moved_le_two_mul_loss {X : Subgroup (Perm (Str n))} {σ : Perm (Str n)} (hσ : σ ∈ X) : moved f σ ≤ 2 * loss X f := by
  have back : l2Norm (average X t *ᵥ f - fun x => f (σ • x)) = loss X f := by
    rw [loss_eq, l2Norm_sub_comm f, ← l2Norm_smul_tuple σ (_ - f)]
    exact congrArg _ (funext fun x => congrArg (· - f (σ • x)) (average_apply_smul hσ f x).symm)
  linarith [loss_eq X f, l2Norm_sub_le_add_sub f (average X t *ᵥ f) fun x => f (σ • x), show moved f σ = l2Norm _ from rfl]

end ReversibleCircuits
