import DelsarteLimit.Codes.Centres
import Shared.LinearAlgebra.MeanValue

/-! # Typical triples (Theorem 13.1, Step 2)

We call a word *typical* for a centre if its mass is at most `M^N`, where `2^(-h(ρ)) < M < 2^(R - 1)`. Pairs
of a typical word with itself then have little mass. Chernoff's method bounds the atypical words by a product kernel of
mean less than `1`. (The paper also counts the words that are too far from the centre as atypical. We need not.) -/

open Finset Real Filter Topology

namespace DelsarteLimit

variable {N : ℕ} {ρ M : ℝ} {T : Bool → Bool → ℝ}

theorem kernelMean_flip (ρ : ℝ) (T : Bool → Bool → ℝ) : kernelMean ρ (flip T) = kernelMean ρ T := by
  simp only [kernelMean, unequalPart, equalPart, weighted, flip]
  ring

protected theorem FavoursEqual.flip (h : FavoursEqual ρ T) : FavoursEqual ρ (flip T) := by
  have e : unequalPart (weighted ρ (flip T)) = unequalPart (weighted ρ T) := by
    simp only [unequalPart, weighted, flip]
    ring
  exact ⟨e ▸ h.nonneg, e ▸ h.le⟩

/-- A nonnegative product kernel that is at least `1` whenever its first word is atypical. -/
structure DetectsAtypical (ρ M : ℝ) (T : Bool → Bool → ℝ) : Prop where
  nonneg : ∀ u v, 0 ≤ T u v
  one_le : ∀ {N : ℕ} (ξ x y : Fin N → Bool), M ^ N < noiseMass ρ ξ x → 1 ≤ tensor T (centred ξ x) (centred ξ y)

/-- Such a kernel and its transpose account for the mass of every atypical triple. -/
theorem DetectsAtypical.mass_le (hT : DetectsAtypical ρ M T) (hρ : ρ ∈ Set.Ioc 0 (1 / 2)) {ξ x y : Fin N → Bool}
    (h : ¬(noiseMass ρ ξ x ≤ M ^ N ∧ noiseMass ρ ξ y ≤ M ^ N)) :
    noiseMass ρ ξ x * noiseMass ρ ξ y ≤ kernelTerm ρ T ξ x y + kernelTerm ρ (flip T) ξ x y := by
  have mass := (mul_pos (noiseMass_pos hρ ξ x) (noiseMass_pos hρ ξ y)).le
  obtain h | h := not_and_or.1 h
  · exact le_add_of_le_of_nonneg (le_mul_of_one_le_right mass (hT.one_le ξ x y (not_le.1 h)))
      (kernelTerm_nonneg hρ (fun u v => hT.nonneg v u) x y)
  · exact le_add_of_nonneg_of_le (kernelTerm_nonneg hρ hT.nonneg x y)
      (le_mul_of_one_le_right mass (hT.one_le ξ y x (not_le.1 h)))

/-- A random variable with two values and a negative mean has an exponential moment less than `1`. -/
theorem exists_exponential_moment_lt_one {a b : ℝ} (h : ρ * a + (1 - ρ) * b < 0) :
    ∃ t > 0, ρ * exp (t * a) + (1 - ρ) * exp (t * b) < 1 := by
  have slope (c a : ℝ) : HasDerivAt (fun t => c * exp (t * a)) (c * a) 0 := by
    differentiate
    simp
  by_contra! no
  exact h.not_ge (((slope ρ a).add (slope (1 - ρ) b)).nonneg_of_eventually_ge
    (eventually_nhdsWithin_of_forall fun t ht => by simpa using no t ht))

/-- Chernoff's method. The kernel is a small power of the mass of the first bit divided by `M`. -/
theorem exists_atypical_kernel (hρ : ρ ∈ Set.Ioc 0 (1 / 2)) (hM : 0 < M)
    (h : -binEntropy ρ < log M) : ∃ T, DetectsAtypical ρ M T ∧ Contracting ρ T := by
  have ρ_pos := hρ.1
  have half := hρ.2
  have ρ_lt : 0 < 1 - ρ := by linarith
  rw [binEntropy, log_inv, log_inv] at h
  obtain ⟨t, t_pos, moment⟩ :=
    exists_exponential_moment_lt_one (ρ := ρ) (a := log ρ - log M) (b := log (1 - ρ) - log M) (by linarith)
  have mono : exp (t * (log ρ - log M)) ≤ exp (t * (log (1 - ρ) - log M)) := by gcongr; linarith
  refine ⟨fun u _ => exp (t * (log (bitMass ρ u) - log M)), ⟨fun _ _ => (exp_pos _).le, fun {N} ξ x y large => ?_⟩,
    ⟨?_, ?_⟩, ?_⟩
  · have := log_le_log (pow_pos hM N) large.le
    rw [noiseMass, log_prod fun _ _ => (bitMass_pos hρ _).ne', log_pow] at this
    rw [tensor, ← exp_sum, ← mul_sum]
    exact one_le_exp (mul_nonneg t_pos.le (by simpa using this))
  · simp only [unequalPart, weighted, bitMass, ite_true, Bool.false_eq_true, ite_false]
    positivity
  · simp only [unequalPart, equalPart, weighted, bitMass, ite_true, Bool.false_eq_true, ite_false]
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul (by linarith : ρ ≤ 1 - ρ) mono (exp_pos _).le ρ_lt.le)
      (by linarith : 0 ≤ 1 - 2 * ρ)]
  · simp only [kernelMean, unequalPart, equalPart, weighted, bitMass, ite_true, Bool.false_eq_true, ite_false]
    linarith

/-- In a sum over pairs, the condition `x ≠ y` can be replaced by typicality, which makes the range a square `U × U`.
Here `k` bounds the sum over any square, `t` bounds an atypical pair, and `d` a typical pair with `x = y`. -/
theorem norm_pairSum_le (code : Finset (Fin N → Bool)) (typical : (Fin N → Bool) → Prop)
    {h : (Fin N → Bool) → (Fin N → Bool) → ℂ} {k t : (Fin N → Bool) → (Fin N → Bool) → ℝ} {d : (Fin N → Bool) → ℝ}
    (main : ∀ U : Finset _, ‖∑ x ∈ U, ∑ y ∈ U, h x y‖ ≤ ∑ x ∈ U, ∑ y ∈ U, k x y)
    (atypical : ∀ x y, ¬(typical x ∧ typical y) → ‖h x y‖ ≤ t x y) (diagonal : ∀ x, typical x → ‖h x x‖ + k x x ≤ d x)
    (hk : ∀ x y, 0 ≤ k x y) (ht : ∀ x y, 0 ≤ t x y) (hd : ∀ x, 0 ≤ d x) :
    ‖pairSum code h‖ ≤ pairSum code (fun x y => k x y + t x y) + ∑ x ∈ code, d x := by
  classical
  have restrict {R : Type} [CommRing R] (F : (Fin N → Bool) → (Fin N → Bool) → R) :
      ∑ x ∈ code with typical x, ∑ y ∈ code with typical y, F x y =
        pairSum code (fun x y => if typical x ∧ typical y then F x y else 0) +
          ∑ x ∈ code, if typical x ∧ typical x then F x x else 0 := by
    rw [pairSum_add_diagonal, sum_filter]
    exact sum_congr rfl fun x _ => by by_cases c : typical x <;> simp [c, sum_filter]
  have bound := main {x ∈ code | typical x}
  rw [restrict, restrict] at bound
  -- Our sum is the sum over the typical square, plus the atypical pairs, minus the typical diagonal.
  have off : ‖pairSum code h - pairSum code fun x y => if typical x ∧ typical y then h x y else 0‖ ≤
      pairSum code (fun x y => k x y + t x y) - pairSum code fun x y => if typical x ∧ typical y then k x y else 0 := by
    simp only [pairSum, ← sum_sub_distrib]
    refine norm_sum_le_of_le _ fun x _ => norm_sum_le_of_le _ fun y _ => ?_
    split_ifs with c
    · simpa using ht x y
    · simpa using le_add_of_nonneg_of_le (hk x y) (atypical x y c)
  have same : ‖∑ x ∈ code, if typical x ∧ typical x then h x x else 0‖ ≤
      ∑ x ∈ code, d x - ∑ x ∈ code, if typical x ∧ typical x then k x x else 0 := by
    rw [← sum_sub_distrib]
    refine norm_sum_le_of_le _ fun x _ => ?_
    split_ifs with c
    · linarith [diagonal x c.1]
    · simpa using hd x
  have triangle (u v w : ℂ) : ‖u‖ ≤ ‖u - v‖ + ‖v + w‖ + ‖w‖ := by
    linarith [norm_le_norm_sub_add u v, norm_le_add_norm_add v w]
  exact (triangle _ _ _).trans ((add_le_add (add_le_add off bound) same).trans_eq (by ring))

end DelsarteLimit
