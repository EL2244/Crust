import OptimalRounds.General.Transition

/-!
# A pattern that survives is a bias that does not shrink

Take a uniform tuple of distinct inputs, written `π ∘ x` with a uniform permutation `π`. The norm of a cipher bounds the
correlation between any statistic of these inputs and the same statistic of the outputs. This is how a norm is bounded
from below.
-/

noncomputable section
namespace OptimalRounds
open Equiv Finset Function AESIndependence

variable {V : Type} [Fintype V] {t : ℕ} {E : Law (V → V)} {c : ℝ} {x : Fin t → V}

theorem sum_sends_mul (E : Law (V → V)) (x : Fin t → V) (φ : (Fin t → V) → ℝ) :
    ∑ y, sends E x y * φ y = E.ex fun e => φ (e ∘ x) := by
  simp only [sends_eq_mass, ← Law.ex_eq_sum_mass, Law.ex_map]

theorem ex_perm_eq_sum (hx : Injective x) (φ : (Fin t → V) → ℝ) :
    ((unif (Perm V)).ex fun π => φ (π ∘ x)) = ∑ y, uniformTuple V t y * φ y := by
  classical
  refine (sum_sends_mul (uniformPermutation V) x φ).symm.trans (sum_congr rfl fun y _ => congrArg (· * _) ?_)
  rw [uniformTuple_apply]
  split_ifs with hy
  · exact sends_uniform hx hy
  · exact (isRandomPerm_law Equiv.bijective).sends_eq_zero (by tauto)

theorem abs_sum_transition_mul_le (shrinks : ShrinksBias E t c) {f : (Fin t → V) → ℝ} (hf : IsBias f) :
    |∑ y, transition E f y * f y| ≤ c * ∑ y, f y ^ 2 := by
  have schwarz := Real.abs_le_sqrt (sum_mul_sq_le_sq_mul_sq univ (transition E f) f)
  rw [Real.sqrt_mul (by positivity)] at schwarz
  refine schwarz.trans ((mul_le_mul_of_nonneg_right (shrinks f hf) (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [mul_assoc, Real.mul_self_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]

/-- The norm bounds the correlation of a statistic `φ` before and after the cipher. -/
theorem correlation_le_norm (hE : IsRandomPerm E) (shrinks : ShrinksBias E t c) (hx : Injective x)
    (φ : (Fin t → V) → ℝ) (centred : ((unif (Perm V)).ex fun π => φ (π ∘ x)) = 0) :
    |(unif (Perm V)).ex fun π => φ (π ∘ x) * E.ex fun e => φ (e ∘ π ∘ x)| ≤
      c * (unif (Perm V)).ex fun π => φ (π ∘ x) ^ 2 := by
  classical
  let f (y : Fin t → V) := uniformTuple V t y * φ y
  have bound := abs_sum_transition_mul_le shrinks (f := f)
    ⟨fun y hy => by simp [f, uniformTuple_apply, hy], (ex_perm_eq_sum hx φ).symm.trans centred⟩
  have pos : 0 < p₀ V t := p₀_pos (le_card_of_injective hx)
  have product : ∑ y, transition E f y * f y =
      p₀ V t * ∑ y, uniformTuple V t y * (φ y * E.ex fun e => φ (e ∘ y)) := by
    simp only [transition, sum_mul, mul_assoc (f _)]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_sum, sum_sends_mul]
    by_cases hy : Injective y
    · have after : (E.ex fun e => f (e ∘ y)) = E.ex fun e => p₀ V t * φ (e ∘ y) :=
        E.ex_congr_support fun e he => by simp only [f, uniformTuple_apply, ite_eq_left ((hE e he).injective.comp hy)]
      rw [after, Law.ex_const_mul]
      simp only [f]
      ring
    · simp [f, uniformTuple_apply, hy]
  have square : ∑ y, f y ^ 2 = p₀ V t * ∑ y, uniformTuple V t y * φ y ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [f, uniformTuple_apply]
    split_ifs <;> ring
  rw [product, square, abs_mul, abs_of_pos pos, mul_left_comm, ← ex_perm_eq_sum hx, ← ex_perm_eq_sum hx] at bound
  exact le_of_mul_le_mul_left bound pos

/-- Let the cipher be a fixed permutation `S` between random ones that keep a pattern `A`, and let `ω` be the
probability of the pattern. The norm bounds the correlation of the pattern before and after `S`. -/
theorem pattern_le_norm (shrinks : ShrinksBias E t c) (hx : Injective x) (A : (Fin t → V) → Prop) (S : Perm V)
    (form : ∀ e ∈ E.support, ∃ first last : Perm V,
      e = last ∘ S ∘ first ∧ (∀ y, A (first ∘ y) ↔ A y) ∧ ∀ y, A (last ∘ y) ↔ A y)
    {ω both : ℝ} (hω : ((unif (Perm V)).pr fun π => A (π ∘ x)) = ω)
    (hboth : ((unif (Perm V)).pr fun π => A (π ∘ x) ∧ A (S ∘ π ∘ x)) = both) : |both - ω ^ 2| ≤ c * (ω - ω ^ 2) := by
  classical
  let φ (y : Fin t → V) : ℝ := (if A y then 1 else 0) - ω
  have covariance (σ : Perm V) : ((unif (Perm V)).ex fun π => φ (π ∘ x) * φ (σ ∘ π ∘ x)) =
      ((unif (Perm V)).pr fun π => A (π ∘ x) ∧ A (σ ∘ π ∘ x)) - ω ^ 2 := by
    have expand (y z : Fin t → V) : φ y * φ z =
        (if A y ∧ A z then 1 else 0) - ω * (if A y then 1 else 0) - ω * (if A z then 1 else 0) + ω ^ 2 := by
      simp only [φ, ite_and]
      split_ifs <;> ring
    have after : ((unif (Perm V)).pr fun π => A (σ ∘ π ∘ x)) = ω :=
      (pr_unif_comp (law_mul_left σ) fun π => A (π ∘ x)).trans hω
    simp only [expand, Law.ex_add, Law.ex_sub, Law.ex_const_mul, Law.ex_const, ← Law.pr_eq, hω, after]
    ring
  -- The random permutations drop out: both keep `φ`, and the first keeps the inputs uniform.
  have same (e) (he : e ∈ E.support) : ((unif (Perm V)).ex fun π => φ (π ∘ x) * φ (e ∘ π ∘ x)) = both - ω ^ 2 := by
    obtain ⟨first, last, rfl, before, after⟩ := form e he
    rw [← hboth, ← covariance]
    refine (Law.ex_congr _ fun π => ?_).trans (ex_unif_comp (law_mul_left first) _)
    simp only [φ, Perm.coe_mul, comp_assoc, before, after]
  have permutes : IsRandomPerm E := fun e he => by
    obtain ⟨first, last, rfl, -⟩ := form e he
    exact (last * S * first).bijective
  have bound := correlation_le_norm permutes shrinks hx φ <| by
    simp only [φ, Law.ex_sub, Law.ex_const, ← Law.pr_eq, hω, sub_self]
  have variance := covariance 1
  simp only [Perm.coe_one, id_comp, and_self, hω, ← sq] at variance
  rw [variance] at bound
  simp only [← Law.ex_const_mul] at bound
  rwa [Law.ex_comm, E.ex_congr_support same, Law.ex_const] at bound

end OptimalRounds
