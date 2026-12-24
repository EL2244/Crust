import AlekhnovichSize.Background.Sparse
import Shared.Cryptography.Noise.Elimination
import Shared.LinearAlgebra.Subspaces
import Shared.LinearAlgebra.Estimates

/-! # Sparse random vectors avoid subspaces, and so are linearly independent (Lemma A.4(a)) -/

noncomputable section
namespace AlekhnovichSize
open Complexity Cryptography Finset Matrix Module Real

variable {ι W : Type} [Fintype ι] [AddCommGroup W] [Module F2 W] [FiniteDimensional F2 W] {n s t : ℕ} {p ε : ℝ}

section
variable {φ : Str n →ₗ[F2] W} (onto : Function.Surjective φ) {V : Submodule F2 W} (codim : finrank F2 V + s ≤ finrank F2 W)
include onto codim

/-- Independent bits with mean `p` satisfy `s` independent linear conditions with probability at most `(1 - p)^s`. -/
theorem pr_bernoulli_mem_le (p0 : 0 ≤ p) (half : p ≤ 1 / 2) : (bernoulliBits (Fin n) p).pr (φ · ∈ V) ≤ (1 - p) ^ s := by
  classical
  induction s generalizing V with
  | zero => simpa using Law.pr_le_one ..
  | succ s ih =>
    -- Some bit `i` is determined by the others, if the conditions hold.
    obtain ⟨i, out⟩ : ∃ i, φ (Pi.single i 1) ∉ V := by
      by_contra! all
      obtain rfl : V = ⊤ := Submodule.eq_top_iff'.2 <| onto.forall.2 fun x => by
        rw [pi_eq_sum_univ' x, map_sum]
        exact V.sum_mem fun i _ => by rw [map_smul]; exact V.smul_mem _ (all i)
      simp at codim
    let V' := V ⊔ Submodule.span F2 {φ (Pi.single i 1)}
    have shift (x : Str n) (a b : F2) : φ (Function.update x i a) = φ (Function.update x i b) + (a - b) • φ (Pi.single i 1) := by
      rw [← map_smul, ← map_add]
      exact congrArg φ (funext fun j => by by_cases same : j = i <;> simp [same])
    have wider (x : Str n) (b : F2) (h : φ (Function.update x i b) ∈ V) : φ x ∈ V' := by
      rw [← Function.update_eq_self i x, shift x (x i) b]
      exact Submodule.add_mem_sup h (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    have step (x : Str n) :
        ((bernoulliBit p).pr fun b => φ (Function.update x i b) ∈ V) ≤ (1 - p) * if φ x ∈ V' then 1 else 0 := by
      by_cases inside : φ x ∈ V'
      · rw [Law.pr_eq, ex_bernoulliBit p0 (by linarith), ite_eq_left inside]
        split_ifs with h₁ h₀ <;> try linarith
        exact absurd (by simpa [shift x 1 0] using V.sub_mem h₁ h₀) out
      · rw [Law.pr_eq_zero _ fun b h => inside (wider x b h), ite_eq_right inside, mul_zero]
    calc _ ≤ (1 - p) * (bernoulliBits (Fin n) p).pr (φ · ∈ V') := by
          rw [Law.pr_eq _ (φ · ∈ V'), ← Law.ex_const_mul]
          exact (Law.pr_pi_update _ i _).trans_le (Law.ex_mono _ step)
      _ ≤ (1 - p) * (1 - p) ^ s :=
          mul_le_mul_of_nonneg_left (ih (by rw [Submodule.finrank_sup_span_singleton out]; omega)) (by linarith)
      _ = _ := by ring

/-- **Lemma A.4(a).** A uniform vector of weight `t` satisfies them with probability at most `(n + 1) e^(-ts/n)`. -/
theorem pr_fixedWeight_mem_le (light : 2 * t ≤ n) : (fixedWeight n t).pr (φ · ∈ V) ≤ (n + 1) * exp (-(t * s / n)) := by
  have half : (t / n : ℝ) ≤ 1 / 2 :=
    div_le_of_le_mul₀ n.cast_nonneg (by norm_num) (by linarith [show (2 * t : ℝ) ≤ n by exact_mod_cast light])
  have likely := Noise.le_mass_binomial (show t ≤ n by omega)
  have pos := lt_of_lt_of_le (by positivity) likely
  have weight : (bernoulliBits (Fin n) (t / n)).pr (hammingNorm · = t) = (binomial n (t / n)).mass t := by
    rw [← Law.mass_map, bernoulli_map_hammingNorm (by positivity) (by linarith), Fintype.card_fin]
  rw [← bernoulli_cond_weight (by positivity) (by linarith) pos]
  refine (Law.pr_cond_le (weight ▸ pos) _).trans ?_
  have bits : (bernoulliBits (Fin n) (t / n)).pr (φ · ∈ V) ≤ exp (-(t * s / n)) :=
    (pr_bernoulli_mem_le onto codim (by positivity) half).trans
      ((one_sub_pow_le_exp_neg_mul (by linarith) s).trans_eq (congrArg exp (by ring)))
  rw [weight]
  exact (div_le_div₀ (exp_pos _).le bits (by positivity) likely).trans_eq (by field_simp)

end

/-- Independent random vectors are linearly independent if each is unlikely to lie in the span of those drawn no later than
it. -/
theorem pr_dependent_le {μ : ι → Law W} (time : ι → ℕ)
    (avoids : ∀ i (V : Submodule F2 W), finrank F2 V ≤ #{j | time j ≤ time i} → (μ i).pr (· ∈ V) ≤ ε) :
    (Law.pi μ).pr (¬LinearIndependent F2 ·) ≤ Fintype.card ι * ε := by
  classical
  let earlier (i : ι) (x : ι → W) : Finset W := (({j | time j ≤ time i} : Finset ι).erase i).image x
  refine le_trans (Law.pr_mono _ fun x dependent => ?_)
    (Law.pr_exists_le_card_mul_const _ (E := fun i x => x i ∈ Submodule.span F2 (earlier i x : Set W)) fun i => ?_)
  · -- Take the last vector that occurs in a linear relation.
    obtain ⟨g, relation, i₀, h₀⟩ := Fintype.not_linearIndependent_iff.1 dependent
    obtain ⟨i, occurs, last⟩ := exists_max_image {j | g j ≠ 0} time ⟨i₀, by simpa using h₀⟩
    rw [← add_sum_erase _ _ (mem_univ i), F2.eq_one_of_ne_zero (mem_filter.1 occurs).2, one_smul] at relation
    refine ⟨i, ?_⟩
    rw [eq_neg_of_add_eq_zero_left relation]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
    by_cases zero : g j = 0
    · simp [zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_coe.2 (mem_image_of_mem x
      (mem_erase.2 ⟨(mem_erase.1 hj).1, by simpa using last j (by simpa using zero)⟩))))
  · rw [Law.pr_pi_update _ i]
    refine Law.ex_le_const _ fun x => ?_
    have same (a) : earlier i (Function.update x i a) = earlier i x :=
      image_congr fun j hj => Function.update_of_ne (mem_erase.1 hj).1 ..
    simp only [same, Function.update_self]
    exact avoids i _ ((finrank_span_finset_le_card _).trans (card_image_le.trans card_erase_le))

/-- Independent rows have a right inverse. -/
theorem exists_rightInverse_of_independent [DecidableEq ι] {L : ι → Str n} (h : LinearIndependent F2 L) :
    ∃ G : Matrix (Fin n) ι F2, of L * G = 1 :=
  Noise.exists_rightInverse fun g zero => (vecMul_injective_iff (M := of L)).2 h (by simpa [mulVec_transpose] using zero)

/-- Independent rows map a uniform matrix to a uniform matrix. -/
theorem law_mul_of_independent {L : ι → Str n} (h : LinearIndependent F2 L) (d : ℕ) :
    (law fun G : Matrix (Fin n) (Fin d) F2 => of L * G) = unif _ := by
  classical
  obtain ⟨M, inverse⟩ := exists_rightInverse_of_independent h
  exact Noise.law_additive (Matrix.mul_add _) fun B => ⟨M * B, by simp only [← Matrix.mul_assoc, inverse, Matrix.one_mul]⟩

end AlekhnovichSize
