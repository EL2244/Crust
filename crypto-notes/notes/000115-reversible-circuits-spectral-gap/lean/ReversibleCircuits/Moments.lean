import ReversibleCircuits.Counts.Closeness
/-!
# The gap as a norm of moment operators

The transition operator on all tuples, with or without repeated strings, is the mean of the `t`-th tensor powers of the
permutation matrices. Its distance from the same operator for a uniform element of a group is the form in which gaps are stated
for quantum circuits. Each orbit of tuples is covered evenly by tuples of distinct strings, so biases decide this distance.
-/
noncomputable section
namespace ReversibleCircuits
open Equiv Function Finset Matrix

variable {n s t : ℕ} {μ : RandomPerm n} {G : Subgroup (Perm (Str n))}

/-- Suppose that every tuple `x` has a cover: a tuple of `s` distinct strings whose image under an element of `G` determines
the image of `x`. -/
theorem norm_sub_average_le (inside : ∀ π ∈ μ.support, π ∈ G)
    (cover : ∀ x : Tuple n t, ∃ y : Tuple n s, Injective y ∧ ∀ π ∈ G, π • y = y → π • x = x) :
    ‖toEuclideanCLM (𝕜 := ℝ) (transition μ t - average G t)‖ ≤ biasNorm μ s := by
  classical
  have nonneg := biasNorm_nonneg μ s
  suffices ∀ f, l2Norm ((transition μ t - average G t) *ᵥ f) ≤ biasNorm μ s * l2Norm f from
    ContinuousLinearMap.opNorm_le_bound _ nonneg fun f => by
      simpa only [l2Norm_eq_norm_toLp, ← toEuclideanCLM_toLp, WithLp.toLp_ofLp] using this f.ofLp
  intro f
  have P := isStarProjection_average G t
  let g := f - average G t *ᵥ f
  have step : (transition μ t - average G t) *ᵥ f = transition μ t *ᵥ g := funext fun x => by
    rw [sub_mulVec, mulVec_sub, Pi.sub_apply, Pi.sub_apply, transition_mulVec μ (_ *ᵥ f),
      μ.ex_congr_support fun π hπ => average_apply_smul (G.inv_mem (inside π hπ)) f x, Law.ex_const]
  have centred (x) : ((unif G).ex fun π => g (π.1 • x)) = 0 :=
    (average_mulVec G g x).symm.trans (by rw [mulVec_sub, P.mulVec_mulVec_self, sub_self, Pi.zero_apply])
  have each (x : Tuple n t) :
      ((unif G).ex fun π => (transition μ t *ᵥ g) (π.1 • x) ^ 2) ≤ biasNorm μ s ^ 2 * (unif G).ex fun π => g (π.1 • x) ^ 2 := by
    obtain ⟨y, distinct, decides⟩ := cover x
    let lift (φ : Tuple n t → ℝ) (z : Tuple n s) : ℝ := (unif G).ex fun π => if π.1 • y = z then φ (π.1 • x) else 0
    let p := (unif G).pr (·.1 • y = y)
    have total (φ) : ∑ z, lift φ z = (unif G).ex fun π => φ (π.1 • x) := by simp [lift, ← Law.ex_sum]
    have value (φ) (σ : G) : lift φ (σ.1 • y) = p * φ (σ.1 • x) := by
      simp only [lift, p]
      rw [← ex_unif_comp (law_mul_left σ), Law.pr_eq, ← Law.ex_mul_const]
      refine Law.ex_congr _ fun π => ?_
      simp only [Subgroup.coe_mul, mul_smul, smul_left_cancel_iff]
      split_ifs with h
      · rw [decides _ π.2 h, one_mul]
      · rw [zero_mul]
    have length (φ) : l2Norm (lift φ) ^ 2 = p * (unif G).ex fun π => φ (π.1 • x) ^ 2 := by
      rw [l2Norm_sq_real, ← total fun x => φ x ^ 2, mul_sum]
      refine sum_congr rfl fun z _ => ?_
      by_cases h : ∃ σ : G, σ.1 • y = z
      · obtain ⟨σ, rfl⟩ := h
        rw [value, value fun x => φ x ^ 2]
        ring
      · simp [lift, not_exists.1 h]
    have commutes : transition μ s *ᵥ lift g = lift (transition μ t *ᵥ g) := funext fun z => by
      have inner (π : G) : (if π.1 • y = z then (transition μ t *ᵥ g) (π.1 • x) else 0) =
          μ.ex fun ρ => if π.1 • y = z then g (ρ⁻¹ • π.1 • x) else 0 := by
        split_ifs <;> simp [transition_mulVec]
      simp only [lift, inner]
      rw [transition_mulVec, Law.ex_comm (unif G)]
      refine μ.ex_congr_support fun ρ hρ => ?_
      rw [← ex_unif_comp (law_mul_left (⟨ρ, inside ρ hρ⟩ : G)⁻¹)]
      simp [mul_smul]
    have bias : IsBias (lift g) := by
      refine ⟨fun z hz => ?_, (total g).trans (centred x)⟩
      exact (Law.ex_congr _ fun π => ite_eq_right fun e => hz (by rwa [← e, injective_smul_iff])).trans (Law.ex_const ..)
    have shrinks := pow_le_pow_left₀ (l2Norm_nonneg _) (bias.l2Norm_step_le μ) 2
    rw [commutes, mul_pow, length, length, mul_left_comm] at shrinks
    exact le_of_mul_le_mul_left shrinks (pr_unif_pos ⟨1, one_smul ..⟩)
  have all (φ : Tuple n t → ℝ) : ∑ x, ((unif G).ex fun π => φ (π.1 • x) ^ 2) = l2Norm φ ^ 2 := by
    simp only [← Law.ex_sum, sum_smul_tuple _ fun x => φ x ^ 2, Law.ex_const, l2Norm_sq_real]
  have summed := sum_le_sum fun x (_ : x ∈ univ) => each x
  rw [← mul_sum, all, all, ← mul_pow] at summed
  have short : l2Norm g ≤ l2Norm f := (loss_eq G f).ge.trans (P.one_sub.l2Norm_mulVec_le f)
  rw [step]
  exact (le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg nonneg (l2Norm_nonneg g)) summed).trans
    (mul_le_mul_of_nonneg_left short nonneg)

/-- The norm on biases is the distance, on all tuples, from the transition operator of a uniform permutation. -/
theorem norm_sub_unif (μ : RandomPerm n) (ht : t ≤ 2 ^ n) :
    ‖toEuclideanCLM (𝕜 := ℝ) (transition μ t - transition (unif (Perm (Str n))) t)‖ = biasNorm μ t := by
  refine le_antisymm ?_ ((biasNorm_le_iff (norm_nonneg _)).2 fun f hf => ?_)
  · rw [← uniformIn_top]
    refine norm_sub_average_le (fun _ _ => trivial) fun x => ?_
    obtain ⟨T, sub, card⟩ := exists_superset_card_eq (s := univ.image x) (card_image_le.trans_eq (card_fin t)) (card_str n ▸ ht)
    let e := (T.equivFinOfCardEq card).symm
    refine ⟨fun j => e j, Subtype.val_injective.comp e.injective, fun π _ fixes => funext fun j => ?_⟩
    simpa using congrFun fixes (e.symm ⟨x j, sub (mem_image_of_mem x (mem_univ j))⟩)
  · have := (toEuclideanCLM (𝕜 := ℝ) (transition μ t - transition (unif (Perm (Str n))) t)).le_opNorm (.toLp 2 f)
    simp only [l2Norm_eq_norm_toLp]
    rwa [toEuclideanCLM_toLp, sub_mulVec, hf.transition_unif, sub_zero] at this

/-- An even permutation is determined by the images of `2ⁿ - 2` strings. So for a walk by even permutations, the gap at
`2ⁿ - 2` strings bounds the distance from a uniform even permutation for any number of strings. -/
theorem norm_sub_alternating_le (even : ∀ π ∈ μ.support, π ∈ alternatingGroup (Str n)) (t : ℕ) :
    ‖toEuclideanCLM (𝕜 := ℝ) (transition μ t - average (alternatingGroup (Str n)) t)‖ ≤ biasNorm μ (2 ^ n - 2) := by
  refine norm_sub_average_le even fun x => ?_
  obtain ⟨y, distinct⟩ := exists_distinct (n := n) (Nat.sub_le _ 2)
  refine ⟨y, distinct, fun π hπ fixes => ?_⟩
  have few : #π.support ≤ 2 := by
    refine (card_le_card (t := (univ.image y)ᶜ) fun a moved => ?_).trans ?_
    · simpa using fun j (e : y j = a) => Perm.mem_support.1 moved (e ▸ congrFun fixes j)
    · rw [card_compl, card_image_of_injective _ distinct, card_str, card_univ, Fintype.card_fin]
      omega
  rcases few.eq_or_lt with two | one
  · exact absurd ((Perm.card_support_eq_two.1 two).sign_eq.symm.trans (Perm.mem_alternatingGroup.1 hπ)) (by decide)
  · rw [Perm.card_support_le_one.1 (by omega : #π.support ≤ 1), one_smul]

theorem even_of_mem_support_allToAll (hn : 4 ≤ n) : ∀ π ∈ (allToAll n).support, π ∈ alternatingGroup (Str n) := by
  have := nonempty_triple (n := n) (by omega)
  simp only [allToAll_eq, groupWalk, uniformIn, Law.mem_support_bind, mem_support_law]
  rintro _ ⟨w, -, π, rfl⟩
  exact actingOn_le_alternatingGroup hn w π.2

end ReversibleCircuits
