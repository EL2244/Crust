import Shared.Algebra.Counting.RandomMatrix
import Shared.LinearAlgebra.RankNormalForm
import Shared.Probability.Coupling
import RandomShortening.Definitions
import RandomShortening.Hashing.Advantage

/-!
# The easy case: a pool of uniform vectors (Section 2.1)

Shortening at uniform vectors selects a uniform subcode, provided that the vectors are linearly independent. A uniform
subcode is very nearly the span of uniform codewords, and these take uniform values at independent positions.
-/

noncomputable section

namespace RandomShortening

open Finset Matrix Module Submodule

/-- Two distributions that are both uniform on `A` are close, if both nearly always land in `A`. -/
private theorem close_of_uniform_on {α : Type} {μ μ' : Law α} (A : α → Prop)
    (uniform : ∀ x y, A x → A y → μ.mass x = μ.mass y) (uniform' : ∀ x y, A x → A y → μ'.mass x = μ'.mass y) :
    Close (μ.pr (¬A ·) + μ'.pr (¬A ·)) μ μ' := by
  by_cases! above : ∀ x, A x → μ'.mass x ≤ μ.mass x
  · exact (close_of_mass_ratio (bad := (¬A ·)) le_rfl fun x _ hx => by simpa using above x (not_not.1 hx)).mono
      (add_le_add (μ.pr_nonneg _) le_rfl)
  · obtain ⟨y, hy, below⟩ := above
    refine (close_of_mass_ratio (bad := (¬A ·)) le_rfl fun x _ hx => ?_).symm.mono (by linarith [μ'.pr_nonneg (¬A ·)])
    rw [uniform x y (not_not.1 hx) hy, uniform' x y (not_not.1 hx) hy]
    linarith

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [Finite V] {n k j K : ℕ}

/-- The linear relations that the vectors `J` satisfy modulo `U`. -/
abbrev relationsMod (J : Fin n → V) (U : Submodule F V) : Submodule F (Fin n → F) :=
  U.comap (Fintype.linearCombination F J)

/-- The minor is the dual of the space of relations that the kept vectors satisfy modulo the pool. -/
def minorOfSpan (J : Fin n → Fin K → F) (U : Submodule F (Fin K → F)) : LinearCode F (Fin n) := (relationsMod J U).perp

theorem minorOfSpan_eq (J : Fin n → Fin K → F) (U : Submodule F (Fin K → F)) :
    minorOfSpan J U = U.perp.map (Matrix.of J).mulVecLin := by
  rw [minorOfSpan, ← perp_inj, perp_perp]
  ext c
  have adjoint (x : Fin K → F) : x ⬝ᵥ Fintype.linearCombination F J c = (Matrix.of J *ᵥ x) ⬝ᵥ c := by
    simp only [Fintype.linearCombination_apply, dotProduct, mulVec, Finset.sum_apply, mul_sum, sum_mul]
    exact sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp; ring)
  conv_lhs => rw [mem_comap, ← U.perp_perp, mem_perp]
  simp only [adjoint]
  exact ⟨by rintro h _ ⟨x, hx, rfl⟩; exact h x hx, fun h x hx => h _ ⟨x, hx, rfl⟩⟩

theorem minorOfRows_eq (J : Fin n → Fin K → F) (pool : Fin j → Fin K → F) :
    minorOfRows J pool = minorOfSpan J (rowSpan F pool) := by
  rw [minorOfSpan_eq, minorOfRows, ← perp_span_rows]
  rfl

/-- The span of uniform vectors favours no subspace over another of the same dimension. -/
theorem mass_randomSpan_unif {S T : Submodule F V} (h : finrank F S = finrank F T) :
    (randomSpan F (unif V) j).mass S = (randomSpan F (unif V) j).mass T := by
  obtain ⟨e, rfl⟩ := exists_linearEquiv_map_eq h
  conv_rhs => rw [← unif_map_onto (ψ := e.toLinearMap) e.surjective, randomSpan_map]
  exact (Law.mass_map_of_injective _ (map_injective_of_injective e.injective) S).symm

variable [Fintype F]

theorem pr_randomSpan_unif_finrank :
    (randomSpan F (unif V) j).pr (finrank F · = j) = independentFraction (Fintype.card F) (finrank F V) j := by
  have := pr_linearIndependent (K := F) (V := V) (ι := Fin j)
  rw [unif_fun, Fintype.card_fin] at this
  rw [← this, randomSpan, Law.pr_map]
  exact Law.pr_congr _ fun u => by rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank, eq_comm]

theorem card_pow_div_le {d z : ℕ} (h : d + z ≤ K) : (Fintype.card F : ℝ) ^ d / (Fintype.card F : ℝ) ^ K ≤ 2⁻¹ ^ z := by
  have two_le : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  generalize (Fintype.card F : ℝ) = q at two_le
  have pos : 0 < q := by linarith
  calc q ^ d / q ^ K ≤ q ^ d / q ^ (d + z) := by gcongr; linarith
    _ = q⁻¹ ^ z := by rw [inv_pow, pow_add]; field_simp
    _ ≤ _ := by gcongr

theorem randomCode_eq_randomSpan : randomCode F n k = randomSpan F (unif (Fin n → F)) k := by
  rw [randomSpan, ← unif_fun, ← law_bijective (e := fun (A : Matrix (Fin n) (Fin k) F) j i => A i j)
    (Function.bijective_iff_has_inverse.2 ⟨fun u => Matrix.of fun i j => u j i, fun _ => rfl, fun _ => rfl⟩)]
  exact Law.map_congr _ fun A => Matrix.range_mulVecLin A

/-- If the kept vectors are uniform, then every pool that leaves dimension `k` gives a random code. -/
theorem minor_of_uniform_kept {U : Submodule F (Fin K → F)} (h : finrank F U + k = K) :
    (unif (Fin n → Fin K → F)).map (minorOfSpan · U) = randomCode F n k := by
  obtain ⟨ψ, onto, rfl⟩ := exists_onto_ker_eq U h
  have images : (unif (Fin n → Fin K → F)).map (ψ ∘ ·) = unif (Fin n → Fin k → F) :=
    unif_map_onto (ψ := ψ.compLeft (Fin n)) onto.comp_left
  refine (Law.map_congr _ fun J => ?_).trans (congrArg (Law.map · fun B => code (Matrix.of B)) images)
  calc minorOfSpan J (LinearMap.ker ψ) = minorOfSpan (ψ ∘ J) ⊥ :=
        congrArg perp (Submodule.ext fun c => by simp [Fintype.linearCombination_apply])
    _ = code (Matrix.of (ψ ∘ J)) := by rw [minorOfSpan_eq, perp_bot, Submodule.map_top, code]

/-- Uniform vectors that should leave dimension `k` are linearly dependent with probability at most `2 q⁻ᵏ⁻¹`. -/
theorem pr_uniform_pool_dependent_le (hK : k + j = K) :
    (randomSpan F (unif (Fin K → F)) j).pr (¬finrank F · = j) ≤ 2 / (Nat.card F : ℝ) ^ (k + 1) := by
  have two_le : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  rw [Law.pr_not, pr_randomSpan_unif_finrank, finrank_fin_fun, Nat.card_eq_fintype_card, ← hK]
  refine (one_sub_independentFraction_le two_le).trans ?_
  generalize (Fintype.card F : ℝ) = q at two_le
  have q_pos : 0 < q := by linarith
  rw [div_le_div_iff₀ (mul_pos (by linarith) (by positivity)) (by positivity), pow_add q k j, pow_succ q k]
  linarith [mul_pos (pow_pos q_pos k) q_pos,
    mul_nonneg (mul_pos (pow_pos q_pos k) (pow_pos q_pos j)).le (sub_nonneg.2 two_le)]

/-- **The easy case.** If `j` uniform vectors are to bring the dimension down from `k + j` to `k`, then the minor is close
to a random code. -/
theorem minor_of_uniform_pool {J : Fin n → Fin K → F} (independent : LinearIndependent F J) (hK : k + j = K) :
    Close (2 / (Nat.card F : ℝ) ^ (k + 1) + 2⁻¹ ^ j) ((randomSpan F (unif (Fin K → F)) j).map (minorOfSpan J))
      (randomCode F n k) := by
  have onto : Function.Surjective (Matrix.of J).mulVecLin := by
    rw [← LinearMap.range_eq_top, ← Submodule.map_top, ← perp_bot, ← minorOfSpan_eq, minorOfSpan, ← perp_bot]
    exact congrArg perp (eq_bot_iff.2 fun c hc => funext (Fintype.linearIndependent_iff.1 independent c hc))
  -- The subcode, and the span of `k` uniform codewords, are both uniform given that they have dimension `k`.
  have compare := close_of_uniform_on (μ := (randomSpan F (unif (Fin K → F)) j).map perp)
    (μ' := randomSpan F (unif (Fin K → F)) k) (finrank F · = k)
    (fun S T hS hT => by
      rw [← S.perp_perp, ← T.perp_perp, Law.mass_map_of_injective _ fun _ _ => perp_inj.1,
        Law.mass_map_of_injective _ fun _ _ => perp_inj.1]
      exact mass_randomSpan_unif (by rw [finrank_perp, finrank_perp, hS, hT]))
    fun S T hS hT => mass_randomSpan_unif (hS.trans hT.symm)
  rw [randomCode_eq_randomSpan, ← unif_map_onto onto, randomSpan_map, funext (minorOfSpan_eq J)]
  refine (compare.map (·.map (Matrix.of J).mulVecLin)).mono (add_le_add ?_ ?_)
  · rw [Law.pr_map]
    refine (Law.pr_mono _ fun S => ?_).trans (pr_uniform_pool_dependent_le hK)
    rw [finrank_perp, Fintype.card_fin]
    omega
  · rw [Law.pr_not, pr_randomSpan_unif_finrank, finrank_fin_fun]
    exact (one_sub_independentFraction_le_div (by exact_mod_cast Fintype.one_lt_card (α := F)) K k).trans
      (card_pow_div_le hK.le)

end RandomShortening
