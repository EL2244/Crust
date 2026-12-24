import OrDegree.Rounds.Loss

/-!
# Section 5.4: the support in a good round

Let `D` be the durability of a good monomial. Every monomial scores less than `2 D + κ`, so the derivatives by sets that
are nearly as durable have low degree. The first union is then large by the Schwartz–Zippel lemma, and each later one is
admissible, so it is smaller than the one before by at most the loss of its step. The last union lies in the support
of `Q`.
-/

namespace OrDegree

open Finset Function Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {κ b D D' : ℕ} {life : ι → ℕ} {Q : Multilinear ι} {S W : Finset ι}

omit [DecidableEq ι] in
/-- **Step 1.** A candidate is large, and a set that contains it is durable. -/
theorem le_of_mem_candidates (hW : W ∈ candidates κ (after b life) D') (sub : W ⊆ S) :
    D' ≤ #W ∧ D' ≤ durability κ life S :=
  have durable := (mem_candidates.1 hW).2
  ⟨durable.trans (durability_le_card _ _ _), durable.trans (durability_mono κ (after_le b life) sub)⟩

/-- **Step 2.** The derivatives have low degree. -/
theorem degree_deriv_of_mem_candidates (best : ∀ S ∈ Q.monomials, #S + durability κ life S < 2 * D + κ)
    (hW : W ∈ candidates κ (after b life) (D - κ * b)) : HasCubeDegreeLE (Q.deriv W) (2 * (κ * b) + κ - 1) := by
  refine Q.degree_deriv fun S hS sub => ?_
  have := best S hS
  have := le_of_mem_candidates hW sub
  omega

/-- **Step 3.** The right guess is admissible. -/
theorem admissible_of_best (hκ : 0 < κ) (hb : 0 < b) (best : ∀ S ∈ Q.monomials, #S + durability κ life S < 2 * D + κ)
    (hS : S ∈ Q.monomials) (durable : D ≤ durability κ life S) : Admissible κ b Q (after b life) (D - κ * b) where
  nonempty :=
    (Q.support_deriv_nonempty hS (filter_subset _ S)).mono fun _ hx => ⟨_, filter_mem_candidates durable b, hx⟩
  near_largest := by
    rintro D' ⟨x, W, hW, hx⟩
    obtain ⟨S', hS', sub⟩ := Q.exists_monomial_of_deriv_ne_zero hx
    have := best S' hS'
    have := le_of_mem_candidates hW sub
    have := card_le_card sub
    have := Nat.le_mul_of_pos_right κ hb
    omega
  low_degree := .biUnion fun W hW =>
    ⟨_, (degree_deriv_of_mem_candidates best hW).mono (by have := Nat.le_mul_of_pos_right κ hb; omega), rfl⟩

/-- **Lemma 5.7.** In a good round, the support has measure at least `2^(1 - κ)` times `exp (-Y)`. -/
theorem IsGood.le_μ_support (good : IsGood κ Q life) (hκ : 0 < κ) {m : ℕ} (bounded : ∀ i, life i ≤ m) :
    2 / 2 ^ κ * exp (-totalLoss κ Q life m) ≤ μ (support Q.eval) := by
  obtain ⟨S, hS, top, nearly_durable⟩ := good
  let D := durability κ life S
  have best (S') (hS' : S' ∈ Q.monomials) : #S' + durability κ life S' < 2 * D + κ := by
    have : score κ life S' ≤ score κ life S := top ▸ le_sup hS'
    simp only [score] at this
    omega
  let B (b : ℕ) := derivUnion κ Q (after b life) (D - κ * b)
  have first : 2 / 2 ^ κ ≤ μ (B 0) := by
    have hW := filter_mem_candidates (le_refl D) 0
    calc (2 / 2 ^ κ : ℝ) = 1 / 2 ^ (2 * (κ * 0) + κ - 1) := by simp [pow_sub₀ _ _ (Nat.succ_le_of_lt hκ), div_eq_mul_inv]
      _ ≤ _ := schwartz_zippel (degree_deriv_of_mem_candidates best hW) (Q.support_deriv_nonempty hS (filter_subset _ S))
      _ ≤ μ (B 0) := μ_mono fun _ hx => ⟨_, hW, hx⟩
  have step (b : ℕ) : μ (B b) * exp (-loss κ Q life (b + 1)) ≤ μ (B (b + 1)) := by
    have admissible := admissible_of_best hκ b.succ_pos best hS le_rfl
    rw [loss, exp_neg, exp_log (maxGrowth_pos _ _), mul_inv_le_iff₀ (maxGrowth_pos _ _), mul_comm]
    exact (μ_mono (derivUnion_subset_cylinder κ Q life D b)).trans
      (μ_cylinder_le_maxGrowth (mem_admissibleUnions.2 ⟨_, admissible, rfl⟩) admissible.nonempty _)
  have chain (b : ℕ) : 2 / 2 ^ κ * exp (-totalLoss κ Q life b) ≤ μ (B b) := by
    induction b with
    | zero => simpa [totalLoss] using first
    | succ b ih =>
      rw [totalLoss, sum_Icc_succ_top b.succ_pos, neg_add, exp_add, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right ih (exp_pos _).le).trans (step b)
  exact (chain m).trans (μ_mono (derivUnion_subset_support bounded))

end OrDegree
