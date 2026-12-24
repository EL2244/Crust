import PermutedCodes.Interpolation.Hasse
import PermutedCodes.Interpolation.HoldBack
import Shared.LinearAlgebra.Binomial
import Shared.LinearAlgebra.Estimates
import Shared.LinearAlgebra.RankNormalForm

/-!
# Few common zeros (Lemma 6.3)

A space of polynomials that lacks a fraction `ε` of the dimension has at most a fraction `O(T ε)` of all points as common
zeros. If the common zeros have density `z`, then `O(T / z)` random moves of them cover the space. A polynomial that lies in
all the moved spaces vanishes everywhere to order `j`, and so is zero. Each move removes only a fraction `ε` of the
dimension, so there must have been `1 / ε` of them.
-/

noncomputable section

namespace PermutedCodes

open Finset Module MvPolynomial

variable {K : Type} [Field K] [Fintype K] {T τ j s : ℕ} {V W : Submodule K (MvPolynomial (Fin T) K)} {z : ℝ}

/-- **Lemma 6.2.** No nonzero polynomial of degree below `q j` vanishes to order `j` everywhere. -/
theorem eq_zero_of_vanishes_everywhere {Ψ : MvPolynomial (Fin T) K} (hΨ : Ψ.totalDegree < Fintype.card K * j)
    (h : ∀ a, Ψ.VanishesToOrder a j) : Ψ = 0 := by
  by_contra ne
  have count := sum_order_mul_card_le ne univ (fun _ => j) fun a _ => h a
  simp only [Fintype.piFinset_univ, sum_const, card_univ, Fintype.card_fun, smul_eq_mul] at count
  nlinarith [pow_pos (Fintype.card_pos (α := K)) (Fintype.card (Fin T))]

/-- If a random move works for each point with probability `z`, then `(T ln q + 1) / z` moves work for all of them. -/
theorem exists_cover {Γ : Type} (μ : Law Γ) (Ω : Finset (Fin T → K)) (works : Γ → (Fin T → K) → Prop) (hz : 0 < z)
    (h : ∀ a ∈ Ω, z ≤ μ.pr (works · a)) :
    ∃ (M : ℕ) (g : Fin M → Γ), z * M ≤ T * Real.log (Fintype.card K) + z ∧ ∀ a ∈ Ω, ∃ i, works (g i) a := by
  set L := T * Real.log (Fintype.card K) with hL
  obtain ⟨M, lower, upper⟩ : ∃ M : ℕ, L < M * z ∧ z * M ≤ L + z := by
    have floor := (le_div_iff₀ hz).1 (Nat.floor_le (a := L / z) (by positivity))
    exact ⟨⌊L / z⌋₊ + 1, (div_lt_iff₀ hz).1 (mod_cast Nat.lt_floor_add_one _), by push_cast; linarith⟩
  have missed (a) (ha : a ∈ Ω) : (μ.iid (Fin M)).pr (fun g => ∀ i, ¬ works (g i) a) ≤ Real.exp (-(M * z)) := by
    rw [μ.pr_iid_forall (¬ works · a), Law.pr_not, Fintype.card_fin]
    exact (Real.one_sub_pow_le_exp_neg_mul (μ.pr_le_one _) M).trans (by have := h a ha; gcongr)
  have points : (#Ω : ℝ) ≤ Real.exp L := by
    rw [hL, Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 Fintype.card_pos)]
    exact_mod_cast (card_le_univ Ω).trans (by simp)
  obtain ⟨g, -, hg⟩ := Law.exists_not_of_pr_lt_one _ <| (Law.pr_exists_mem_le_card_mul _ Ω missed).trans_lt <|
    (mul_le_mul_of_nonneg_right points (Real.exp_pos _).le).trans_lt (by rw [← Real.exp_add, Real.exp_lt_one_iff]; linarith)
  exact ⟨M, g, upper, by simpa using hg⟩

/-- The argument for both parts of Lemma 6.3. A random `g` moves points by `move g` and polynomials by `subst g`. -/
theorem mul_finrank_le_of_moves [FiniteDimensional K W] (hV : V ≤ W) (codim : finrank K W ≤ finrank K V + s)
    {Γ : Type} (μ : Law Γ) (move : Γ → (Fin T → K) → Fin T → K)
    (subst : Γ → MvPolynomial (Fin T) K →ₐ[K] MvPolynomial (Fin T) K) (stable : ∀ g, ∀ Ψ ∈ W, subst g Ψ ∈ W)
    (together : ∀ g Ψ a, (subst g Ψ).VanishesToOrder (move g a) j → Ψ.VanishesToOrder a j)
    (Ω : Finset (Fin T → K)) (rigid : ∀ Ψ ∈ W, (∀ a ∈ Ω, Ψ.VanishesToOrder a j) → Ψ = 0)
    (hz : z ≤ 1) (hits : ∀ a ∈ Ω, z ≤ μ.pr (move · a ∈ commonZeros j V)) :
    z * finrank K W ≤ (T * Real.log (Fintype.card K) + 1) * s := by
  obtain z0 | z0 := le_or_gt z 0
  · exact (mul_nonpos_of_nonpos_of_nonneg z0 (Nat.cast_nonneg _)).trans (by positivity)
  obtain ⟨M, g, few, cover⟩ := exists_cover μ Ω (move · · ∈ commonZeros j V) z0 hits
  -- A polynomial is determined by its `M` moved copies modulo `V`.
  let copies : W →ₗ[K] Fin M → W.map V.mkQ := LinearMap.pi fun i =>
    (V.mkQ ∘ₗ (subst (g i)).toLinearMap).restrict fun Ψ hΨ => Submodule.mem_map_of_mem (stable (g i) Ψ hΨ)
  have determined : Function.Injective copies := (injective_iff_map_eq_zero copies).2 fun Ψ h =>
    Subtype.ext <| rigid Ψ Ψ.2 fun a ha =>
      let ⟨i, hi⟩ := cover a ha
      together (g i) _ _ (hi _ ((Submodule.Quotient.mk_eq_zero V).1 (congrArg Subtype.val (congrFun h i))))
  have quotient := W.finrank_map_add_finrank_inf_ker V.mkQ
  rw [Submodule.ker_mkQ, inf_eq_right.2 hV] at quotient
  have dim : finrank K W ≤ M * s := (LinearMap.finrank_le_finrank_of_injective determined).trans <| by
    rw [Module.finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_left M (by omega)
  calc z * finrank K W ≤ z * M * s := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mod_cast dim) z0.le
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) s.cast_nonneg

/-- **Lemma 6.3(a).** The moves are the translations. -/
theorem few_common_zeros (hτ : τ < Fintype.card K * j) (hV : V ≤ polys K T τ)
    (codim : finrank K (polys K T τ) ≤ finrank K V + s) :
    density (commonZeros j V) ≤ (T * Real.log (Fintype.card K) + 1) * s / finrank K (polys K T τ) := by
  rw [le_div_iff₀ (Nat.cast_pos.2 (finrank_polys (K := K) ▸ Nat.choose_pos (T.le_add_right τ)))]
  exact mul_finrank_le_of_moves hV codim (unif (Fin T → K)) (fun g a => a + g) (fun g => taylor (-g))
    (fun g Ψ hΨ => by simpa [mem_restrictTotalDegree] using hΨ)
    (fun g Ψ a h => by simpa [VanishesToOrder, taylor_taylor] using h)
    univ (fun Ψ hΨ h => eq_zero_of_vanishes_everywhere (((mem_restrictTotalDegree ..).1 hΨ).trans_lt hτ) (by simpa using h))
    (Law.pr_le_one _ _) fun a _ => (pr_unif_comp (law_add_left a) _).ge

/-- A random invertible linear map takes a nonzero point to a uniform nonzero point. -/
theorem density_le_pr_linearEquiv [Finite ((Fin T → K) ≃ₗ[K] Fin T → K)] (Z : Set (Fin T → K)) {a : Fin T → K}
    (ha : a ≠ 0) : density Z ≤ (unif ((Fin T → K) ≃ₗ[K] Fin T → K)).pr (· a ∈ Z) + 1 / Fintype.card K ^ T := by
  classical
  let μ := unif ((Fin T → K) ≃ₗ[K] Fin T → K)
  have independent {a : Fin T → K} (ha : a ≠ 0) : LinearIndependent K fun _ : Unit => a := linearIndependent_unique_iff.2 ha
  have transitive (b) (hb : b ≠ 0) : μ.pr (· b ∈ Z) = μ.pr (· a ∈ Z) := by
    obtain ⟨E, hE⟩ := (independent ha).exists_linearEquiv_apply_eq (independent hb)
    exact hE () ▸ pr_unif_comp (law_mul_right E) (· a ∈ Z)
  have average : density Z = (unif (Fin T → K)).ex fun b => μ.pr (· b ∈ Z) := by
    rw [← Law.pr_prod' μ _ fun p => p.1 p.2 ∈ Z, Law.pr_prod, ← μ.ex_const (density Z)]
    exact μ.ex_congr fun g => (pr_unif_equiv g.toEquiv _).symm
  rw [average]
  simpa [pr_unif_eq] using (unif (Fin T → K)).ex_le_add_pr (bad := (· = 0)) (μ.pr_nonneg _) (fun _ => μ.pr_le_one _)
    fun b hb => (transitive b hb).le

/-- **Lemma 6.3(b).** For homogeneous polynomials the moves are the invertible linear maps. -/
theorem few_common_zeros_forms (hT : 0 < T) (hτ : τ < Fintype.card K * j) (hj : j ≤ τ) (hV : V ≤ forms K T τ)
    (codim : finrank K (forms K T τ) ≤ finrank K V + s) : density (commonZeros j V) ≤
      1 / Fintype.card K ^ T + (T * Real.log (Fintype.card K) + 1) * s / finrank K (forms K T τ) := by
  classical
  have : Finite ((Fin T → K) ≃ₗ[K] Fin T → K) := .of_injective _ DFunLike.coe_injective
  have pos : 0 < finrank K (forms K T τ) :=
    Nat.pos_of_mul_pos_left (finrank_forms (K := K) hT ▸ Nat.mul_pos (Nat.choose_pos (T.le_add_right τ)) hT)
  let linear (M : Matrix (Fin T) (Fin T) K) (t) : MvPolynomial (Fin T) K := ∑ u, C (M t u) * X u
  have compose (M M') (t) : bind₁ (linear M') (linear M t) = linear (M * M') t := by
    simp only [linear, map_sum, map_mul, bind₁_C_right, bind₁_X_right, Matrix.mul_apply, mul_sum, sum_mul, mul_assoc]
    exact sum_comm
  rw [← sub_le_iff_le_add', le_div_iff₀ (Nat.cast_pos.2 pos)]
  refine mul_finrank_le_of_moves hV codim (unif ((Fin T → K) ≃ₗ[K] Fin T → K)) (fun g a => g a)
    (fun g => bind₁ (linear (LinearMap.toMatrix' g.symm.toLinearMap))) (fun g Ψ hΨ => ?stable) (fun g Ψ a h => ?together)
    {a | a ≠ 0} (fun Ψ hΨ h => ?rigid) ((sub_le_self _ (by simp)).trans (Law.pr_le_one _ _))
    fun a ha => sub_le_iff_le_add.2 (density_le_pr_linearEquiv _ (mem_filter.1 ha).2)
  case stable =>
    simpa using IsHomogeneous.bind₁ hΨ fun t => IsHomogeneous.sum univ _ 1 fun u _ => (isHomogeneous_X K u).C_mul _
  case together =>
    have back := vanishesToOrder_bind₁ (q := linear (LinearMap.toMatrix' g.toLinearMap)) (a := a) <| by
      convert h using 1
      exact Eq.trans (_root_.funext fun t => by simp [linear, Matrix.mulVec, dotProduct])
        (LinearMap.toMatrix'_mulVec g.toLinearMap a)
    simp only [bind₁_bind₁, compose, ← LinearMap.toMatrix'_comp] at back
    simpa [linear, Matrix.one_apply] using back
  case rigid =>
    have ⟨degree, origin⟩ := Submodule.mem_inf.1 (forms_eq (K := K) ▸ hΨ)
    refine eq_zero_of_vanishes_everywhere (((mem_restrictTotalDegree ..).1 degree).trans_lt hτ) fun a => ?_
    by_cases a0 : a = 0
    · exact (mem_vanishing.1 origin a (mem_singleton.2 a0)).mono hj
    · exact h a (by simpa)

/-! ## The common zeros after interpolation -/

/-- The members of `W` that vanish to order `m` at any `n` given points have at most a fraction `z n` of all points as common
zeros of order `j`. This is all that a test needs in order to reject uniform input. -/
def FewZeros (W : Submodule K (MvPolynomial (Fin T) K)) (m j : ℕ) (z : ℝ) : Prop :=
  ∀ (S : Finset (Fin T → K)) (n : ℝ), 1 ≤ n → #S ≤ n → density (commonZeros j (W ⊓ vanishing m S)) ≤ z * n

theorem FewZeros.mono {m : ℕ} {z' : ℝ} (h : FewZeros W m j z) (le : z ≤ z') : FewZeros W m j z' := fun S n one hS =>
  (h S n one hS).trans (mul_le_mul_of_nonneg_right le (by linarith))

theorem FewZeros.nonneg {m : ℕ} (h : FewZeros W m j z) : 0 ≤ z :=
  mul_one z ▸ (Law.pr_nonneg _ _).trans (h ∅ 1 le_rfl (by simp))

/-- By Lemma 6.3, `z` is one point's share of the dimension, times `T ln q + 1`. -/
theorem fewZeros_polys (m : ℕ) (hτ : τ < Fintype.card K * j) : FewZeros (polys K T τ) m j
    ((T * Real.log (Fintype.card K) + 1) * ((T + (m - 1)).choose T / (T + τ).choose T)) := fun S n _ hS => by
  refine (few_common_zeros hτ inf_le_left (finrank_le_inf_vanishing _ m S)).trans <| le_of_eq_of_le ?_ <|
    mul_le_mul_of_nonneg_left hS (by positivity)
  rw [finrank_polys]
  push_cast
  ring

/-- For the multiplicity `T`, that share is at most `(2 T / (T + τ)) ^ T`. -/
theorem share_le {γ : ℝ} (pos : 0 < T) (hτ : T ≤ τ) (hγ : 2 * T ≤ γ * (T + τ)) :
    ((T + (T - 1)).choose T : ℝ) / (T + τ).choose T ≤ γ ^ T :=
  calc ((T + (T - 1)).choose T : ℝ) / (T + τ).choose T ≤ (T + T).choose T / (T + τ).choose T :=
        div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.choose_le_choose T (by omega))) (Nat.cast_nonneg _)
    _ ≤ ((T + T : ℕ) / (T + τ : ℕ) : ℝ) ^ T := Nat.choose_div_choose_le_pow (Nat.add_le_add_left hτ T) T
    _ ≤ γ ^ T := pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (Nat.cast_pos.2 (by omega))).2 (by push_cast; linarith)) T

/-- Estimate (iii) of Section 8. At least a third of the monomials have the top degree, if that is at most `2 T`. -/
theorem fewZeros_forms {γ : ℝ} (pos : 0 < T) (hT : T ≤ τ) (hT' : τ ≤ 2 * T) (hτ : τ < Fintype.card K * j) (hj : j ≤ τ)
    (hγ : 2 * T ≤ γ * (T + τ)) (half : 1 / 2 ≤ γ) :
    FewZeros (forms K T τ) T j (4 * (T * Real.log (Fintype.card K) + 1) * γ ^ T) := fun S n one hS => by
  have bound := few_common_zeros_forms pos hτ hj inf_le_left (finrank_le_inf_vanishing (forms K T τ) T S)
  have log : 1 ≤ T * Real.log (Fintype.card K) + 1 := le_add_of_nonneg_left (by positivity)
  generalize T * Real.log (Fintype.card K) + 1 = L at *
  have power : 0 ≤ γ ^ T := pow_nonneg (by linarith) T
  have origin : 1 / (Fintype.card K : ℝ) ^ T ≤ γ ^ T := one_div_pow (Fintype.card K : ℝ) T ▸
    pow_le_pow_left₀ (by simp) ((one_div_le_one_div_of_le two_pos (mod_cast Fintype.one_lt_card)).trans half) T
  have all : (0 : ℝ) < (T + τ).choose T := Nat.cast_pos.2 (Nat.choose_pos (T.le_add_right τ))
  have third : ((T + τ).choose T : ℝ) ≤ 3 * finrank K (forms K T τ) := by
    have := Nat.mul_le_mul_right (finrank K (forms K T τ)) hT'
    exact_mod_cast Nat.le_of_mul_le_mul_right (by linarith [finrank_forms (K := K) (τ := τ) pos]) pos
  have share : ((T + (T - 1)).choose T : ℝ) / finrank K (forms K T τ) ≤ 3 * γ ^ T := by
    rw [div_le_iff₀ (by linarith)]
    linarith [(div_le_iff₀ all).1 (share_le pos hT hγ), mul_le_mul_of_nonneg_left third power]
  have rest := mul_le_mul_of_nonneg_left (mul_le_mul share hS (Nat.cast_nonneg _) (by linarith)) (zero_le_one.trans log)
  rw [Nat.cast_mul, mul_div_assoc, mul_div_right_comm] at bound
  linarith [le_mul_of_one_le_left power (one_le_mul_of_one_le_of_one_le log one)]

end PermutedCodes
