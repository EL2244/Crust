import SumsOfProducts.NormalForm
import SumsOfProducts.Blocks
import SumsOfProducts.NC1
import SumsOfProducts.Parameters
import SumsOfProducts.Products
import Shared.Complexity.Boolean.Spira

/-!
# The theorem from its two steps (Section 6)

A shallow function is layered (`shallow_is_layered`). A layered function is a sum of `2 ^ K ^ 2` products with one
factor for each of `K` small views (`normal_form`). Each of these products is a short sum of products for
polylogarithmically many blocks (`from_views_to_blocks`).
-/

noncomputable section

namespace SumsOfProducts

open Filter

theorem IsSumOfProducts.sum {X ι : Type} [Fintype ι] {T k l : ℕ} {Λ : ℝ} {g : ι → BoolFun X}
    (h : ∀ i, IsSumOfProducts T l (g i)) (few : Fintype.card ι ≤ 2 ^ k) (total : (k + l : ℕ) ≤ Λ) :
    IsSumOfProducts T Λ (∑ i, g i) := fun B disjoint => by
  refine isSumOnBlocks_of_mem_two_pow (sumsOf_mono ?_ le_rfl (sum_mem_sumsOf_mul fun i _ => (h i B disjoint).mem)) total
  rw [pow_add]
  exact Nat.mul_le_mul few (Nat.floor_le_of_le (by simp))

/-- Proposition 6.4 wants views that are not empty, so an empty one is given a parity that is always zero. -/
theorem exists_nonempty_views {X : Type} {K σ : ℕ} (V : Fin K → (X → 𝔽₂) →ₗ[𝔽₂] (Fin σ → 𝔽₂)) :
    ∃ (σ' : ℕ) (V' : Fin K → (X → 𝔽₂) →ₗ[𝔽₂] (Fin σ' → 𝔽₂)) (read : (Fin σ' → 𝔽₂) → Fin σ → 𝔽₂),
      1 ≤ σ' ∧ (σ' = σ ∨ σ' = 1) ∧ ∀ a x, read (V' a x) = V a x := by
  obtain rfl | pos := σ.eq_zero_or_pos
  exacts [⟨1, 0, 0, le_rfl, .inr rfl, fun _ _ => Subsingleton.elim _ _⟩, ⟨σ, V, id, pos, .inl rfl, fun _ _ => rfl⟩]

/-- The two steps, joined. -/
theorem layered_functions_are_short_sums : LayeredFunctionsAreShortSums := by
  intro r A
  -- With `K = ⌊n ^ (1 / 10)⌋` we have `n ≤ K ^ 11`, so all sizes are powers of `K`.
  obtain ⟨e, he, firstStep⟩ := normal_form r (11 * A + 11)
  obtain ⟨C, hC, secondStep⟩ := from_views_to_blocks
  obtain ⟨c, ε, ε_pos, parameters⟩ := exists_parameters hC he secondStep
  refine ⟨c, ε, ε_pos, ?_⟩
  filter_upwards [parameters, eventually_tenthRoot (firstStep.and (eventually_gt_atTop 0))]
  rintro n parameters ⟨⟨firstStep, K_pos⟩, lower, upper⟩ T many f layered
  have K_le : tenthRoot n ≤ n := (Nat.le_self_pow (by omega) _).trans lower
  -- The first step, with an empty second input: `f` is a sum of `2 ^ K ^ 2` products of functions of views.
  obtain ⟨σ, V, small, firstStep⟩ := firstStep n K_le (upper.trans (Nat.pow_le_pow_right K_pos (by omega)))
  obtain ⟨χ, -, form⟩ := firstStep 0 (Nat.zero_le _) _ (IsLayered.atScale layered upper K_pos)
  obtain ⟨σ', V', read, σ_pos, length, reads⟩ := exists_nonempty_views V
  obtain ⟨ℓ, m, h, secondStep, hm, hh, fewLeaves, shortDigests, enoughLeaves, fewBlocks, total⟩ := parameters σ' <| by
    obtain rfl | rfl := length
    exacts [small, by simpa using K_le.trans (Nat.le_self_pow (by omega) n)]
  have normalForm : f = ∑ μ, fun x => ∏ a, χ μ a (Sum.elim (read (V' a x)) Fin.elim0) := funext fun x => by
    simp only [Finset.sum_apply, reads]
    exact (form x Fin.elim0).1
  -- The second step, for each of these products.
  rw [normalForm]
  exact .sum (fun μ => secondStep m h σ' _ T _ hm hh σ_pos fewLeaves shortDigests enoughLeaves
    (Nat.cast_le.1 (fewBlocks.trans many)) le_rfl (Fin n) V' fun a v => χ μ a (Sum.elim (read v) Fin.elim0))
    (by simp) total

theorem shallow_functions_are_layered : ShallowFunctionsAreLayered := fun d =>
  (shallow_is_layered d).elim fun r layered => ⟨r, r, layered⟩

/-- **Theorem 1.3.** -/
theorem shallow_functions_are_short_sums : ShallowFunctionsAreShortSums := by
  intro d
  obtain ⟨r, A, layered⟩ := shallow_functions_are_layered d
  obtain ⟨c, ε, ε_pos, short⟩ := layered_functions_are_short_sums r A
  refine ⟨c, ε, ε_pos, ?_⟩
  filter_upwards [layered, short] with n layered short T many f shallow
  exact short T many f (layered f shallow)

theorem shallow_circuits_are_short_sums : ShallowCircuitsAreShortSums := by
  intro d
  obtain ⟨c, ε, ε_pos, short⟩ := shallow_functions_are_short_sums d
  refine ⟨c, ε, ε_pos, ?_⟩
  filter_upwards [short] with n short T many f D shallow ⟨_, circuit⟩
  exact short T many _ (hasDepth_of_mem (onBits_mem_ofDepth circuit) shallow)

/-- By Spira's theorem, a formula of polynomial size is shallow. -/
theorem small_formulas_are_short_sums : SmallFormulasAreShortSums := by
  intro a
  obtain ⟨c, ε, ε_pos, short⟩ := shallow_circuits_are_short_sums (8 * a + 1 : ℕ)
  refine ⟨c, ε, ε_pos, ?_⟩
  filter_upwards [short, eventually_ge_atTop 2] with n short large T many F small
  have formula : Complexity.InFormula F.eval (2 ^ ((Nat.log 2 n + 1) * a)) F.depth :=
    ⟨F, small.trans (pow_mul 2 _ a ▸ Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self Nat.one_lt_two n).le a), le_rfl, rfl⟩
  refine short T many _ _ ?_ ⟨_, formula.balance.inSizeDepth⟩
  have log_pos := Nat.log_pos Nat.one_lt_two large
  have depth : 4 * ((Nat.log 2 n + 1) * a) + 1 ≤ (8 * a + 1) * Nat.log 2 n := by
    nlinarith [Nat.mul_le_mul_left a log_pos]
  refine (Nat.cast_le.2 depth).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Real.natLog_two_le_logb n) (Nat.cast_nonneg _)

theorem nc1_has_short_sums : NC1HasShortSums := by
  rintro L ⟨d, circuits⟩
  obtain ⟨c, ε, ε_pos, short⟩ := shallow_functions_are_short_sums d
  refine ⟨c, ε, ε_pos, ?_⟩
  filter_upwards [circuits, short] with n circuit short T many
  refine short T many _ (hasDepth_of_mem (onBits_mem_ofDepth circuit) ?_)
  rw [pow_one, Nat.cast_mul, Nat.log2_eq_log_two]
  exact mul_le_mul_of_nonneg_left (Real.natLog_two_le_logb n) d.cast_nonneg

theorem small_views_suffice : SmallViewsSuffice := by
  intro d
  obtain ⟨r, layered⟩ := shallow_is_layered d
  obtain ⟨e, he, firstStep⟩ := exists_protocol r (11 * r + 11)
  refine ⟨1 / (e * 11 : ℕ), one_div_pos.2 (Nat.cast_pos.2 (by omega)), ?_⟩
  filter_upwards [layered, eventually_tenthRoot (firstStep.and (eventually_gt_atTop 0))]
  rintro n layered ⟨⟨firstStep, K_pos⟩, lower, upper⟩
  have K_le : tenthRoot n ≤ n := (Nat.le_self_pow (by omega) _).trans lower
  obtain ⟨σ, V, small, firstStep⟩ := firstStep n K_le (upper.trans (Nat.pow_le_pow_right K_pos (by omega)))
  refine ⟨_, σ, V, Nat.floor_le (Real.rpow_nonneg n.cast_nonneg _), le_rpow_one_sub small upper (by omega) (by omega),
    fun f shallow => ?_⟩
  obtain ⟨π, cost, correct, -⟩ := firstStep 0 (Nat.zero_le _) _ ((layered f shallow).atScale upper K_pos)
  have bits : (tenthRoot n ^ 2 : ℕ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using
      (le_rpow_div_iff (k := tenthRoot n ^ 2) (n := n) (a := 1) (b := 5) (by omega)).2 (by rwa [← pow_mul, pow_one])
  exact ⟨π.comap (Sum.elim · Fin.elim0), (Nat.cast_le.2 ((π.cost_comap _).trans_le cost)).trans bits,
    fun x => (π.run_comap _ _).trans (correct x Fin.elim0)⟩

end SumsOfProducts
