import FunctionInversion.Reduction.Blocks
import FunctionInversion.Admissible

/-!
# Points of large degree

Step 3 of Lemma 5.3. Points on more than `L ^ 3` runs are so rare that `n / L` bits name all of them. We fix their
values and delete them from all runs.
-/

noncomputable section
namespace FunctionInversion
open Finset

/-- A count of the sets with at most `s` elements. Each has weight at least `exp (-c s)`, if every element is given the
weight `exp (-c)`. -/
theorem card_small_sets_le_exp {X : Type} [Fintype X] (F : Finset (Finset X)) {s c : ℝ} (nonneg : 0 ≤ c)
    (small : ∀ A ∈ F, #A ≤ s) : #F ≤ Real.exp (c * s + Fintype.card X * Real.exp (-c)) := by
  classical
  calc (#F : ℝ) = ∑ _A ∈ F, 1 := by simp
    _ ≤ ∑ A ∈ F, Real.exp (c * s) * Real.exp (-c) ^ #A := sum_le_sum fun A hA => by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.one_le_exp (by linarith only [mul_le_mul_of_nonneg_left (small A hA) nonneg])
    _ ≤ ∑ A : Finset X, Real.exp (c * s) * Real.exp (-c) ^ #A := sum_le_univ_sum_of_nonneg fun _ => by positivity
    _ = Real.exp (c * s) * (Real.exp (-c) + 1) ^ Fintype.card X := by
      simp only [← Fintype.sum_pow_mul_eq_add_pow, one_pow, mul_one, mul_sum]
    _ ≤ _ := by
      rw [Real.exp_add, Real.exp_nat_mul]
      gcongr
      exact Real.add_one_le_exp _

private theorem L_div_η_le [Parameters] : L / η ≤ (L : ℝ) ^ 3 := by
  have h : 1 ≤ η * L := by linarith only [η_mul_P_large, mul_le_mul_of_nonneg_left P_le_L η_pos.le]
  rw [div_le_iff₀ η_pos]
  linarith only [mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le h one_le_L) L_pos.le]

namespace ShallowSearch
variable [Parameters] (A : ShallowSearch)

/-- There are at most `2 ^ (n / L)` possibilities for the set of points of degree above `L ^ 3`. -/
theorem few_popular_sets : (#(univ.image (A.popular (L ^ 3))) : ℝ) ≤ 2 ^ (A.n / L : ℝ) := by
  have pos := L_pos
  have share : (0 : ℝ) ≤ A.n / L ^ 2 := by positivity
  have log : Real.log (L ^ 2) ≤ 480 * P := by
    rw [cast_L, Real.log_pow, Real.log_pow]
    push_cast
    linarith only [Real.log_le_self P_pos.le]
  have long : 1000 * (P : ℝ) ^ 1 ≤ L := cast_L ▸ mul_pow_le_pow (by norm_num) (by norm_num)
  refine (card_small_sets_le_exp _ (s := A.n / L ^ 2) (Real.log_nonneg (one_le_pow₀ (n := 2) one_le_L)) ?_).trans ?_
  · intro s hs
    obtain ⟨f, -, rfl⟩ := mem_image.1 hs
    exact le_of_mul_le_mul_right ((A.card_popular _ f).trans_eq (by field_simp)) (pow_pos pos 3)
  · rw [Real.rpow_def_of_pos two_pos, Real.exp_le_exp, Real.exp_neg, Real.exp_log (pow_pos pos 2)]
    calc _ ≤ 480 * P * (A.n / L ^ 2 : ℝ) + 2 * A.n * ((L : ℝ) ^ 2)⁻¹ := by gcongr; exact A.card_U_le
      _ = (480 * P + 2) * (A.n / L ^ 2 : ℝ) := by ring
      _ ≤ Real.log 2 * L * (A.n / L ^ 2) := mul_le_mul_of_nonneg_right
        (by linarith only [mul_lt_mul_of_pos_right Real.half_lt_log_two pos, long, one_le_P]) share
      _ = _ := by field_simp

/-- The extended trees, with the values of `ρ` substituted into them. -/
@[reducible] def setting (ρ : Assignment A.U A.Y) : Setting where
  U := A.U
  Y := A.Y
  tree y := (Tree.ofAlg (A.extended y)).restrict ρ
  depth y i f := by
    rcases le_total i L with h | h
    · exact Tree.first_mono _ h f
    · simp only [Tree.first_restrict, Tree.first_ofAlg (A.atMost_extended y),
        Tree.first_ofAlg ((A.atMost_extended y).mono h), Subset.refl]
  many_values := A.many_values

/-- If the deleted points are exactly those of degree above `L ^ 3`, then the set of Step 2 makes the function
admissible. -/
theorem admissible {ρ : Assignment A.U A.Y} {g : A.U → A.Y} (deleted : A.popular (L ^ 3) (ρ.extend g) = ρ.domain)
    (many : A.FindsMany (ρ.extend g)) : @Admissible _ (A.setting ρ) g := by
  let _ := A.setting ρ
  set f := ρ.extend g
  have mem_run {y : A.Y} {z : A.U} : z ∈ FunctionInversion.run y g ↔ z ∈ A.run y f ∧ z ∉ ρ.domain := mem_sdiff
  have degree_le (z : A.U) : (FunctionInversion.degree g z : ℝ) ≤ A.degree f z :=
    Nat.cast_le.2 (card_le_card (monotone_filter_right _ fun y _ h => (mem_run.1 h).1))
  -- An ordinary point is not deleted, so it keeps its value, and it stays in the runs for its block.
  have low {x : A.U} (hx : x ∈ A.ordinary f) : A.degree f x ≤ L / η := not_lt.1 (mt A.mem_popular.2 (mem_sdiff.1 hx).2)
  have free {x : A.U} (hx : x ∈ A.ordinary f) : x ∉ ρ.domain := by
    rw [← deleted, mem_popular, not_lt]
    exact (low hx).trans L_div_η_le
  have value {x : A.U} (hx : x ∈ A.ordinary f) : f x = g x := ρ.extend_of_free (free hx) g
  have reads {x z : A.U} (hx : x ∈ A.ordinary f) (hz : z ∈ A.ordinary f) (same : A.block z = A.block x) :
      z ∈ FunctionInversion.run (g x) g := mem_run.2 ⟨value hx ▸ A.mem_run (sdiff_subset hx) same, free hz⟩
  have injective : Set.InjOn g (A.ordinary f) := fun x hx z hz same =>
    A.injOn_found f (sdiff_subset hx) (sdiff_subset hz) (by rw [value hx, value hz, same])
  refine ⟨A.crowded (A.ordinary f), fun z => ?_, A.le_card_crowded many, injective.mono (A.crowded_subset _),
    fun x hx => (degree_le x).trans (low (A.crowded_subset _ hx)), fun x hx => ?_⟩
  · -- A deleted point has degree 0, and the degree of any other point was at most `L ^ 3`.
    by_cases hz : z ∈ ρ.domain
    · exact (card_eq_zero.2 (filter_eq_empty_iff.2 fun y _ h => (mem_run.1 h).2 hz)).trans_le (Nat.zero_le _)
    · rw [← deleted, mem_popular, not_lt] at hz
      exact_mod_cast (degree_le z).trans hz
  · -- The runs for the ordinary points of the block of `x` are hosts of `x`.
    obtain ⟨hx, crowd⟩ := mem_filter.1 hx
    refine crowd.trans (card_le_card_of_injOn g (fun w hw => ?_) (injective.mono (filter_subset _ _)))
    obtain ⟨hw, same⟩ := mem_filter.1 hw
    refine mem_filter.2 ⟨mem_univ _, reads hw hx same.symm, crowd.trans (card_le_card fun z hz => ?_)⟩
    obtain ⟨hz, same'⟩ := mem_filter.1 hz
    exact mem_inter.2 ⟨reads hw hz (same'.trans same.symm), reads hx hz same'⟩

/-- **Step 3.** At the cost of `n / L` bits, a function on which many points are found becomes admissible. -/
theorem exists_setting :
    ∃ ρ, Pr[f : A.U → A.Y | A.FindsMany f] ≤ 2 ^ (A.n / L : ℝ) * @admissibleDensity _ (A.setting ρ) := by
  -- Fix the set `U₀` of the points of large degree,
  obtain ⟨U₀, likely⟩ := exists_likely_value (unif (A.U → A.Y)) (E := A.FindsMany) (A.popular (L ^ 3))
    (univ_nonempty.image _) fun f _ => mem_image_of_mem _ (mem_univ f)
  -- and then the values on it.
  have fixed : Adaptive fun _ : A.U → A.Y => U₀ := fun _ _ _ => rfl
  obtain ⟨f₀, best⟩ := (Law.exists_ex_le _ _).imp fun _ =>
    (fixed.ex_piecewise fun f => 𝟙[A.popular (L ^ 3) f = U₀ ∧ A.FindsMany f]).ge.trans
  refine ⟨.of U₀ f₀, likely.trans (mul_le_mul A.few_popular_sets (best.trans ?_) (Law.pr_nonneg _ _) (by positivity))⟩
  exact Law.pr_mono _ fun g h => A.admissible (by simpa using h.1) (by simpa using h.2)

end ShallowSearch
end FunctionInversion
