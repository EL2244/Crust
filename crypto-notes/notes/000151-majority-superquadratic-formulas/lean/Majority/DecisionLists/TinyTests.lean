import Majority.SmallFormulas
import Majority.DecisionLists.IndexFunction
import Shared.Probability.Fourier.Noise

/-!
# Few tiny tests survive a restriction

Lemma 12.2. Take a list of tests whose total size is small for the rate p, and give the tests random outputs. If many
tests are live, then some test is first to fire on a small set only, and the indicator of that set has high degree.
Changing the output of that test shows that the decision list has high degree too, for half of all outputs.

But the decision list is a small formula. It keeps degree 3 or more with probability O(γ³), by Section 11. It keeps
degree 1 or 2 with probability O(p I), and its total influence I is small because each single test is tiny.

A longer list is cut into such short ones.
-/

namespace Majority
open Finset SmallFormulas

variable {ι α : Type} [Fintype ι] [DecidableEq ι] {p γ : ℝ}

namespace TinyTests

/-- 4 to the power of the degree, except that it is 0 for a constant function. -/
private noncomputable def degreeCost (g : BoolFn ι) : ℝ := if 1 ≤ degree g then 4 ^ degree g else 0

omit [DecidableEq ι] in
private theorem degreeCost_nonneg (g : BoolFn ι) : 0 ≤ degreeCost g := by unfold degreeCost; split_ifs <;> positivity

/-- **Lemma 11.2(b),** with this weight. Degrees 1 and 2 show in the total influence, and higher degrees are rare. -/
private theorem ex_degreeCost_le (h0 : 0 ≤ p) (h1 : p ≤ 1) (hγ : 0 ≤ γ) (hγ' : C₁ * γ ≤ 1) {g : BoolFn ι}
    (small : p ^ 2 * L g ≤ γ ^ 2) :
    ((ℛ ι p).ex fun ρ => degreeCost (g ↾ ρ)) ≤ 64 * (p * totalInfluence g) + 2 * (C₁ * γ) ^ 3 := by
  have influence {h : BoolFn ι} (pos : 1 ≤ degree h) : 1 ≤ 4 ^ degree h * (totalInfluence h / 4) := by
    obtain ⟨S, card, large⟩ := exists_large_coeff pos
    refine large.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc _ ≤ #S * Cube.coeff (toReal h) S ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast card ▸ pos)
      _ ≤ ∑ i, Cube.influence (toReal h) i := Cube.sum_influence (toReal h) ▸
          single_le_sum (f := fun S => #S * Cube.coeff (toReal h) S ^ 2) (fun _ _ => by positivity) (mem_univ S)
      _ = _ := by
          simp only [totalInfluence, sensitivity_eq_sum, Law.ex_sum, sum_div, ← Law.ex_div_const]
          refine sum_congr rfl fun i _ => Law.ex_congr _ fun x => ?_
          cases hx : h x <;> cases hy : h (flipAt i x) <;> norm_num [toReal, hx, hy]
  have split (h : BoolFn ι) : degreeCost h ≤ 64 * totalInfluence h + if 3 ≤ degree h then (256 ^ 4) ^ degree h else 0 := by
    have nonneg := totalInfluence_nonneg h
    unfold degreeCost
    split_ifs with pos high
    · exact le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    · have : (4 : ℝ) ^ degree h ≤ 4 ^ 2 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [influence pos, mul_le_mul_of_nonneg_right this nonneg]
    all_goals positivity
  refine (Law.ex_mono _ fun ρ => split _).trans ?_
  rw [Law.ex_add, Law.ex_const_mul, ex_totalInfluence_restrict h0 h1]
  exact add_le_add le_rfl (ex_pow_degree_le h0 h1 hγ hγ' small 3)

/-- If `σ` takes many values, then a random Boolean function of `σ` is likely to have high degree. -/
private theorem card_image_le {β : Type} [Fintype β] [DecidableEq β] {σ : (ι → Bool) → β} {x y : ι → Bool} (ne : σ x ≠ σ y) :
    (#(univ.image σ) : ℝ) ≤ 2 * (unif (β → Bool)).ex fun c => degreeCost fun x => c (σ x) := by
  obtain ⟨j, -, highest⟩ := exists_max_image univ (fun j => degree fun x => σ x = j) ⟨σ x, mem_univ _⟩
  generalize hd : (degree fun x => σ x = j) = d at highest
  have pos : 1 ≤ d := (Nat.pos_of_ne_zero fun h => by simpa [ne.symm] using degree_eq_zero_iff.1 h x y).trans_le
    (highest (σ x) (mem_univ _))
  -- Each value is taken on a fraction at least 2^(-d) of the cube.
  have few : (#(univ.image σ) : ℝ) ≤ 4 ^ d :=
    calc _ = ∑ _k ∈ univ.image σ, (1 : ℝ) := by simp
      _ ≤ ∑ k ∈ univ.image σ, 4 ^ d * ((unif (ι → Bool)).map σ).mass k := sum_le_sum fun k hk => by
          obtain ⟨z, -, hz⟩ := mem_image.1 hk
          have := one_le_mul_pr (g := fun x => σ x = k) (decide_eq_true hz)
          simp only [decide_eq_true_eq] at this
          refine this.trans (mul_le_mul_of_nonneg_right ?_ (Law.pr_nonneg _ _))
          exact (pow_le_pow_right₀ one_le_two (highest k (mem_univ k))).trans (by gcongr; norm_num)
      _ ≤ _ := by rw [← mul_sum, ← Law.pr_mem]; exact mul_le_of_le_one_right (by positivity) (Law.pr_le_one _ _)
  -- Two choices of outputs that differ only at j cannot both give a degree below d.
  have pair (c : β → Bool) : 4 ^ d ≤ (degreeCost fun x => c (σ x)) + degreeCost fun x => flipAt j c (σ x) := by
    have cost {g : BoolFn ι} (le : d ≤ degree g) : 4 ^ d ≤ degreeCost g :=
      (pow_le_pow_right₀ (by norm_num) le).trans (ite_eq_left (pos.trans le)).ge
    have le : d ≤ max (degree fun x => c (σ x)) (degree fun x => flipAt j c (σ x)) := by
      refine hd ▸ degree_le_iff.2 (((((degreeLE_degree _).mono (le_max_left _ _)).sub
        ((degreeLE_degree _).mono (le_max_right _ _))).const_mul (if c j then 1 else -1)).congr fun x => ?_)
      by_cases e : σ x = j <;> cases h : c j <;> simp [toReal, e, h]
    obtain h | h := le_max_iff.1 le
    exacts [le_add_of_le_of_nonneg (cost h) (degreeCost_nonneg _), le_add_of_nonneg_of_le (degreeCost_nonneg _) (cost h)]
  have mean := (unif (β → Bool)).const_le_ex pair
  rw [Law.ex_add, ex_flipAt j fun c => degreeCost fun x => c (σ x)] at mean
  linarith

variable {t : α → BoolFn ι} {l : List α}

/-- A short list of tiny tests has little influence, whatever its outputs. -/
private theorem mul_totalInfluence_le (hγ : 0 ≤ γ) (tiny : ∀ a ∈ l, p ^ 2 * L (t a) ≤ γ ^ 10)
    (short : ∑ₗ a ∈ l, p ^ 2 * L (t a) ≤ 2 * γ ^ 2) (c : Fin (l.length + 1) → Bool) :
    p * (totalInfluence fun x => c (index t l x)) ≤ 3 * C₁ * γ ^ 3 := by
  have C0 := C₁_pos
  refine le_of_pow_le_pow_left₀ four_ne_zero (by positivity) ?_
  calc _ ≤ p ^ 4 * (2 ^ 4 * ∑ₗ a ∈ l, 2 * C₁ ^ 4 * L (t a) ^ 2) := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left ((totalInfluence_comp_index_le l c).trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (List.sum_le_sum fun a _ => ex_sensitivity_pow_four_le (t a)) (by norm_num)
    _ ≤ 32 * C₁ ^ 4 * γ ^ 10 * ∑ₗ a ∈ l, p ^ 2 * L (t a) := by
        simp only [← List.sum_map_mul_left]
        refine List.sum_le_sum fun a ha => ?_
        linarith [mul_le_mul_of_nonneg_right (tiny a ha) (by positivity : 0 ≤ C₁ ^ 4 * p ^ 2 * L (t a))]
    _ ≤ 32 * C₁ ^ 4 * γ ^ 10 * (2 * γ ^ 2) := by gcongr
    _ ≤ _ := by linarith [(by positivity : 0 ≤ C₁ ^ 4 * γ ^ 12)]

/-- **Lemma 12.2,** for tests of size at most γ¹⁰ / p² and total size at most 2 γ² / p². -/
theorem ex_live_le_of_short (h0 : 0 ≤ p) (h1 : p ≤ 1) (hγ : 0 ≤ γ) (hγ' : C₀ * γ ≤ 1) (tiny : ∀ a ∈ l, p ^ 2 * L (t a) ≤ γ ^ 10)
    (short : ∑ₗ a ∈ l, p ^ 2 * L (t a) ≤ 2 * γ ^ 2) : ((ℛ ι p).ex fun ρ => live (fun a => t a ↾ ρ) l) ≤ C₀ * γ ^ 3 := by
  have random_outputs (ρ) : (live (fun a => t a ↾ ρ) l : ℝ) ≤
      2 * (unif (Fin (l.length + 1) → Bool)).ex fun c => degreeCost ((fun x => c (index t l x)) ↾ ρ) := by
    by_cases const : ∀ x y, index (fun a => t a ↾ ρ) l x = index (fun a => t a ↾ ρ) l y
    · rw [live_eq_zero const, Nat.cast_zero]
      exact mul_nonneg zero_le_two (Law.ex_nonneg _ _ fun _ => degreeCost_nonneg _)
    · simp only [not_forall] at const
      obtain ⟨x, y, ne⟩ := const
      exact (Nat.cast_le.2 (live_le_card_image l)).trans (card_image_le ne)
  have fixed_outputs (c : Fin (l.length + 1) → Bool) :
      ((ℛ ι p).ex fun ρ => degreeCost ((fun x => c (index t l x)) ↾ ρ)) ≤ C₀ * γ ^ 3 / 2 := by
    have small : p ^ 2 * (L fun x => c (index t l x)) ≤ (2 * γ) ^ 2 := by
      rw [List.sum_map_mul_left] at short
      linarith [mul_le_mul_of_nonneg_left (L_comp_index_le (t := t) l c) (sq_nonneg p), sq_nonneg γ]
    have influence := mul_totalInfluence_le hγ tiny short c
    refine (ex_degreeCost_le h0 h1 (by positivity) ?_ small).trans ?_ <;> unfold C₀ C₁ at * <;> linarith [pow_nonneg hγ 3]
  refine (Law.ex_mono _ random_outputs).trans ?_
  rw [Law.ex_const_mul, Law.ex_comm]
  linarith [(unif _).ex_le_const fixed_outputs]

/-- **(Partition).** A list of total weight W, whose entries weigh at most m, splits into at most W / m + 1 lists of
weight at most 2m. So a bound for those lists extends to all, if `G` is subadditive. -/
private theorem le_of_short {G : List α → ℝ} {w : α → ℝ} {m B : ℝ} (m0 : 0 < m) (B0 : 0 ≤ B) (w0 : ∀ a, 0 ≤ w a)
    (append : ∀ l₁ l₂, G (l₁ ++ l₂) ≤ G l₁ + G l₂) (light : ∀ a ∈ l, w a ≤ m)
    (short : ∀ l' ⊆ l, (l'.map w).sum ≤ 2 * m → G l' ≤ B) : G l ≤ B + B / m * (l.map w).sum := by
  -- The list `first` is the part that is being filled.
  suffices ∀ rest first, first ++ rest ⊆ l → (first.map w).sum ≤ m →
      G (first ++ rest) ≤ B + B / m * ((first ++ rest).map w).sum from this l [] (List.Subset.refl l) m0.le
  intro rest
  induction rest with
  | nil =>
    exact fun first sub le => le_add_of_le_of_nonneg (short _ sub (by rw [List.append_nil]; linarith))
      (mul_nonneg (by positivity) (List.sum_nonneg (by simp [w0])))
  | cons a rest ih =>
    intro first sub le
    have le' : ((first ++ [a]).map w).sum ≤ 2 * m := by
      have := light a (sub (by simp))
      simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      linarith
    rw [List.append_cons] at sub ⊢
    obtain room | full := le_total ((first ++ [a]).map w).sum m
    · exact ih _ sub room
    · have heavy := mul_le_mul_of_nonneg_left full (div_nonneg B0 m0.le)
      have others := ih [] (List.append_subset.1 sub).2 m0.le
      rw [div_mul_cancel₀ _ m0.ne'] at heavy
      rw [List.nil_append] at others
      rw [List.map_append, List.sum_append]
      linarith [append (first ++ [a]) rest, short _ (List.append_subset.1 sub).1 le']

end TinyTests

open TinyTests in
/-- **Lemma 12.2,** for a list of any length. Few tiny tests are live after a restriction. -/
theorem ex_live_le (h0 : 0 < p) (h1 : p ≤ 1) (hγ : 0 < γ) (hγ' : C₀ * γ ≤ 1) (t : α → BoolFn ι) (l : List α)
    (tiny : ∀ a ∈ l, p ^ 2 * L (t a) ≤ γ ^ 10) :
    ((ℛ ι p).ex fun ρ => live (fun a => t a ↾ ρ) l) ≤ C₀ * (γ ^ 3 + γ * p ^ 2 * ∑ₗ a ∈ l, L (t a)) := by
  have C1 := one_le_C₀
  have γ1 : γ ≤ 1 := (le_mul_of_one_le_left hγ.le C1).trans hγ'
  refine (le_of_short (G := fun l => (ℛ ι p).ex fun ρ => live (fun a => t a ↾ ρ) l) (w := fun a => p ^ 2 * L (t a))
    (m := γ ^ 2) (B := C₀ * γ ^ 3) (by positivity) (by positivity) (fun _ => by positivity) (fun l₁ l₂ => ?_)
    (fun a ha => (tiny a ha).trans (pow_le_pow_of_le_one hγ.le γ1 (by norm_num)))
    fun l' sub => ex_live_le_of_short h0.le h1 hγ.le hγ' fun a ha => tiny a (sub ha)).trans_eq ?_
  · rw [← Law.ex_add]
    exact Law.ex_mono _ fun ρ => by exact_mod_cast live_append_le l₁ l₂
  · rw [List.sum_map_mul_left]
    field_simp

end Majority
