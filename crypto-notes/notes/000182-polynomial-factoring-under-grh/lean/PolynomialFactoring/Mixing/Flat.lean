import PolynomialFactoring.Mixing.Grain

/-!
# Projections with small entries

The linear algebra of Proposition 11.4. For an orthogonal projection with diagonal entries at most `d` and other entries
at most `e`, the sums of products of four columns are small on average, and they cannot concentrate on a matching.
-/

noncomputable section

namespace PolynomialFactoring

open Classical Finset

variable {Ω : Type} [Fintype Ω] (E : Ω → Ω → ℝ) (d e : ℝ)

/-- `E` is an orthogonal projection, with entries at most `d` on the diagonal and `e` off it. -/
structure IsFlat : Prop where
  gram : ∀ x y, ∑ i, E x i * E y i = E x y
  diagonal_le : ∀ x, E x x ≤ d
  off_le : ∀ x y, x ≠ y → |E x y| ≤ e

/-- The sum of the product of four columns. -/
def fourfold (p q : Ω × Ω) : ℝ := ∑ x, E x p.1 * E x p.2 * (E x q.1 * E x q.2)

/-- `E` without its diagonal, divided by `e`. -/
def rescaled (x y : Ω) : ℝ := if x = y then 0 else E x y / e

namespace IsFlat

variable {E d e} (h : IsFlat E d e)
include h

theorem symm (x y : Ω) : E x y = E y x := by
  rw [← h.gram, ← h.gram y x]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem sum_sq (x : Ω) : ∑ i, E x i ^ 2 = E x x := by simpa only [sq] using h.gram x x

theorem diagonal_nonneg (x : Ω) : 0 ≤ E x x := h.sum_sq x ▸ sum_nonneg fun _ _ => sq_nonneg _

theorem entry_le (x y : Ω) : |E x y| ≤ d := by
  have cauchy := sum_mul_sq_le_sq_mul_sq univ (E x) (E y)
  have pos := (h.diagonal_nonneg x).trans (h.diagonal_le x)
  rw [h.gram, h.sum_sq, h.sum_sq] at cauchy
  exact abs_le_of_sq_le_sq (cauchy.trans
    ((mul_le_mul (h.diagonal_le x) (h.diagonal_le y) (h.diagonal_nonneg y) pos).trans_eq (sq d).symm)) pos

theorem gram_pairs (a b a' b' : Ω) : ∑ i : Ω × Ω, E a i.1 * E b i.2 * (E a' i.1 * E b' i.2) = E a a' * E b b' := by
  rw [← h.gram a a', ← h.gram b b', sum_mul_sum, Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The fourfold sums are small on average. -/
theorem sum_fourfold_sq_le : ∑ p, ∑ q, fourfold E p q ^ 2 ≤ size Ω * (d ^ 4 + size Ω * e ^ 4) := by
  have total : ∑ p, ∑ q, fourfold E p q ^ 2 = ∑ x, ∑ y, E x y * E x y * (E x y * E x y) := by
    rw [← Fintype.sum_prod_type fun i : (Ω × Ω) × Ω × Ω => fourfold E i.1 i.2 ^ 2]
    simp only [sq, fourfold]
    rw [inner_sum_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [← h.gram_pairs x x y y, sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have term (x y : Ω) : E x y * E x y * (E x y * E x y) ≤ (if x = y then d ^ 4 else 0) + e ^ 4 := by
    have power {c : ℝ} (le : |E x y| ≤ c) : E x y * E x y * (E x y * E x y) ≤ c ^ 4 :=
      le_of_eq_of_le (by rw [← abs_mul_abs_self (E x y)]; ring) (pow_le_pow_left₀ (abs_nonneg _) le 4)
    split_ifs with same
    · linarith [power (h.entry_le x y), sq_nonneg (e ^ 2)]
    · linarith [power (h.off_le x y same)]
  rw [total]
  refine sum_le_size_mul fun x => (sum_le_sum fun y _ => term x y).trans ?_
  rw [sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ x)]
  exact add_le_add le_rfl (sum_le_size_mul fun _ => le_rfl)

/-- They do not concentrate on a matching: this gains the factor `d` over the Cauchy–Schwarz inequality. -/
theorem sum_matching_sq_le (p : Ω × Ω) {T : Finset (Ω × Ω)} (first : Set.InjOn Prod.fst (T : Set (Ω × Ω)))
    (second : Set.InjOn Prod.snd (T : Set (Ω × Ω))) :
    (∑ q ∈ T, fourfold E p q) ^ 2 ≤ (∑ q, fourfold E p q ^ 2) * (#T * d) := by
  have reproduce (q : Ω × Ω) : ∑ i : Ω × Ω, fourfold E p i * (E q.1 i.1 * E q.2 i.2) = fourfold E p q := by
    simp only [fourfold, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← h.gram_pairs x x q.1 q.2, mul_sum]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  have inner : ∑ q ∈ T, fourfold E p q = ∑ i : Ω × Ω, fourfold E p i * ∑ q ∈ T, E q.1 i.1 * E q.2 i.2 := by
    simp only [mul_sum]
    rw [sum_comm]
    simp only [reproduce]
  have side {π : Ω × Ω → Ω} (injective : Set.InjOn π (T : Set (Ω × Ω))) (x : Ω) : ∑ q ∈ T, E x (π q) ^ 2 ≤ d := by
    rw [← sum_image (f := fun i => E x i ^ 2) injective]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _).trans
      ((h.sum_sq x).trans_le (h.diagonal_le x))
  rw [inner]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  simp only [sq]
  rw [inner_sum_sum]
  simp only [h.gram_pairs]
  refine sum_le_card_mul fun q _ => ?_
  have both : ∑ q' ∈ T, (E q.1 q'.1 * E q.2 q'.2 + E q.1 q'.1 * E q.2 q'.2) ≤
      ∑ q' ∈ T, (E q.1 q'.1 ^ 2 + E q.2 q'.2 ^ 2) :=
    sum_le_sum fun q' _ => by linarith [sq_nonneg (E q.1 q'.1 - E q.2 q'.2)]
  simp only [sum_add_distrib] at both
  linarith [side first q.1, side second q.2]

/-- The entries off the diagonal carry most of the weight of a row. -/
theorem diagonal_le_off {o : Ω} (attained : E o o = d) (half : d ≤ 1 / 2) : d ≤ 2 * size Ω * e ^ 2 := by
  have term (y : Ω) : E o y ^ 2 - (if o = y then d ^ 2 else 0) ≤ e ^ 2 := by
    split_ifs with same
    · rw [← same, attained, sub_self]
      exact sq_nonneg e
    · rw [sub_zero, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h.off_le o y same) 2
  have row := sum_le_size_mul term
  rw [sum_sub_distrib, h.sum_sq, attained, sum_ite_eq, ite_eq_left (mem_univ o)] at row
  linarith [mul_le_mul_of_nonneg_left half ((h.diagonal_nonneg o).trans_eq attained)]

variable (pos : 0 < e)
include pos

/-- The rescaled matrix has norm at most `2 / e`. -/
theorem norm_rescaled_le (one : d ≤ 1) {f : Ω → ℝ} (bounded : ∀ x, |f x| ≤ 1) :
    (∑ u, (∑ x, f x * rescaled E e x u) ^ 2) * e ^ 2 ≤ size Ω * 4 := by
  let F (u : Ω) : ℝ := ∑ x, f x * E x u
  have column (u : Ω) : (∑ x, f x * rescaled E e x u) * e = F u - f u * E u u := by
    have (x : Ω) : f x * rescaled E e x u * e = f x * E x u - if x = u then f x * E x u else 0 := by
      unfold rescaled
      split_ifs
      · ring
      · rw [mul_assoc, div_mul_cancel₀ _ pos.ne', sub_zero]
    simp only [sum_mul, this, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, F]
  have projection : ∑ u, (F u * F u - f u * F u) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]
    refine (inner_sum_sum univ univ univ (fun x u => f x * E x u) fun x u => f x * E x u).trans
      (sum_congr rfl fun x _ => ?_)
    refine Eq.trans (sum_congr rfl fun y _ => ?_) (mul_sum univ (fun y => f y * E y x) (f x)).symm
    rw [← h.gram y x, mul_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have term (u : Ω) : (∑ x, f x * rescaled E e x u) ^ 2 * e ^ 2 - 4 * (F u * F u - f u * F u) ≤ 4 := by
    rw [← mul_pow, column]
    generalize F u = t
    linarith [(sq_le_one_iff_abs_le_one _).2 (bounded u), sq_nonneg (t + f u * E u u), sq_nonneg (t - f u),
      (sq_le_one_iff_abs_le_one _).2 (abs_mul_le_one (bounded u) ((h.entry_le u u).trans one))]
  have := sum_le_size_mul term
  rwa [sum_sub_distrib, ← mul_sum, projection, mul_zero, sub_zero, ← sum_mul] at this

/-- Removing the diagonal changes only four terms of a fourfold sum. -/
theorem fourfold_rescaled_le {p q : Ω × Ω} (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) :
    |fourfold (rescaled E e) p q| * e ^ 4 ≤ |fourfold E p q| + 4 * (d * e * (d * e)) := by
  have nonneg : 0 ≤ d := (h.diagonal_nonneg p.1).trans (h.diagonal_le p.1)
  have two (x : Ω) {u v : Ω} (ne : u ≠ v) : |E x u * E x v| ≤ d * e := by
    rw [abs_mul]
    by_cases same : x = v
    · rw [mul_comm]
      exact mul_le_mul (h.entry_le _ _) (h.off_le _ _ (same ▸ ne.symm)) (abs_nonneg _) nonneg
    · exact mul_le_mul (h.entry_le _ _) (h.off_le _ _ same) (abs_nonneg _) nonneg
  obtain ⟨S, few, mem⟩ : ∃ S : Finset Ω, #S ≤ 4 ∧ ∀ x, x ∈ S ↔ x = p.1 ∨ x = p.2 ∨ x = q.1 ∨ x = q.2 :=
    ⟨[p.1, p.2, q.1, q.2].toFinset, List.toFinset_card_le _, by simp⟩
  have term (x : Ω) : rescaled E e x p.1 * rescaled E e x p.2 * (rescaled E e x q.1 * rescaled E e x q.2) * e ^ 4 =
      E x p.1 * E x p.2 * (E x q.1 * E x q.2) + if x ∈ S then -(E x p.1 * E x p.2 * (E x q.1 * E x q.2)) else 0 := by
    split_ifs with among <;> rw [mem] at among
    · rcases among with rfl | rfl | rfl | rfl <;> simp [rescaled]
    · simp only [not_or] at among
      simp only [rescaled, among, ite_false, add_zero]
      field_simp
  rw [← abs_of_pos (pow_pos pos 4), ← abs_mul, fourfold, sum_mul]
  simp only [term, sum_add_distrib, sum_ite_mem, univ_inter]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans
    ((sum_le_card_mul (c := d * e * (d * e)) fun x _ => ?_).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast few) (mul_self_nonneg _)))))
  rw [abs_neg, abs_mul]
  exact mul_le_mul (two x hp) (two x hq) (abs_nonneg _) (mul_nonneg nonneg pos.le)

end IsFlat

end PolynomialFactoring
