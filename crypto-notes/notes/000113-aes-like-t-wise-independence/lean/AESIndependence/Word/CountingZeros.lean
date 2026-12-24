import Mathlib

/-!
# How often a weighted sum vanishes

The two keys `d` and `c` around two inversions send `y` to `((y + d)⁻¹ + c)⁻¹`. We count the keys for which a weighted
sum of the results is zero. If few weights are not zero, we clear denominators. For any number of weights, the equation
says that the point `(d, W d)` lies on a line that depends only on `d + c⁻¹`, and a graph that is not a line cannot lie
on those lines much more than half of the time.
-/

noncomputable section
namespace AESIndependence
open Finset

variable {F : Type} [Field F] [DecidableEq F]

namespace Word

/-- A sum of simple fractions that has as many zeros as poles is zero. -/
theorem eq_zero_of_many_zeros (poles : Finset F) : ∀ (zeros : Finset F) (W : F → F), #poles ≤ #zeros →
    (∀ p ∈ zeros, p ∉ poles ∧ ∑ y ∈ poles, W y / (y - p) = 0) → ∀ y ∈ poles, W y = 0 := by
  induction poles using Finset.induction with
  | empty => simp
  | insert y₀ s hy₀ ih =>
    intro Z W card h
    rw [card_insert_of_notMem hy₀] at card
    obtain ⟨p₀, hp₀⟩ : Z.Nonempty := card_pos.1 (by omega)
    have ne {y p} (hy : y ∈ insert y₀ s) (hp : p ∈ Z) : y - p ≠ 0 := fun e => (h p hp).1 (sub_eq_zero.1 e ▸ hy)
    -- Cancel the pole `y₀` against the zero `p₀`.
    have smaller (p) (hp : p ∈ Z.erase p₀) : p ∉ s ∧ ∑ y ∈ s, W y * (y - y₀) / (y - p₀) / (y - p) = 0 := by
      obtain ⟨hne, hp⟩ := mem_erase.1 hp
      have split (y) (hy : y ∈ insert y₀ s) : (p - p₀) * (W y * (y - y₀) / (y - p₀) / (y - p)) =
          (p - y₀) * (W y / (y - p)) - (p₀ - y₀) * (W y / (y - p₀)) := by
        have := ne hy hp; have := ne hy hp₀
        field_simp; ring
      have total := sum_congr rfl split
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, (h p hp).2, (h p₀ hp₀).2, sum_insert hy₀] at total
      exact ⟨fun hs => (h p hp).1 (mem_insert_of_mem hs), by simpa [sub_eq_zero, hne] using total⟩
    have rest (y) (hy : y ∈ s) : W y = 0 := by
      have hne : y - y₀ ≠ 0 := fun e => hy₀ (sub_eq_zero.1 e ▸ hy)
      simpa [hne, ne (mem_insert_of_mem hy) hp₀] using ih _ _ (by rw [card_erase_of_mem hp₀]; omega) smaller y hy
    have last := (h p₀ hp₀).2
    rw [sum_insert hy₀, sum_eq_zero fun y hy => by rw [rest y hy, zero_div]] at last
    exact forall_mem_insert _ _ _ |>.2 ⟨by simpa [ne (mem_insert_self _ _) hp₀] using last, rest⟩

variable [Fintype F] [CharP F 2] {W : F → F}

/-- The weighted sum after the key `p` and one inversion. -/
def invertedSum (W : F → F) (p : F) : F := ∑ y, W y * (y + p)⁻¹

/-- The points whose weight is not zero. -/
def poles (W : F → F) : Finset F := univ.filter fun y => W y ≠ 0

/-- The zeros of `invertedSum W` outside the poles. -/
def zeros (W : F → F) : Finset F := univ.filter fun p => W p = 0 ∧ invertedSum W p = 0

/-- As the weights have sum zero, multiplying by `y₀ - p` removes a pole and leaves a sum of simple fractions. -/
theorem card_zeros_add_two_le (sum : ∑ y, W y = 0) {y₀ : F} (hy₀ : W y₀ ≠ 0) : #(zeros W) + 2 ≤ #(poles W) := by
  by_contra many
  have mem : y₀ ∈ poles W := by simpa [poles]
  have rest := eq_zero_of_many_zeros ((poles W).erase y₀) (zeros W) (fun y => W y * (y - y₀))
    (by rw [card_erase_of_mem mem]; omega) fun p hp => by
      obtain ⟨-, hp, zero⟩ := mem_filter.1 hp
      have split (y) : W y * (y - y₀) / (y - p) = W y + (p - y₀) * (W y * (y + p)⁻¹) := by
        by_cases hy : y = p
        · simp [hy, hp]
        · have := sub_ne_zero.2 hy
          rw [← CharTwo.sub_eq_add y p]; field_simp; ring
      refine ⟨by simp [poles, hp], (sum_subset (subset_univ _) fun y _ hy => ?_).trans ?_⟩
      · by_cases h : y = y₀
        · simp [h]
        · simp [show W y = 0 by simpa [poles, h] using hy]
      · simp only [split, sum_add_distrib, ← mul_sum, sum, zero_add]
        exact mul_eq_zero_of_right _ zero
  refine hy₀ ((sum_eq_single y₀ (fun y _ hy => ?_) (by simp)).symm.trans sum)
  by_contra h
  exact mul_ne_zero h (sub_ne_zero.2 hy) (rest y (by simp [poles, h, hy]))

/-- **Lemma 10.2(b).** -/
theorem card_solutions_le_of_few (sum : ∑ y, W y = 0) {y₀ : F} (hy₀ : W y₀ ≠ 0) (d : F) :
    #(univ.filter fun c => ∑ y, W y * ((y + d)⁻¹ + c)⁻¹ = 0) + 2 ≤ 2 * #(poles W) := by
  let π : F ≃ F := (Equiv.addRight d).trans (Equiv.inv F)
  have count := card_zeros_add_two_le (W := fun z => W (π.symm z)) ((Equiv.sum_comp π.symm W).trans sum)
    (y₀ := π y₀) (by simpa)
  have same : #(poles fun z => W (π.symm z)) = #(poles W) := card_equiv π.symm (by simp [poles])
  have sub : (univ.filter fun c => ∑ y, W y * ((y + d)⁻¹ + c)⁻¹ = 0) ⊆
      (poles fun z => W (π.symm z)) ∪ zeros fun z => W (π.symm z) := fun c hc => by
    have : invertedSum (fun z => W (π.symm z)) c = 0 := by
      rw [invertedSum, ← Equiv.sum_comp π]
      simp only [Equiv.symm_apply_apply]
      exact (mem_filter.1 hc).2
    simpa [poles, zeros, this] using em' _
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

/-- The points `d` at which the graph of `W` meets the line through `(p, W p)` with slope `invertedSum W p`. -/
def onLine (W : F → F) (p : F) : Finset F := univ.filter fun d => W d = W p + invertedSum W p * (d + p)

theorem mem_onLine (sum : ∑ y, W y = 0) {c d : F} (h : ∑ y, W y * ((y + d)⁻¹ + c)⁻¹ = 0) :
    d ∈ onLine W (d + c⁻¹) := by
  have two : (2 : F) = 0 := CharTwo.two_eq_zero
  by_cases hc : c = 0
  · simp [onLine, hc, CharTwo.add_self_eq_zero]
  have split (y) : c * (W y * ((y + d)⁻¹ + c)⁻¹) =
      W y + c⁻¹ * (W y * (y + (d + c⁻¹))⁻¹) + (if y = d then W y else 0) + if y = d + c⁻¹ then W y else 0 := by
    obtain ⟨z, rfl⟩ : ∃ z, y = d + z := ⟨y - d, by ring⟩
    rw [← add_assoc (d + z), show d + z + d = z by linear_combination d * two]
    by_cases h0 : z = 0
    · simp [h0, hc]; grind
    by_cases h1 : z = c⁻¹
    · simp [h1, hc, CharTwo.add_self_eq_zero]
    have h2 : z + c⁻¹ ≠ 0 := mt CharTwo.add_eq_zero.1 h1
    rw [ite_eq_right (by simpa), ite_eq_right (by simpa), show z⁻¹ + c = (z + c⁻¹) * c / z by field_simp; ring]
    generalize hs : z + c⁻¹ = s at h2
    have hs : z * c + 1 = s * c := by rw [← hs]; field_simp
    field_simp
    linear_combination W (d + z) * (hs - two)
  have total := sum_congr (s₁ := univ) rfl fun y _ => split y
  simp only [sum_add_distrib, ← mul_sum, h, sum, sum_ite_eq', mem_univ, ite_true] at total
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  rw [invertedSum, ← add_assoc d, CharTwo.add_self_eq_zero]
  linear_combination total + W d * two

/-- If `W` is mostly zero, only the line zero contains much of its graph, and few `p` give that line. -/
theorem sum_card_onLine_le_of_sparse (sum : ∑ y, W y = 0) {y₀ : F} (hy₀ : W y₀ ≠ 0)
    (sparse : 2 * #(poles W) < Fintype.card F) :
    2 * ∑ p, #(onLine W p) ≤ Fintype.card F * (Fintype.card F + 1) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt sparse
  have each (p : F) : #(onLine W p) ≤ #(poles W) + 1 + if p ∈ zeros W then k else 0 := by
    split_ifs with hp
    · obtain ⟨-, h0, h1⟩ := mem_filter.1 hp
      rw [show onLine W p = (poles W)ᶜ by ext; simp [onLine, poles, h0, h1], card_compl]
      omega
    · refine (card_le_card fun d hd => ?_).trans (card_insert_le (-W p / invertedSum W p - p) (poles W))
      simp only [onLine, zeros, poles, mem_filter, mem_univ, true_and, mem_insert] at hp hd ⊢
      refine or_iff_not_imp_right.2 fun h0 => ?_
      rw [not_not.1 h0] at hd
      have slope : invertedSum W p ≠ 0 := fun h => hp ⟨by simpa [h] using hd.symm, h⟩
      field_simp
      linear_combination -hd
  have total := sum_le_sum (s := univ) fun p _ => each p
  rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, sum_const, card_univ, smul_eq_mul, smul_eq_mul] at total
  have few := Nat.mul_le_mul_right k (card_zeros_add_two_le sum hy₀)
  rw [hk] at total ⊢
  nlinarith [Nat.zero_le (k * k)]

/-- **Lemma 10.2(a).** -/
theorem sum_card_onLine_le (sum : ∑ y, W y = 0) (notAffine : ¬∃ α β, ∀ y, W y = α * y + β) :
    2 * ∑ p, #(onLine W p) ≤ Fintype.card F * (Fintype.card F + 1) := by
  have two : (2 : F) = 0 := CharTwo.two_eq_zero
  by_cases far : ∀ p, 2 * #(onLine W p) ≤ Fintype.card F + 1
  · simpa [mul_sum] using sum_le_sum (s := univ) fun p _ => far p
  -- One of the lines contains most of the graph. Subtracting it does not change the equations.
  obtain ⟨p₀, near⟩ := not_forall.1 far
  let α := invertedSum W p₀
  let W' (y : F) := W y - (W p₀ + α * (y + p₀))
  obtain ⟨y₀, hy₀⟩ : ∃ y, W' y ≠ 0 :=
    not_forall.1 fun h => notAffine ⟨α, W p₀ + α * p₀, fun y => by rw [sub_eq_zero.1 (h y)]; ring⟩
  have sparse : 2 * #(poles W') < Fintype.card F := by
    rw [show poles W' = (onLine W p₀)ᶜ by ext; simp [onLine, poles, W', α, sub_eq_zero], card_compl]
    have := card_le_univ (onLine W p₀)
    omega
  have : 0 < #(poles W') := card_pos.2 ⟨y₀, mem_filter.2 ⟨mem_univ _, hy₀⟩⟩
  have points : ∑ y : F, y = 0 := by simpa using FiniteField.sum_pow_lt_card_sub_one F 1 (by omega)
  have q0 : (Fintype.card F : F) = 0 := FiniteField.cast_card_eq_zero F
  have slope (p : F) : invertedSum W' p = invertedSum W p + α := by
    have split (y) : W' y * (y + p)⁻¹ =
        W y * (y + p)⁻¹ - (W p₀ + α * (p₀ - p)) * (y + p)⁻¹ - α + if y = p then α else 0 := by
      split_ifs with hy
      · simp [hy, CharTwo.add_self_eq_zero]
      · simp only [W']
        linear_combination -α * mul_inv_cancel₀ (a := y + p) (mt CharTwo.add_eq_zero.1 hy)
    have inverses : ∑ y, (y + p)⁻¹ = 0 := (Equiv.sum_comp ((Equiv.addRight p).trans (Equiv.inv F)) id).trans points
    simp [invertedSum, split, sum_add_distrib, sum_sub_distrib, ← mul_sum, inverses, q0]
  have same (p : F) : onLine W' p = onLine W p := filter_congr fun d _ => by
    simp only [slope, W']
    exact ⟨fun h => by linear_combination h + α * d * two, fun h => by linear_combination h - α * d * two⟩
  simpa only [same] using sum_card_onLine_le_of_sparse (W := W')
    (by simp [W', sum_add_distrib, sum_sub_distrib, ← mul_sum, sum, points, q0]) hy₀ sparse

end Word

open Word in
/-- **Lemma 10.2 (Counting zeros).** The weighted sum vanishes for at most a fraction `p₁` of the pairs of keys. -/
theorem card_zeros_le [Fintype F] [CharP F 2] {W : F → F} (sum : ∑ y, W y = 0)
    (notAffine : ¬∃ α β, ∀ y, W y = α * y + β) {t : ℕ} (support : (univ.filter fun y => W y ≠ 0).card ≤ t) :
    ((univ.filter fun k : F × F => ∑ y, W y * ((y + k.2)⁻¹ + k.1)⁻¹ = 0).card : ℝ) ≤
      min ((2 * t - 2 : ℝ) / Fintype.card F) (1 / 2 + 1 / (2 * Fintype.card F)) * (Fintype.card F : ℝ) ^ 2 := by
  have q : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
  rw [← div_le_iff₀ (by positivity), le_min_iff, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity),
    card_filter, Fintype.sum_prod_type_right]
  constructor
  · obtain ⟨y₀, hy₀⟩ : ∃ y, W y ≠ 0 := not_forall.1 fun h => notAffine ⟨0, 0, by simpa using h⟩
    have each (d : F) : (#(univ.filter fun c => ∑ y, W y * ((y + d)⁻¹ + c)⁻¹ = 0) : ℝ) ≤ 2 * t - 2 :=
      le_sub_iff_add_le.2 (mod_cast (card_solutions_le_of_few sum hy₀ d).trans (Nat.mul_le_mul_left 2 support))
    simp only [← card_filter, Nat.cast_sum]
    refine (sum_le_sum fun d _ => each d).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul]; field_simp
  · have lines : ∑ d, ∑ c, (if ∑ y, W y * ((y + d)⁻¹ + c)⁻¹ = 0 then 1 else 0) ≤ ∑ p, #(onLine W p) :=
      calc _ ≤ ∑ d, ∑ c : F, if d ∈ onLine W (d + c⁻¹) then 1 else 0 :=
            sum_le_sum fun d _ => sum_le_sum fun c _ => by have := mem_onLine sum (c := c) (d := d); split_ifs <;> tauto
        _ = ∑ d, ∑ p, if d ∈ onLine W p then 1 else 0 := sum_congr rfl fun d _ =>
            Equiv.sum_comp ((Equiv.inv F).trans (Equiv.addLeft d)) fun p => if d ∈ onLine W p then 1 else 0
        _ = _ := by rw [sum_comm]; simp
    have half := (Nat.cast_le (α := ℝ)).2 ((Nat.mul_le_mul_left 2 lines).trans (sum_card_onLine_le sum notAffine))
    rw [Nat.cast_mul, ← le_div_iff₀' (by norm_num)] at half
    refine half.trans_eq ?_
    push_cast; field_simp

end AESIndependence
