import Forrelation.Pairs.Overlaps
import Shared.LinearAlgebra.RankBlocks

/-!
# Lemma 4.2 with unordered pairs

The other files use the lemma on overlaps with squares. Here it is as the paper prints it, with binomial coefficients and
over any field. Give the second slot of a pair only `u - 1` places, so that the two slots are distinct.
-/

noncomputable section
namespace Forrelation
open Finset

variable {K L C m : Type} [Field K] [Fintype L] [Fintype m] {u : ℕ}

open Slots in
/-- Ordered pairs of distinct slots, over an infinite field. -/
theorem distinct_slots_le [Infinite K] (pos : 1 ≤ u) {marks : m → Finset L} (few_marks : ∀ t, #(marks t) ≤ u)
    {U : L → Submodule K (m → K)} (marked : ∀ l, U l ≤ Pi.spanSubset K {t | l ∈ marks t})
    {W : Submodule K (m → K)} {Y : C → Submodule K (m → K)} {s : Finset C} (spanned : W ≤ s.sup Y)
    {S : C → Finset L} (few : ∀ c ∈ s, #(S c) ≤ u) (le : ∀ c, ∀ l ∈ S c, Y c ≤ U l) :
    ∑ l, ∑ l', dim (U l ⊓ U l') - (2 * u - 1) * ∑ l, dim (U l) + u * (u - 1) * dim W ≤
      ∑ c ∈ s, (u - #(S c) : ℝ) * (u - #(S c) - 1) * dim (Y c) := by
  obtain ⟨v, general⟩ := exists_general (K := K) few_marks
  have pred : ((u - 1 : ℕ) : ℝ) = u - 1 := Nat.cast_pred pos
  calc _ = (u - 1 : ℕ) * (u * dim W - ∑ l, dim (U l)) - ∑ l, (u * dim (U l) - ∑ l', dim (U l ⊓ U l')) := by
        rw [sum_sub_distrib, ← mul_sum, pred]
        ring
    _ ≤ (u - 1 : ℕ) * dim (s.sup fun c => empty v U (Y c)) -
          ∑ l, dim (empty v U (U l) ⊓ s.sup fun c => empty v U (Y c)) := by
        refine sub_le_sub (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (sum_le_sum fun l _ => ?_)
        · exact (le_dim_empty general marked W).trans (dim_mono ((empty_mono spanned).trans (empty_sup_le Y s)))
        · exact (dim_mono inf_le_left).trans (dim_empty_le general marked (U l))
    -- A space with `u` labels has no empty slot, so its labels can be ignored.
    _ ≤ ∑ c ∈ s, ((u - 1 : ℕ) - #(if #(S c) < u then S c else ∅) : ℝ) * dim (empty v U (Y c)) :=
        empty_slots_le _ _ _ s (fun c _ => by split_ifs with lt; exacts [Nat.le_sub_one_of_lt lt, Nat.zero_le _])
          fun c l hl => empty_mono (le c l (by split_ifs at hl <;> simp_all))
    _ ≤ _ := sum_le_sum fun c hc => by
        have spanning := dim_empty_le_of_le general marked (le c)
        rw [pred]
        split_ifs with lt
        · have : (#(S c) + 1 : ℝ) ≤ u := mod_cast lt
          linarith [mul_le_mul_of_nonneg_left spanning (show (0 : ℝ) ≤ u - 1 - #(S c) by linarith)]
        · have full : (u - #(S c) : ℝ) = 0 := by rw [le_antisymm (few c hc) (not_lt.1 lt), sub_self]
          rw [full, zero_mul] at spanning ⊢
          rw [spanning.antisymm (dim_nonneg _), mul_zero, zero_mul]

/-! ## Extending the field -/

section Extension
variable (K' : Type) [Field K'] [Algebra K K']

/-- The span of a subspace over a larger field. -/
def extend (U : Submodule K (m → K)) : Submodule K' (m → K') :=
  .span K' ((Algebra.linearMap K K').compLeft m '' U)

omit [Fintype m] in
theorem extend_span (A : Set (m → K)) : extend K' (.span K A) = .span K' ((Algebra.linearMap K K').compLeft m '' A) := by
  rw [extend, ← Submodule.map_coe, Submodule.map_span, Submodule.span_span_of_tower]

omit [Fintype m] in
theorem extend_mono {U U' : Submodule K (m → K)} (h : U ≤ U') : extend K' U ≤ extend K' U' :=
  Submodule.span_mono (Set.image_mono h)

theorem dim_extend (U : Submodule K (m → K)) : dim (extend K' U) = dim U := by
  obtain ⟨n, b, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian U)
  have same := Matrix.rank_map (algebraMap K K') (Matrix.of b)
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row] at same
  rw [extend_span, ← Set.range_comp]
  exact congrArg _ same

theorem dim_extend_inf (U U' : Submodule K (m → K)) : dim (extend K' U ⊓ extend K' U') = dim (U ⊓ U') := by
  have sup : extend K' (U ⊔ U') = extend K' U ⊔ extend K' U' := by
    rw [← Submodule.span_eq U, ← Submodule.span_eq U', ← Submodule.span_union, extend_span, extend_span, extend_span,
      Set.image_union, Submodule.span_union]
  linarith [dim_sup U U', dim_sup (extend K' U) (extend K' U'), sup ▸ dim_extend K' (U ⊔ U'), dim_extend K' U,
    dim_extend K' U']

end Extension

/-- **Lemma 4.2.** Each basis vector has at most `u` marks, and `U l` lies in the span of the basis vectors marked `l`. The
space `W` is spanned by vectors `y c`, and `y c` lies in `U l` for the labels `l ∈ S c`, of which there are at most `u`. -/
theorem unordered_overlap_le [LinearOrder L] [Fintype C] (pos : 1 ≤ u) {marks : m → Finset L}
    (few_marks : ∀ t, #(marks t) ≤ u) {U : L → Submodule K (m → K)}
    (marked : ∀ l, U l ≤ Pi.spanSubset K {t | l ∈ marks t}) {W : Submodule K (m → K)} {y : C → m → K}
    (spanned : W = .span K (Set.range y)) {S : C → Finset L} (few : ∀ c, #(S c) ≤ u) (mem : ∀ c, ∀ l ∈ S c, y c ∈ U l) :
    ∑ l, ∑ l' with l < l', dim (U l ⊓ U l') - (u - 1) * ∑ l, dim (U l) + u.choose 2 * dim W ≤
      ∑ c, ((u - #(S c)).choose 2 : ℝ) := by
  let K' := AlgebraicClosure K
  have ordered := distinct_slots_le pos few_marks (U := fun l => extend K' (U l)) ?marked (W := extend K' W)
    (Y := fun c => extend K' (.span K {y c})) (s := univ) ?spanned (fun c _ => few c)
    fun c l hl => extend_mono K' ((Submodule.span_singleton_le_iff_mem _ _).2 (mem c l hl))
  case marked =>
    refine fun l => Submodule.span_le.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    exact Pi.mem_spanSubset_iff.2 fun t ht => by simp [Pi.mem_spanSubset_iff.1 (marked l hv) t ht]
  case spanned =>
    rw [spanned, extend_span, Submodule.span_le]
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    exact le_sup (f := fun c => extend K' (.span K {y c})) (mem_univ c)
      (Submodule.subset_span ⟨_, Submodule.mem_span_singleton_self _, rfl⟩)
  simp only [dim_extend_inf, dim_extend] at ordered
  have pairs : ∑ l, ∑ l', dim (U l ⊓ U l') = 2 * ∑ l, ∑ l' with l < l', dim (U l ⊓ U l') + ∑ l, dim (U l) := by
    have split (l l' : L) : dim (U l ⊓ U l') = (if l < l' then dim (U l ⊓ U l') else 0) +
        (if l' < l then dim (U l' ⊓ U l) else 0) + if l = l' then dim (U l) else 0 := by
      rcases lt_trichotomy l l' with h | rfl | h
      · simp [h, h.not_gt, h.ne]
      · simp
      · simp [h, h.not_gt, h.ne', inf_comm]
    rw [sum_congr rfl fun l _ => sum_congr rfl fun l' _ => split l l']
    simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_filter]
    rw [two_mul]
    exact congrArg (_ + · + _) sum_comm
  have lines : ∑ c, (u - #(S c) : ℝ) * (u - #(S c) - 1) * dim (Submodule.span K {y c}) ≤
      2 * ∑ c, ((u - #(S c)).choose 2 : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun c _ => ?_
    have twice : (u - #(S c) : ℝ) * (u - #(S c) - 1) = 2 * ((u - #(S c)).choose 2 : ℝ) := by
      rw [Nat.cast_choose_two, Nat.cast_sub (few c)]
      ring
    rw [twice]
    exact mul_le_of_le_one_right (by positivity) (dim_span_singleton_le _)
  rw [Nat.cast_choose_two]
  linarith

end Forrelation
