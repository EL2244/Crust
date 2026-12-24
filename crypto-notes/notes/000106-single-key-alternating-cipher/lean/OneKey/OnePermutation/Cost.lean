import OneKey.OnePermutation.Weights

/-!
# The bias of one cipher query

A good key has at most about `M / base ^ w` trees of weight `w`, where `base` is the paper's `1 / ρ`. So we give such a
tree the load `base ^ w`. As long as the total load is moderate, the bias of a cipher query is `O(load / N)`, for the load
of its own tree.
-/

noncomputable section
namespace OneKey.OnePermutation
open Equiv Finset Rounds

/-- A bound on the size of the trees of weight at most `r`. -/
def sizeBound (r A : ℕ) : ℕ := A + A * r * A * r

namespace State

variable {r A : ℕ} {X V L : Type} [Fintype X] [DecidableEq X] [DecidableEq L] {c : Rounds r X V} {E : Finset (X × X)}
  (S : State c E L A)

/-- No tree is heavy enough to hold a full chain. -/
def Light : Prop := ∀ T, S.weight T ≤ r

/-- The load of the tree of the input `u`. -/
def load (base : ℝ) (u : X) : ℝ := base ^ S.weight (S.treeOf u)

/-- The total load of the trees, where a tree of weight 0 counts for nothing. -/
def totalLoad [Fintype L] (base : ℝ) : ℝ := ∑ T, (base ^ S.weight T - 1)

/-- The total load of the cipher queries that remain. -/
def remainingLoad (base : ℝ) : ℝ := ∑ e ∈ S.todo, S.load base e.1

variable {S} {a b : ℕ} {e : X × X} {base Y : ℝ}

theorem Light.card_le (light : S.Light) (T : L) : #{u | S.treeOf u = T} ≤ sizeBound r A :=
  (Nat.le_add_right _ _).trans ((S.small T).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (light T)) _))

theorem Light.sum_load_le [Fintype L] (light : S.Light) (one : 1 ≤ base) :
    ∑ u, (S.load base u - 1) ≤ sizeBound r A * S.totalLoad base := by
  rw [← sum_fiberwise univ S.treeOf, totalLoad, mul_sum]
  refine sum_le_sum fun T _ => ?_
  rw [sum_congr rfl fun u hu => by rw [load, (mem_filter.1 hu).2], sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (light.card_le T)) (sub_nonneg.2 (one_le_pow₀ one))

theorem card_starts_mul_le (two : 2 ≤ base) {i j : ℕ} (lt : i < j) (le : j ≤ r) :
    #(starts S.spare i j) * base ^ (j - i) ≤ 2 * ∑ u, (S.load base u - 1) := by
  have one : 1 ≤ base := by linarith
  rw [← nsmul_eq_mul, ← sum_const, mul_sum]
  refine (sum_le_sum fun u hu => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ (starts S.spare i j))
    fun u _ _ => mul_nonneg zero_le_two (sub_nonneg.2 (one_le_pow₀ one)))
  have long : base ^ 1 ≤ base ^ (j - i) := pow_le_pow_right₀ one (by omega)
  have heavy : base ^ (j - i) ≤ S.load base u := pow_le_pow_right₀ one (le_weight_of_mem_starts hu lt le)
  linarith

/-- The error term of the path lemma is proportional to the load of the query. -/
theorem Light.joinCost_le (light : S.Light) (two : 2 ≤ base) (hY : ∑ u, (S.load base u - 1) ≤ Y)
    (sparse : 4 * Y ≤ Fintype.card X) (moderate : Y ≤ base ^ (r + 1)) (he : e ∈ S.todo) :
    joinCost S.spare r e.1 e.2 ≤ (r + 1) ^ 2 * (4 * 2 ^ r) * S.load base e.1 / Fintype.card X := by
  have one : 1 ≤ base := by linarith
  have pos : 0 < base := by linarith
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨e.1⟩)
  have nonneg : 0 ≤ Y := (sum_nonneg fun u _ => sub_nonneg.2 (one_le_pow₀ one)).trans hY
  have load_pos : 0 < S.load base e.1 := pow_pos pos _
  have term (a b : ℕ) (le : a ≤ b) (hb : b ≤ r) (hx : e.1 ∈ starts S.spare 0 a) (hy : e.2 ∈ ends S.spare b r) :
      bias (fun i j => 2 * #(starts S.spare i j) / Fintype.card X) a b ≤ 4 * 2 ^ r * S.load base e.1 / Fintype.card X := by
    have heavy := le_weight_of_query he hx hy (le.trans hb) hb
    have := light (S.treeOf e.1)
    have thin : Y / base ^ (b - a) ≤ S.load base e.1 := by
      rw [div_le_iff₀ (pow_pos pos _), load, ← pow_add]
      exact moderate.trans (pow_le_pow_right₀ one (by omega))
    have few : (1 + 4 * Y / Fintype.card X) ^ (b - a - 1) ≤ 2 ^ r :=
      (pow_le_pow_left₀ (by positivity) (by linarith [(div_le_one hN).2 sparse]) _).trans
        (pow_le_pow_right₀ one_le_two (by omega))
    refine (bias_le_prod (ξ := 4 * Y / Fintype.card X) (ρ := fun _ => base⁻¹) (fun _ _ => by positivity) (by omega)
      fun i j _ lt le => ?_).trans ?_
    · rw [prod_const, Nat.card_Ico, inv_pow, le_mul_inv_iff₀ (pow_pos pos _), div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith [S.card_starts_mul_le two lt (le.trans hb)]) hN.le
    · rw [prod_const, Nat.card_Ico, inv_pow]
      calc _ = 4 * (1 + 4 * Y / Fintype.card X) ^ (b - a - 1) * (Y / base ^ (b - a)) / Fintype.card X := by ring
        _ ≤ _ := by gcongr
  calc joinCost S.spare r e.1 e.2
      ≤ ∑ b ∈ range (r + 1), ∑ a ∈ range (r + 1), 4 * 2 ^ r * S.load base e.1 / Fintype.card X := by
        refine sum_le_sum fun b hb => (sum_le_sum fun a ha => ?_).trans
          (sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.1 hb)) fun _ _ _ => by positivity)
        split_ifs with reach
        exacts [term a b (mem_range_succ_iff.1 ha) (mem_range_succ_iff.1 hb) reach.1 reach.2, by positivity]
    _ = _ := by
        simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_succ]
        ring

end State
end OneKey.OnePermutation
