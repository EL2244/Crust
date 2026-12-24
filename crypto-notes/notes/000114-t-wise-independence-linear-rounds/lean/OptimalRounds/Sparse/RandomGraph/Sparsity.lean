import OptimalRounds.Sparse.ColumnGraph
import Shared.LinearAlgebra.Binomial
import Shared.Probability.RandomSubsets

/-!
# Small sets of columns span few edges

(Local-sparsity) and (Multiscale-sparsity) hold for all but a fraction `O(1/m)` of the word permutations (Lemma 12.1,
Step 1, and Lemma 13.2). One union bound gives both. Each edge inside a set of `v` columns costs a factor `v / m` in
probability. The first `v` edges make up for the choice of the set, apart from a factor exponential in `v`. One more
edge gives the `1 / m`, and the rest make up for the exponential factor.
-/

noncomputable section

open Finset Equiv

namespace OptimalRounds.Sparse

open ColumnGraph

/-- A uniform permutation takes `E` to a uniform set of the same size, which rarely lies inside a small set `Z`. -/
theorem pr_image_subset_le {α : Type} [Fintype α] [DecidableEq α] (E Z : Finset α) :
    (unif (Perm α)).pr (fun σ => E.image σ ⊆ Z) ≤ (#Z / Fintype.card α : ℝ) ^ #E := by
  have bound := pr_powersetCard_subset_le (powersetCard_nonempty.2 (card_le_card (subset_univ E))) (subset_univ Z)
  rwa [← law_perm_image, pr_law] at bound

variable {m a : ℕ}

/-- The number of edges between the input columns `A` and the output columns `B`. -/
def numEdges (ϖ : Perm (Fin m × Fin a)) (A B : Finset (Fin m)) : ℕ :=
  #{i | (ofPerm ϖ).input i ∈ A ∧ (ofPerm ϖ).output i ∈ B}

/-- The positions in a set of input columns. -/
def wordsOf (a : ℕ) (A : Finset (Fin m)) : Finset (Fin m × Fin a) := {i | i.1 ∈ A}

@[simp] theorem mem_wordsOf {A : Finset (Fin m)} {i : Fin m × Fin a} : i ∈ wordsOf a A ↔ i.1 ∈ A := by simp [wordsOf]

theorem card_wordsOf (A : Finset (Fin m)) : #(wordsOf a A) = a * #A :=
  (ofPerm (1 : Perm (Fin m × Fin a))).card_input_mem A

/-- For given sets of at most `v` columns: choose `l` positions of the input columns, and ask that they all lie in the
output columns. -/
theorem pr_le_numEdges (hm : 0 < m) (ha : 0 < a) {A B : Finset (Fin m)} {v : ℕ} (hA : #A ≤ v) (hB : #B ≤ v) (l : ℕ) :
    (unif (Perm (Fin m × Fin a))).pr (fun ϖ => l ≤ numEdges ϖ A B) ≤ (2 ^ a) ^ v * (v / m : ℝ) ^ l := by
  rw [← pr_unif_comp law_inv]
  calc (unif (Perm (Fin m × Fin a))).pr (fun σ => l ≤ numEdges σ⁻¹ A B)
      ≤ (unif (Perm _)).pr fun σ => ∃ E ∈ (wordsOf a A).powersetCard l, E.image σ ⊆ wordsOf a B := by
        refine Law.pr_mono _ fun σ many => ?_
        obtain ⟨E, sub, size⟩ := exists_subset_card_eq many
        have edge (i) (hi : i ∈ E) : i.1 ∈ A ∧ (σ i).1 ∈ B := (mem_filter.1 (sub hi)).2
        exact ⟨E, mem_powersetCard.2 ⟨fun i hi => mem_wordsOf.2 (edge i hi).1, size⟩,
          image_subset_iff.2 fun i hi => mem_wordsOf.2 (edge i hi).2⟩
    _ ≤ #((wordsOf a A).powersetCard l) * (v / m : ℝ) ^ l := by
        refine Law.pr_exists_mem_le_card_mul _ _ fun E hE => (pr_image_subset_le E _).trans ?_
        have density : (#(wordsOf a B) / Fintype.card (Fin m × Fin a) : ℝ) = #B / m := by
          rw [card_wordsOf, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
          push_cast
          field_simp
        rw [density, (mem_powersetCard.1 hE).2]
        gcongr
    _ ≤ _ := by
        gcongr
        rw [card_powersetCard, card_wordsOf, ← pow_mul]
        exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left a hA))

/-- The sets of `v` out of at most `2 m` vertices number at most `(6 m / v) ^ v`. -/
theorem choose_mul_pow_le (hm : 0 < m) {N : ℕ} (hN : N ≤ 2 * m) (v : ℕ) : N.choose v * (v / m : ℝ) ^ v ≤ 6 ^ v := by
  obtain rfl | pos := v.eq_zero_or_pos
  · simp
  have e_le : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  calc N.choose v * (v / m : ℝ) ^ v ≤ (Real.exp 1 * N / v) ^ v * (v / m : ℝ) ^ v := by
        gcongr; exact Nat.choose_le_exp_mul_div_pow N v
    _ ≤ (3 * (2 * m : ℕ) / v) ^ v * (v / m : ℝ) ^ v := by gcongr
    _ = 6 ^ v := by rw [← mul_pow]; congr 1; push_cast; field_simp; norm_num

theorem sum_div_four_pow_le (n : ℕ) : ∑ v ∈ range n, (v : ℝ) / 4 ^ v ≤ 2 := by
  have series := hasSum_coe_mul_geometric_of_norm_lt_one (r := (4⁻¹ : ℝ)) (by norm_num)
  simp only [inv_pow, ← div_eq_mul_inv] at series
  exact (sum_le_hasSum _ (fun _ _ => by positivity) series).trans (by norm_num)

/-- **The union bound.** Let a set `X` of `v` vertices contain the input columns `ins X` and the output columns
`outs X`. It is unlikely that any `X` spans `v + 1 + j` edges, where `j` is so large that `(v / m) ^ j` outweighs
`(24 · 2^a) ^ v`. -/
theorem pr_dense_set_le (hm : 0 < m) (ha : 0 < a) {U : Type} [Fintype U] (hU : Fintype.card U ≤ 2 * m)
    (ins outs : Finset U → Finset (Fin m)) (hins : ∀ X, #(ins X) ≤ #X) (houts : ∀ X, #(outs X) ≤ #X) (K : ℕ) :
    (unif (Perm (Fin m × Fin a))).pr (fun ϖ => ∃ (X : Finset U) (j : ℕ),
      (24 * 2 ^ a) ^ #X * #X ^ j ≤ K * m ^ j ∧ #X + 1 + j ≤ numEdges ϖ (ins X) (outs X)) ≤ 2 * K / m := by
  classical
  let bound (v : ℕ) : ℝ := (v / m : ℝ) ^ v * (K / m * (v / 24 ^ v))
  have one_set (X : Finset U) : (unif (Perm (Fin m × Fin a))).pr (fun ϖ => ∃ j,
      (24 * 2 ^ a) ^ #X * #X ^ j ≤ K * m ^ j ∧ #X + 1 + j ≤ numEdges ϖ (ins X) (outs X)) ≤ bound #X := by
    by_cases some : ∃ j, (24 * 2 ^ a) ^ #X * #X ^ j ≤ K * m ^ j
    · have outweighs : (24 * 2 ^ a) ^ #X * (#X / m : ℝ) ^ Nat.find some ≤ K := by
        rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        exact_mod_cast Nat.find_spec some
      calc _ ≤ (unif (Perm (Fin m × Fin a))).pr fun ϖ => #X + 1 + Nat.find some ≤ numEdges ϖ (ins X) (outs X) :=
            Law.pr_mono _ fun ϖ ⟨j, large, dense⟩ => by have := Nat.find_min' some large; omega
        _ ≤ (2 ^ a) ^ #X * (#X / m : ℝ) ^ (#X + 1 + Nat.find some) := pr_le_numEdges hm ha (hins X) (houts X) _
        _ = (#X / m : ℝ) ^ #X * ((24 * 2 ^ a) ^ #X * (#X / m : ℝ) ^ Nat.find some / m * (#X / 24 ^ #X)) := by
            generalize Nat.find some = j
            rw [pow_add, pow_succ, mul_pow]
            field_simp
        _ ≤ bound #X := by unfold bound; gcongr
    · rw [Law.pr_eq_zero _ fun ϖ ⟨j, large, _⟩ => some ⟨j, large⟩]
      unfold bound
      positivity
  calc _ ≤ ∑ X : Finset U, bound #X := (Law.pr_exists_le _ _).trans (sum_le_sum fun X _ => one_set X)
    _ ≤ ∑ v ∈ range (Fintype.card U + 1), 6 ^ v * (K / m * (v / 24 ^ v) : ℝ) := by
        rw [← powerset_univ, sum_powerset_apply_card]
        refine sum_le_sum fun v _ => ?_
        rw [nsmul_eq_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (choose_mul_pow_le hm hU v) (by positivity)
    _ = K / m * ∑ v ∈ range (Fintype.card U + 1), (v : ℝ) / 4 ^ v := by
        rw [mul_sum]
        refine sum_congr rfl fun v _ => ?_
        rw [show (24 : ℝ) = 6 * 4 by norm_num, mul_pow]
        field_simp
    _ ≤ K / m * 2 := by gcongr; exact sum_div_four_pow_le _
    _ = 2 * K / m := by ring

/-- If `v ≤ m / c ^ s` and `v ≤ s j + e`, then `c ^ v (v / m) ^ j ≤ c ^ e`. -/
theorem pow_mul_pow_le {c s v j e : ℕ} (hc : 0 < c) (small : c ^ s * v ≤ m) (large : v ≤ e + s * j) :
    c ^ v * v ^ j ≤ c ^ e * m ^ j :=
  calc c ^ v * v ^ j ≤ c ^ (e + s * j) * v ^ j := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hc large)
    _ = c ^ e * (c ^ s * v) ^ j := by ring
    _ ≤ c ^ e * m ^ j := by gcongr

/-- **Lemma 12.1, Step 1.** (Local-sparsity) holds for all but a fraction `O(1/m)` of the word permutations. -/
theorem random_localSparsity (ha : 0 < a) : ∃ Γ > 0, ∃ C : ℝ, ∀ m > 0,
    (unif (Perm (Fin m × Fin a))).pr (fun ϖ => ¬(ofPerm ϖ).LocalSparsity Γ) ≤ C / m := by
  refine ⟨(24 * 2 ^ a) ^ 5, by positivity, 2 * ((24 * 2 ^ a) ^ 4 : ℕ), fun m hm => ?_⟩
  refine le_trans (Law.pr_mono _ fun ϖ fails => ?_) (pr_dense_set_le hm ha (U := Fin m ⊕ Fin m) (by simp [two_mul])
    toLeft toRight (fun _ => card_toLeft_le) (fun _ => card_toRight_le) _)
  simp only [LocalSparsity, not_forall, not_le] at fails
  obtain ⟨A, B, small, (dense : _ < 5 * numEdges ϖ A B)⟩ := fails
  refine ⟨A.disjSum B, (#A + #B) / 5, ?_⟩
  rw [card_disjSum, toLeft_disjSum, toRight_disjSum]
  exact ⟨pow_mul_pow_le (by positivity) small (by omega), by omega⟩

/-- **Lemma 13.2.** (Multiscale-sparsity) holds for all but a fraction `O(1/m)` of the word permutations. -/
theorem random_multiscaleSparsity (ha : 0 < a) : ∃ Δ₀ ≥ 2, ∀ m > 0,
    (unif (Perm (Fin m × Fin a))).pr (fun ϖ => ¬(ofPerm ϖ).MultiscaleSparsity Δ₀) ≤ 2 / m := by
  have base : 2 ≤ 24 * 2 ^ a := by have := Nat.two_pow_pos a; omega
  refine ⟨(24 * 2 ^ a) ^ 16, base.trans (Nat.le_self_pow (by norm_num) _), fun m hm => ?_⟩
  refine le_trans (Law.pr_mono _ fun ϖ fails => ?_)
    ((pr_dense_set_le hm ha (U := Fin m) (by simp [two_mul]) id id (fun _ => le_rfl) (fun _ => le_rfl) 1).trans
      (by simp))
  simp only [MultiscaleSparsity, not_forall, not_le] at fails
  obtain ⟨h, hh, W, small, (dense : _ < 16 * h * numEdges ϖ W W)⟩ := fails
  -- The set spans `|W| + 1 + j` edges, with `j > |W| / (16 h)`.
  obtain ⟨j, excess⟩ : ∃ j, numEdges ϖ W W = #W + 1 + j := Nat.exists_eq_add_of_le (by nlinarith)
  rw [← pow_mul] at small
  rw [excess] at dense
  exact ⟨W, j, pow_mul_pow_le (e := 0) (by positivity) small (by linarith), excess.ge⟩

end OptimalRounds.Sparse
