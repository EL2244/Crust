import CliqueToHypergraph.Reduction.CliqueToTensor
import CliqueToHypergraph.Theorems.Hypergraphs

/-!
# The theorems on tensor PCA

These are the one reduction `findable_of_pcaSolvable`, at three choices of the sizes.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Filter Topology

/-- **Theorem 5.1.** -/
theorem tradeoff : Tradeoff := by
  intro P _
  obtain ⟨K, reduce⟩ := findable_of_pcaSolvable P
  refine ⟨4 * K + 4, by omega, (eventually_ge_atTop 1).mono fun n hn α strength low high nonneg weak W p solvable => ?_⟩
  -- A solver of size 0 has no digits to write with.
  obtain rfl | hW := W.eq_zero_or_pos
  · obtain ⟨solve, -, often⟩ := solvable
    have : p ≤ 0 := by simpa [Overlaps, Numeral.value, Pi.zero_def] using often
    exact ⟨fun _ _ => false, (IsProj.const _).hasCirc,
      le_trans (by linarith) (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _)⟩
  have hK : ((4 * K + 4 : ℕ) : ℝ) = 4 * K + 4 := by norm_num
  have pos : 0 < α := (Real.rpow_pos_of_pos two_pos _).trans_le low
  have root : 1 ≤ √n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have Kα : 0 ≤ K * α := by positivity
  rw [hK] at low high
  rw [le_div_iff₀ (by positivity)] at high
  have large : 4 * K * lg (1 / α) ^ 2 ≤ lg n := by
    have h₀ : 0 ≤ lg (1 / α) := Real.logb_nonneg one_lt_two (one_le_one_div pos (by linarith))
    have h₁ : (4 * K + 4) * lg (1 / α) ≤ √(lg n) := by
      have := (div_le_iff₀ (by positivity)).1 ((Real.le_logb_iff_rpow_le one_lt_two pos).2 low)
      rw [one_div, Real.logb_inv]
      linarith
    have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
    rw [Real.sq_sqrt (Real.logb_nonneg one_lt_two (by exact_mod_cast hn))] at h₂
    linarith [show 0 ≤ (16 * K ^ 2 + 28 * K + 16) * lg (1 / α) ^ 2 by positivity]
  have sizes : Sizes K (α ^ 2) n ⌈n / α⌉₊ ⌈√n⌉₊ := sizes_ceil pos (by linarith) (by linarith) hn large
    ((mul_le_of_le_one_left (by linarith) (by linarith)).trans (Nat.le_ceil _)) (Nat.ceil_le_two_mul (by linarith))
  exact (reduce _ strength p n _ _ W (W * n) sizes nonneg
    (weak.trans (mul_le_mul_of_nonneg_right ((fading_anti (Nat.le_add_right _ 4) α).trans (fading_sq K α).ge)
      (by positivity)))
    (Nat.le_mul_of_pos_left _ hW) (Nat.le_mul_of_pos_right _ hn) solvable).mono
    (Nat.pow_le_pow_right (Nat.mul_pos hW hn) (by omega)) le_rfl

/-- **Theorem 1.3.** -/
theorem clique_to_tensor_pca : CliqueToTensorPca := by
  intro assumption P hP strength nonneg little C
  obtain ⟨K, hK, reduce⟩ := tradeoff P hP
  obtain ⟨ε, hε, hard⟩ := assumption.exists_constant ((C + 1) * K)
  obtain ⟨N₀, hard⟩ := eventually_atTop.1 hard
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨α, pos, small, tiny⟩ : ∃ α : ℝ, 0 < α ∧ α ≤ 1 / K ∧ α ≤ (ε / 2) ^ 2 :=
    ⟨_, lt_min (by positivity) (by positivity), min_le_left _ _, min_le_right _ _⟩
  have in_range : ∀ᶠ n : ℕ in atTop, N₀ + 1 ≤ n ∧ -(lg α * K) ≤ √(lg n) := by growth
  filter_upwards [reduce, in_range, little.bound (fading_pos K α)]
    with n reduce ⟨hn, in_range⟩ weak solvable
  rw [Real.norm_of_nonneg (nonneg n), Real.norm_of_nonneg (by positivity)] at weak
  have found := reduce α _ ((Real.le_logb_iff_rpow_le one_lt_two pos).1 ((div_le_iff₀ (by linarith)).2 (by linarith)))
    small (nonneg n) weak _ _ solvable
  have hN := le_ceil_div pos (small.trans (div_le_one_of_le₀ hK (by linarith))) n
  have root : 1 ≤ √n := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ n))
  have clique : √n ≤ ε / 2 * √⌈n / α⌉₊ := Real.sqrt_le_iff.2 ⟨by positivity, by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact ((div_le_iff₀' pos).1 (Nat.le_ceil _)).trans (mul_le_mul_of_nonneg_right tiny (Nat.cast_nonneg _))⟩
  refine hard _ (le_trans (by omega) hN) _ (Nat.ceil_pos.2 (by linarith))
    (by linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg n)]) (found.mono ?_ (by norm_num))
  rw [← pow_succ, ← pow_mul]
  exact Nat.pow_le_pow_left hN _

/-- **Section 4.** -/
theorem one_size_suffices : OneSizeSuffices := by
  refine fun κ size hard => ⟨faintSetsAreHard_of_one_size size hard, fun P _ => ?_⟩
  obtain ⟨K, reduce⟩ := findable_of_pcaSolvable P
  refine ⟨K, fun strength nonneg weak C => ?_⟩
  obtain ⟨N₀, hard⟩ := eventually_atTop.1 (hard ((C + 1) * K))
  filter_upwards [eventually_sizes size K, weak, eventually_gt_atTop N₀]
    with n ⟨α, N, hN, sizes, _, fades⟩ weak hn solvable
  exact hard N (by omega) <| (reduce α _ _ n N _ _ (n ^ (C + 1)) sizes (nonneg n)
    (weak.trans (mul_le_mul_of_nonneg_right fades (by positivity))) (Nat.le_self_pow (by omega) n)
    (Nat.pow_le_pow_right (by omega) (by omega)) solvable).mono ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_left hN _))
    (by norm_num)

/-- In particular, that one size makes tensor PCA hard at the strength `n ^ (P / 4 - δ)` for every `δ > 0`. -/
theorem pcaIsHard_of_one_size {κ : ℕ → ℕ} (size : Tendsto (fun N => κ N / √(N / lg N)) atTop (𝓝 1))
    (hard : CliquesAreHard κ) {P : ℕ} (hP : 3 ≤ P) {δ : ℝ} (hδ : 0 < δ) :
    PcaIsHard P fun n => (n : ℝ) ^ (P / 4 - δ : ℝ) := by
  obtain ⟨K, hard⟩ := (one_size_suffices κ size hard).2 P hP
  refine hard _ (fun _ => by positivity) ?_
  filter_upwards [eventually_rpow_le K hδ, eventually_gt_atTop 0] with n faint pos
  rw [sub_eq_neg_add, Real.rpow_add (Nat.cast_pos.2 pos)]
  exact mul_le_mul_of_nonneg_right faint (by positivity)

end CliqueToHypergraph
