import CliqueToHypergraph.Reduction.CliqueToTable
import CliqueToHypergraph.Reduction.Asymptotics
import CliqueToHypergraph.Table.Hypergraphs

/-!
# The theorems on hypergraphs

A solver for hypergraphs solves planted tables (`tableSolvable_of_findable`), and so it finds cliques
(`findable_of_tableSolvable`).
-/

noncomputable section

namespace CliqueToHypergraph

open Filter Topology

/-- Theorem 1.5 uses only cliques of size about `√(N / lg N)`. -/
theorem faintSetsAreHard_of_one_size {κ : ℕ → ℕ} (size : Tendsto (fun N => κ N / √(N / lg N)) atTop (𝓝 1))
    (hard : CliquesAreHard κ) : FaintSetsAreHard := by
  intro P _ δ hδ C
  obtain ⟨K, reduce⟩ := findable_of_tableSolvable P
  obtain ⟨N₀, hard⟩ := eventually_atTop.1 (hard ((C + 1) * K))
  have estimates : ∀ᶠ n : ℕ in atTop, N₀ + 1 ≤ n ∧ √(√n) ≤ (n : ℝ) ^ (1 / 3 : ℝ) ∧ √n / Real.log n ≤ n := by growth
  filter_upwards [eventually_sizes size K, eventually_rpow_le K hδ, estimates]
    with n ⟨α, N, hN, sizes, room, fades⟩ faint ⟨hn, rich, fits⟩ θ hθ s low high findable
  have pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have table : TableSolvable P n s θ (n ^ (C + 1)) 0.95 :=
    (tableSolvable_of_findable (Nat.cast_pos.1 ((Real.rpow_pos_of_pos pos _).trans_le low)) (rich.trans low)
      (Nat.cast_le.1 (high.trans fits)) findable).mono (Nat.pow_le_pow_right (by omega) (by omega))
  exact hard N (by omega) <| (reduce α θ _ n N _ s _ sizes (high.trans room) (hθ.trans (faint.trans fades))
    (Nat.le_self_pow (by omega) n) table).mono ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_left hN _)) (by norm_num)

/-- **Theorem 1.5.** -/
theorem clique_to_subhypergraph : CliqueToSubhypergraph := fun assumption =>
  faintSetsAreHard_of_one_size (κ := fun N => ⌊√(N / lg N)⌋₊ + 1) (by growth)
    (assumption _ (fun _ => Nat.succ_pos _) (by growth))

/-- **The extension of Theorem 1.5.** A small constant `α` will do, as for Theorem 1.3. -/
theorem clique_to_vanishing_bias : CliqueToVanishingBias := by
  intro assumption P _ θ faint s low little C
  obtain ⟨K, reduce⟩ := findable_of_tableSolvable P
  obtain ⟨ε, hε, hard⟩ := assumption.exists_constant ((C + 1) * K)
  obtain ⟨N₀, hard⟩ := eventually_atTop.1 hard
  obtain ⟨α, pos, small, tiny⟩ : ∃ α : ℝ, 0 < α ∧ α ≤ 1 / (K + 4) ∧ α ≤ (ε / 2) ^ 2 :=
    ⟨_, lt_min (by positivity) (by positivity), min_le_left _ _, min_le_right _ _⟩
  rw [le_div_iff₀ (by positivity)] at small
  have Kα : 0 ≤ K * α := by positivity
  have estimates : ∀ᶠ n : ℕ in atTop, N₀ + 1 ≤ n ∧ √(√n) ≤ (n : ℝ) ^ (1 / 3 : ℝ) ∧ 4 * K * lg (1 / α) ^ 2 ≤ lg n := by
    growth
  filter_upwards [estimates, low, little.bound (pow_pos pos 2),
    (continuous_abs.tendsto' 0 0 abs_zero).comp faint |>.eventually (ge_mem_nhds (fading_pos K (α ^ 2)))]
    with n ⟨hn, rich, large⟩ low high hθ findable
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)] at high
  have one : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have root : 1 ≤ √n := Real.one_le_sqrt.2 one
  have fits : (s n : ℝ) ≤ n := high.trans <|
    (mul_le_of_le_one_left (by linarith) (pow_le_one₀ pos.le (by linarith))).trans (Real.sqrt_le_self_iff.2 (.inr one))
  have table : TableSolvable P n (s n) (θ n) (n ^ (C + 1)) 0.95 :=
    (tableSolvable_of_findable (Nat.cast_pos.1 ((Real.rpow_pos_of_pos (by linarith) _).trans_le low)) (rich.trans low)
      (Nat.cast_le.1 fits) findable).mono (Nat.pow_le_pow_right (by omega) (by omega))
  have sizes : Sizes K (α ^ 2) n ⌈n / α⌉₊ ⌈√n⌉₊ := sizes_ceil pos (by linarith) (by linarith) (by omega) large
    ((mul_le_of_le_one_left (by linarith) (by linarith)).trans (Nat.le_ceil _)) (Nat.ceil_le_two_mul (by linarith))
  have hN := le_ceil_div pos (by linarith) n
  have clique : √n ≤ ε / 2 * √⌈n / α⌉₊ := Real.sqrt_le_iff.2 ⟨by positivity, by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact ((div_le_iff₀' pos).1 (Nat.le_ceil _)).trans (mul_le_mul_of_nonneg_right tiny (Nat.cast_nonneg _))⟩
  exact hard _ (le_trans (by omega) hN) _ (Nat.ceil_pos.2 (by linarith))
    (by linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg n)]) <|
      (reduce _ _ _ n _ _ _ _ sizes high hθ (Nat.le_self_pow (by omega) n) table).mono
        ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_left hN _)) (by norm_num)

end CliqueToHypergraph
