import SuperlinearShares.Selectors.Embedding
import SuperlinearShares.Selectors.Parameters

/-!
# The superlinear bound

Theorem 10.1 (a). Every subset of `Y` has a coin of its own, and the blocks fill half of `Y`.
-/

namespace SuperlinearShares

open Filter Finset Real

/-- The size of a block, when `48 ⌈log log m⌉` blocks share `m` parties. -/
def largeBlock (m : ℕ) : ℕ := m / (48 * loglog m)

/-- For large `m`, blocks of that size have the right proportions. -/
theorem eventually_proportions_largeBlock {η : ℝ} (pos : 0 < η) (le_one : η ≤ 1) :
    ∀ᶠ m : ℕ in atTop, Proportions η (4 ^ loglog m) (largeBlock m ^ (12 * loglog m)) := by
  filter_upwards [eventually_proportions pos le_one,
    show ∀ᶠ m in atTop, 0 < loglog m ∧ 0 < largeBlock m ∧ m ≤ largeBlock m ^ 4 by growth]
    with m proportions ⟨hℓ, hu, large⟩
  exact proportions _ hu (Nat.div_le_self _ _) (large.trans (Nat.pow_le_pow_left (Nat.le_self_pow (by omega) _) 4))

/-- For large `m`, some table needs shares of total entropy `Ω(γ² m² log m / log log m)`, for all the gaps `γ = 2⁻ʲ`
that `m` is large enough for. -/
theorem eventually_exists_hardTable : ∀ᶠ m : ℕ in atTop, ∃ f : Finset (Fin (2 * m)) → Bool, ∀ j < m,
    Proportions ((1 / 2) ^ j / 16) (4 ^ loglog m) (largeBlock m ^ (12 * loglog m)) →
      HardTable (12 * loglog m) f ((1 / 2) ^ j)
        (((1 / 2) ^ j) ^ 2 * (m ^ 2 * log (largeBlock m) / loglog m) / 6291456) := by
  classical
  filter_upwards [show ∀ᶠ m in atTop, 0 < m ∧ 0 < loglog m ∧ 0 < largeBlock m by growth] with m ⟨hm, hℓ, hu⟩
  have : NeZero m := ⟨hm.ne'⟩
  have never : CollidesAtMost (m := m) id 0 := fun s s' ne => (Law.pr_eq_zero _ fun Ξ => Ξ.entry_injective.ne ne).le
  obtain ⟨f, hard⟩ := exists_hardTable hℓ hu (Nat.mul_div_le _ _)
    {j ∈ range m | Proportions ((1 / 2) ^ j / 16) (4 ^ loglog m) (largeBlock m ^ (12 * loglog m))}
    (gap := fun j => (1 / 2) ^ j) (fun j hj => (mem_filter.1 hj).2)
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans
      ((sum_geometric_two_le m).trans (by norm_num))) never le_rfl (by norm_num)
  exact ⟨f, fun j hj proportions => hard j (mem_filter.2 ⟨mem_range.2 hj, proportions⟩)⟩

/-- **Theorem 10.1 (a).** -/
theorem superlinear_bound_with_errors : SuperlinearBoundWithErrors := by
  have log_two : 0 < log 2 := log_pos one_lt_two
  have quarter : Tendsto (fun n : ℕ => n / 4) atTop atTop := by growth
  have order : ∀ᶠ n : ℕ in atTop, log 2 / 32 * (n ^ 2 * log₂ n / log₂ (log₂ n)) ≤
      (n / 4 : ℕ) ^ 2 * log (largeBlock (n / 4)) / loglog (n / 4) := by growth
  have structures : ∀ᶠ n : ℕ in atTop, ∃ Γ : AccessStructure (Fin n), ∀ j < n / 4,
      Proportions ((1 / 2) ^ j / 16) (4 ^ loglog (n / 4)) (largeBlock (n / 4) ^ (12 * loglog (n / 4))) →
        NeedsInTotal Γ ((1 / 2) ^ j)
          (((1 / 2) ^ j) ^ 2 * ((n / 4 : ℕ) ^ 2 * log (largeBlock (n / 4)) / loglog (n / 4)) / 6291456) := by
    filter_upwards [quarter.eventually eventually_exists_hardTable] with n ⟨f, hard⟩
    obtain ⟨e⟩ : Nonempty (Party (n / 4) (2 * (n / 4)) ↪ Fin n) :=
      Function.Embedding.nonempty_of_card_le (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    refine ⟨(tableStructure _ (12 * loglog (n / 4)) f).pad e, fun j hj proportions =>
      (hard j hj proportions).needsInTotal (by positivity) e ∅ fun a b Z size => ?_⟩
    rw [← tableStructure_authorized_iff size, union_empty]
    simp only [AccessStructure.pad, e.injective.mem_finset_image, filter_univ_mem]
  obtain ⟨n₀, hard⟩ := eventually_atTop.1 structures
  have (n : ℕ) : Nonempty (AccessStructure (Fin n)) := ⟨.ofGraph ⊥⟩
  choose! Γ needs using hard
  refine ⟨Γ, log 2 / 32 / 6291456 / 4, by linarith, fun γ pos le_one => ?_⟩
  -- The gap `γ` is rounded down to a power of two.
  obtain ⟨j, below, above⟩ := exists_nat_pow_near_of_lt_one pos le_one (y := 1 / 2) (by norm_num) (by norm_num)
  have rounded : γ ^ 2 ≤ 4 * ((1 / 2) ^ (j + 1)) ^ 2 :=
    (pow_le_pow_left₀ pos.le above 2).trans_eq (by ring)
  filter_upwards [eventually_ge_atTop n₀, quarter.eventually_gt_atTop (j + 1), order,
    quarter.eventually (eventually_proportions_largeBlock (η := (1 / 2) ^ (j + 1) / 16) (by positivity) (by linarith))]
    with n hn hj order proportions δ ε hδ hε gap σ realizes
  refine le_trans ?_ (needs n hn _ hj proportions δ ε hδ hε (by linarith) σ realizes)
  have nonneg : (0 : ℝ) ≤ (n / 4 : ℕ) ^ 2 * log (largeBlock (n / 4)) / loglog (n / 4) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (log_natCast_nonneg _)) (Nat.cast_nonneg _)
  linarith [mul_le_mul_of_nonneg_left order (sq_nonneg γ), mul_le_mul_of_nonneg_right rounded nonneg]

end SuperlinearShares
