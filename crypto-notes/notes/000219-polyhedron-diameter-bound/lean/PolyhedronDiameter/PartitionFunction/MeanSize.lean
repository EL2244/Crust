import PolyhedronDiameter.PartitionFunction

/-!
# The mean size of a random face is at most Φ (Lemma 6.3)

A random face of `K` is `T` with probability `(∏ x ∈ T, w x) / Z K w`. Expectations are written as sums, with the
denominator `Z K w` cleared.
-/

namespace PolyhedronDiameter
open Finset Real

variable {V : Type*} [Fintype V] [DecidableEq V] {K : Family V} {w σ μ : V → ℝ}

/-- A weighted sum over the faces that contain `x` is a sum over the link of `x`. -/
theorem sum_containing (K : Family V) (w : V → ℝ) (x : V) (f : ℕ → ℝ) :
    ∑ U ∈ K with x ∈ U, f #U * ∏ y ∈ U, w y = w x * ∑ U ∈ link K {x}, f (#U + 1) * ∏ y ∈ U, w y := by
  simp only [← sum_link, singleton_subset_iff, mul_sum, sdiff_singleton_eq_erase]
  refine sum_congr rfl fun U hU => ?_
  rw [card_erase_add_one (mem_filter.1 hU).2, ← mul_prod_erase U w (mem_filter.1 hU).2]
  ring

/-- So a random face contains `x` with probability `w x * Z (link K {x}) w / Z K w`. -/
theorem Z_containing (K : Family V) (w : V → ℝ) (x : V) : Z {U ∈ K | x ∈ U} w = w x * Z (link K {x}) w := by
  simpa only [one_mul, Z] using sum_containing K w x fun _ => 1

/-- **Lemma 6.3.** -/
theorem IsComplex.mean_size_le (hK : IsComplex K) (hw : 0 ≤ w) : ∑ U ∈ K, (#U : ℝ) * ∏ x ∈ U, w x ≤ Z K w * Φ K w := by
  induction K using Finset.strongInduction with | H K ih => ?_
  by_cases! element : ∀ U ∈ K, U = ∅
  · rw [sum_eq_zero fun U hU => by simp [element U hU]]
    exact mul_nonneg (Z_nonneg K hw) (hK.Φ_nonneg hw)
  obtain ⟨x, hx⟩ : ∃ x, {x} ∈ K := by
    obtain ⟨U, hU, x, hx⟩ := element
    exact ⟨x, hK.subset_mem (singleton_subset_iff.2 hx) hU⟩
  -- Split the faces into those that omit `x` and those that come from its link.
  obtain ⟨K₀, e⟩ : ∃ K₀, K₀ = K.nonMemberSubfamily x := ⟨_, rfl⟩
  have mem {U} : U ∈ K₀ ↔ U ∈ K ∧ x ∉ U := by rw [e, mem_nonMemberSubfamily]
  have h₀ : IsComplex K₀ := ⟨mem.2 ⟨hK.empty_mem, notMem_empty x⟩, e ▸ hK.isLowerSet.nonMemberSubfamily⟩
  have h₁ := hK.link hx
  have lt : K₀ ⊂ K := ⟨fun _ hU => (mem.1 hU).1, fun le => (mem.1 (le hx)).2 (mem_singleton_self x)⟩
  have le : link K {x} ⊆ K₀ := fun U hU => mem.2 ⟨hK.link_subset _ hU, disjoint_singleton_right.1 (mem_link.1 hU).1⟩
  have split : Z K w = w x * Z (link K {x}) w + Z K₀ w := by
    rw [← Z_containing, e, nonMemberSubfamily, Z, Z, Z, sum_filter_add_sum_filter_not]
  have mean₁ := (ih _ (lt_of_le_of_lt le lt) h₁).trans (mul_le_mul_of_nonneg_left (h₁.Φ_mono le hw) (Z_nonneg _ hw))
  -- The chance of containing `x` is at most the amount by which `x` raises Φ.
  have gain : Z K w * (Φ K₀ w - Φ K w) ≤ Z K₀ w - Z K w := by
    have pos := hK.Z_pos hw
    have := log_le_sub_one_of_pos (div_pos (h₀.Z_pos hw) pos)
    rwa [log_div (h₀.Z_pos hw).ne' pos.ne', div_sub_one pos.ne', le_div_iff₀' pos] at this
  calc ∑ U ∈ K, (#U : ℝ) * ∏ y ∈ U, w y
      = w x * (∑ U ∈ link K {x}, (#U : ℝ) * ∏ y ∈ U, w y + Z (link K {x}) w) + ∑ U ∈ K₀, (#U : ℝ) * ∏ y ∈ U, w y := by
        rw [← sum_filter_add_sum_filter_not K (x ∈ ·), sum_containing K w x Nat.cast, e, nonMemberSubfamily]
        simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, sum_add_distrib, Z]
    _ ≤ w x * (Z (link K {x}) w * Φ K₀ w + Z (link K {x}) w) + Z K₀ w * Φ K₀ w :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add mean₁ le_rfl) (hw x)) (ih _ lt h₀)
    _ = Z K w * Φ K₀ w + (Z K w - Z K₀ w) := by rw [split]; ring
    _ ≤ Z K w * Φ K w := by linarith

/-- The mean size is the sum of the probabilities of the elements. -/
theorem sum_marginals (K : Family V) (w : V → ℝ) :
    ∑ x, w x * Z (link K {x}) w = ∑ U ∈ K, (#U : ℝ) * ∏ x ∈ U, w x := by
  simp only [← Z_containing]
  simp only [Z, sum_filter]
  rw [sum_comm]
  simp

/-- Lemma 6.3 for a part of a random face. If the weights are `σ + μ`, the part that is owed to `μ` has mean size at most
`Φ K μ`. Indeed, once the other part `T` is known, it is a random face of the link of `T`. -/
theorem IsComplex.mean_part_le (hK : IsComplex K) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) :
    ∑ x, μ x * Z (link K {x}) (σ + μ) ≤ Z K (σ + μ) * Φ K μ := by
  have given (T : Finset V) : ∑ x, μ x * Z (link (link K T) {x}) μ ≤ Z (link K T) μ * Φ K μ := by
    rw [sum_marginals]
    by_cases hT : T ∈ K
    · exact ((hK.link hT).mean_size_le hμ).trans
        (mul_le_mul_of_nonneg_left ((hK.link hT).Φ_mono (hK.link_subset T) hμ) (Z_nonneg _ hμ))
    · simp [hK.link_eq_empty hT]
  calc ∑ x, μ x * Z (link K {x}) (σ + μ) = ∑ T : Finset V, (∏ y ∈ T, σ y) * ∑ x, μ x * Z (link (link K T) {x}) μ := by
        simp only [Z_add, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun T _ => sum_congr rfl fun x _ => by rw [link_comm, mul_left_comm]
    _ ≤ ∑ T : Finset V, (∏ y ∈ T, σ y) * (Z (link K T) μ * Φ K μ) :=
        sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (given T) (weight_nonneg hσ T)
    _ = _ := by simp only [Z_add, sum_mul, mul_assoc]

end PolyhedronDiameter
