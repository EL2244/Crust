import EquivalenceEncryption.Rigidity.Modules.Weyr

/-! # The numbers `Δ` and `r` (Definition 10.1) -/

noncomputable section
namespace EquivalenceEncryption.Rigidity
open Module Polynomial Finset
open scoped Classical
variable {F V : Type} [Field F]

/-- `Δ = n² - μ · μ`. It is the dimension of the conjugacy class, and drops to 0 for a scalar. -/
def Δ (μ : Index F →₀ ℕ) : ℕ := (∑ ν ∈ μ.support, μ ν) ^ 2 - ∑ ν ∈ μ.support, μ ν * μ ν

/-- The number `r`: the least rank of `A - λ` over the algebraic closure, which is `n` minus the largest entry of `μ`. -/
def minRank (μ : Index F →₀ ℕ) : ℕ := ∑ ν ∈ μ.support, μ ν - μ.support.sup μ

variable [AddCommGroup V] [Module F V] [FiniteDimensional F V] (A : V →ₗ[F] V)

/-- The conjugacy class and the centralizer have complementary dimensions. -/
theorem Δ_add_homDim : Δ (weyr A) + homDim A A = finrank F V ^ 2 := by
  rw [homDim_eq_sum subset_rfl, ← sum_weyr (A := A) subset_rfl]
  refine Nat.sub_add_cancel ?_
  rw [sq, sum_mul]
  exact sum_le_sum fun ν mem => Nat.mul_le_mul_left _ (single_le_sum (fun _ _ => Nat.zero_le _) mem)

theorem sup_add_minRank : (weyr A).support.sup (weyr A) + minRank (weyr A) = finrank F V := by
  rw [← sum_weyr (A := A) subset_rfl]
  exact Nat.add_sub_cancel' (Finset.sup_le fun ν mem => single_le_sum (fun _ _ => Nat.zero_le _) mem)

theorem weyr_add_minRank_le (ν : Index F) : weyr A ν + minRank (weyr A) ≤ finrank F V := by
  rw [← sup_add_minRank A, Nat.add_le_add_iff_right]
  by_cases zero : weyr A ν = 0
  exacts [zero.trans_le (Nat.zero_le _), le_sup (f := weyr A) (Finsupp.mem_support_iff.2 zero)]

/-- The largest entry, `n - r`, is the dimension of an eigenspace. -/
theorem exists_largest_eigenspace : ∃ π, MonicIrreducible π ∧ weyr A (π, 0, 0) + minRank (weyr A) = finrank F V := by
  obtain ⟨ν, largest⟩ : ∃ ν, (weyr A).support.sup (weyr A) ≤ weyr A ν := by
    rcases (weyr A).support.eq_empty_or_nonempty with empty | nonempty
    · exact ⟨0, by simp [empty]⟩
    · exact (exists_mem_eq_sup _ nonempty (weyr A)).imp fun _ h => h.2.le
  obtain ⟨π, hπ, le⟩ := exists_le_weyr_first A ν
  exact ⟨π, hπ, (weyr_add_minRank_le A _).antisymm (by linarith [sup_add_minRank A])⟩

/-- If that eigenspace has more than half of the dimension, its eigenvalue has no conjugate, and so lies in the field. -/
theorem exists_eigenvalue (small : 2 * minRank (weyr A) < finrank F V) :
    ∃ c : F, nullity A (X - C c) + minRank (weyr A) = finrank F V := by
  obtain ⟨π, hπ, largest⟩ := exists_largest_eigenspace A
  have kernel := weyr_first_mul_natDegree A hπ
  have linear : π.natDegree = 1 := by
    by_contra ne
    have := Nat.mul_le_mul_left (weyr A (π, 0, 0)) (show 2 ≤ π.natDegree by have := hπ.natDegree_pos; omega)
    linarith [rank_add_nullity A π, Nat.zero_le (finrank F (LinearMap.range (aeval A π)))]
  refine ⟨-π.coeff 0, ?_⟩
  rw [map_neg, sub_neg_eq_add, ← hπ.monic.eq_X_add_C linear, ← kernel, linear, mul_one, largest]

theorem minRank_lt (pos : 0 < finrank F V) : minRank (weyr A) < finrank F V := by
  obtain ⟨ν, mem⟩ := nonempty_of_sum_ne_zero ((sum_weyr (A := A) subset_rfl).trans_ne pos.ne')
  linarith [weyr_add_minRank_le A ν, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 mem)]

/-- Only a scalar has `r = 0`. -/
theorem exists_scalar_of_minRank_eq_zero (pos : 0 < finrank F V) (zero : minRank (weyr A) = 0) : ∃ c : F, ∀ v, A v = c • v := by
  obtain ⟨c, all⟩ := exists_eigenvalue A (by omega)
  have rank : finrank F (LinearMap.range (aeval A (X - C c))) = 0 := by linarith [rank_add_nullity A (X - C c)]
  rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot, map_sub, aeval_X, sub_eq_zero] at rank
  exact ⟨c, fun v => (LinearMap.congr_fun rank v).trans (aeval_C_apply c v)⟩

/-- **Equation (10.2),** in the form that the union bound uses: `max 2 r * (n - 1) ≤ Δ` when `r ≠ 0`. -/
theorem le_Δ (nonscalar : minRank (weyr A) ≠ 0) : max 2 (minRank (weyr A)) * (finrank F V - 1) ≤ Δ (weyr A) := by
  obtain ⟨π, -, largest⟩ := exists_largest_eigenspace A
  obtain ⟨Z, mem, all⟩ : ∃ Z, (π, 0, 0) ∈ Z ∧ (weyr A).support ⊆ Z := ⟨_, mem_insert_self _ _, subset_insert _ _⟩
  have others : ∑ ν ∈ Z.erase (π, 0, 0), weyr A ν = minRank (weyr A) := by linarith [add_sum_erase Z (weyr A) mem, sum_weyr all]
  -- If the other entries are at most `b`, their squares add up to at most `r b`.
  have bound (b : ℕ) (le : ∀ ν ∈ Z.erase (π, 0, 0), weyr A ν ≤ b) :
      finrank F V ^ 2 ≤ Δ (weyr A) + (weyr A (π, 0, 0) * weyr A (π, 0, 0) + minRank (weyr A) * b) := by
    rw [← Δ_add_homDim A, homDim_eq_sum all, ← add_sum_erase _ _ mem, ← others, sum_mul]
    gcongr with ν hν
    exact le ν hν
  rcases Nat.lt_or_ge (minRank (weyr A)) 2 with lt | ge
  · have one : minRank (weyr A) = 1 := by omega
    have le := bound 1 fun ν hν => (single_le_sum (fun _ _ => Nat.zero_le _) hν).trans (others.trans one).le
    rw [← largest, one] at le ⊢
    rw [Nat.add_sub_cancel, max_eq_left one_le_two]
    linarith
  · have le := bound (weyr A (π, 0, 0)) fun ν _ => by linarith [weyr_add_minRank_le A ν]
    rw [max_eq_right ge]
    refine (Nat.mul_le_mul_left _ (Nat.sub_le _ 1)).trans ?_
    rw [← largest] at le ⊢
    linarith

/-- The Weyr characteristic of a matrix, which acts on rows. -/
abbrev weyrOf {n : ℕ} (N : Matrix (Fin n) (Fin n) F) : Index F →₀ ℕ := weyr N.vecMulLinear

end EquivalenceEncryption.Rigidity
