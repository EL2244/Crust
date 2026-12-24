import ConstantDepthEncryption.SparseKeys.CandidateCircuits.Sampler
import Shared.LinearAlgebra.GrowthTactic

/-! # Tests of the definitions of Part III -/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Cryptography Filter Finset Matrix Real

/-- The hypothesis `IsLogSquared κ n` can always be met, and is met by exactly the two roundings of `log² n`. -/
theorem isLogSquared_iff {κ n : ℕ} : IsLogSquared κ n ↔ κ = ⌊logb 2 n ^ 2⌋₊ ∨ κ = ⌈logb 2 n ^ 2⌉₊ := by
  have nonneg := sq_nonneg (logb 2 n)
  rw [IsLogSquared, abs_sub_lt_iff, sub_lt_iff_lt_add', sub_lt_iff_lt_add']
  generalize logb 2 n ^ 2 = x at nonneg
  have below : κ < x + 1 ↔ κ < ⌈x⌉₊ + 1 := by rw [← Nat.ceil_add_one nonneg, Nat.lt_ceil]
  have above : x < κ + 1 ↔ ⌊x⌋₊ < κ + 1 := by rw [Nat.floor_lt nonneg, Nat.cast_succ]
  have := Nat.floor_le_ceil x
  have := Nat.ceil_le_floor_add_one x
  rw [below, above]
  omega

/-- Key generation in the block scheme conditions on an event that can happen. Its keys are exactly those of that event. -/
theorem mem_support_blockScheme_gen {w : ℕ} {P : Type} [Fintype P] [Nonempty P] [DecidableEq P] {keys} :
    keys ∈ (blockScheme w P).gen.support ↔ keys.1 *ᵥ regularVector keys.2 = 0 :=
  (Law.mem_support_cond (pr_unif_pos ⟨(0, keys.2), zero_mulVec _⟩)).trans (by simp)

/-- The sampler can output every vector with `κ` ones. By `hammingNorm_le_of_mem_sparseVector`, it never outputs more ones. -/
theorem mem_support_sparseVector {ℓ κ : ℕ} [NeZero κ] {k : Str ℓ} (weight : hammingNorm k = κ) :
    k ∈ (sparseVector ℓ κ).support := by
  -- Let every list consist of the places of the ones.
  let one : Fin κ ≃ {i // k i ≠ 0} := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_subtype, ← weight]; rfl)
  let list (j : Fin κ) : Fin (2 ^ Nat.clog 2 ℓ) := Fin.castLE (Nat.le_pow_clog one_lt_two ℓ) (one j)
  have distinct : list.Injective := (Fin.castLE_injective _).comp (Subtype.val_injective.comp one.injective)
  have listed (i : Fin ℓ) : InFirstList (fun _ => list) i ↔ k i ≠ 0 :=
    ⟨fun ⟨_, _, _, j, eq⟩ => (Fin.ext eq : (one j).1 = i) ▸ (one j).2,
      fun ne => ⟨0, nofun, distinct, one.symm ⟨i, ne⟩, by simp [list]⟩⟩
  rw [sparseVector_eq_inFirstList]
  refine mem_support_law.2 ⟨fun _ => list, funext fun i => ?_⟩
  rcases F2.eq_zero_or_one (k i) with eq | eq <;> simp [listed, eq]

/-- **The sparse-key assumption holds only because Eve is weak.** Statistically, `(A, A k)` is far from uniform: the sampler has
so few outputs that most vectors are not `A k` for any of them. -/
theorem sparseProduct_far_from_uniform :
    ∀ᶠ n : ℕ in atTop, ∀ κ, IsLogSquared κ n → 1 - 1 / n ≤ statDist (sparseProduct n n κ) (unif _) := by
  have few : ∀ᶠ n : ℕ in atTop, 2 ^ (Nat.clog 2 n * ⌈logb 2 n ^ 2⌉₊ * ⌈logb 2 n ^ 2⌉₊) * n ≤ 2 ^ n := by growth
  filter_upwards [few, eventually_gt_atTop 0] with n few pos κ rounded
  have small : κ ≤ ⌈logb 2 n ^ 2⌉₊ := by
    rcases isLogSquared_iff.1 rounded with rfl | rfl
    exacts [Nat.floor_le_ceil _, le_rfl]
  obtain ⟨sample, samples⟩ : ∃ sample : (Fin κ → Fin κ → Fin (2 ^ Nat.clog 2 n)) → Str n, sparseVector n κ = law sample :=
    ⟨_, rfl⟩
  let IsProduct (z : Matrix (Fin n) (Fin n) F2 × Str n) : Prop := ∃ coins, z.2 = z.1 *ᵥ sample coins
  have always : (sparseProduct n n κ).pr IsProduct = 1 := Law.pr_eq_one_iff.2 fun z mem => by
    obtain ⟨A, -, mem⟩ := Law.mem_support_bind.1 mem
    obtain ⟨k, sampled, rfl⟩ := Law.mem_support_map.1 mem
    obtain ⟨coins, rfl⟩ := mem_support_law.1 (samples ▸ sampled)
    exact ⟨coins, rfl⟩
  have each (k : Str n) : ((unif (Matrix (Fin n) (Fin n) F2 × Str n)).pr fun z => z.2 = z.1 *ᵥ k) ≤ 1 / 2 ^ n := by
    rw [unif_prod, Law.pr_bind]
    exact Law.ex_le_const _ fun A => (pr_unif_eq (A *ᵥ k)).trans_le (by simp)
  have seldom : (unif _).pr IsProduct ≤ 1 / n := by
    refine (Law.pr_exists_le_card_mul_const _ fun coins => each (sample coins)).trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul]
    exact_mod_cast le_trans (by gcongr) few
  linarith [(abs_le.1 (close_statDist (sparseProduct n n κ) (unif _) IsProduct)).2]

end ConstantDepthEncryption
