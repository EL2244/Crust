import Shared.Algebra.Groups.Actions

/-!
# Permutations with prescribed values

Any `k` distinct points are sent to any `k` distinct points by exactly `(n - k)!` permutations. So the values of a
uniform permutation at distinct points are a uniform tuple of distinct points.
-/

open Finset Function Nat

variable {α ι : Type*}

namespace Equiv.Perm

/-- Finitely many constraints `σ (x i) = y i` have a solution if the `x i` and the `y i` repeat in the same pattern. -/
theorem exists_forall_apply_eq (s : Finset ι) {x y : ι → α} (h : ∀ i ∈ s, ∀ j ∈ s, x i = x j ↔ y i = y j) :
    ∃ σ : Perm α, ∀ i ∈ s, σ (x i) = y i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert a s _ ih =>
    obtain ⟨σ, hσ⟩ := ih fun i hi j hj => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    refine ⟨swap (σ (x a)) (y a) * σ, fun i hi => ?_⟩
    have hia := h i hi a (mem_insert_self a s)
    by_cases e : x i = x a
    · simp [e, hia.1 e]
    · have hs := hσ i ((mem_insert.1 hi).resolve_left fun e' => e (e' ▸ rfl))
      rw [mul_apply, swap_apply_of_ne_of_ne (σ.injective.ne e) (hs ▸ mt hia.2 e), hs]

/-- The symmetric group is `k`-transitive for every `k`. -/
instance isPretransitive_embedding [Finite ι] : MulAction.IsPretransitive (Perm α) (ι ↪ α) :=
  ⟨exists_smul_eq_embedding⟩

variable [Fintype α] [DecidableEq α]

/-- Exactly `(n - k)!` permutations send `k` given distinct points to `k` given distinct points. -/
theorem card_filter_forall_apply_eq [Fintype ι] {x y : ι → α} (hx : Injective x) (hy : Injective y)
    [DecidablePred fun σ : Perm α => ∀ i, σ (x i) = y i] :
    #{σ : Perm α | ∀ i, σ (x i) = y i} = (Fintype.card α - Fintype.card ι)! := by
  classical
  have hle := Fintype.card_le_of_injective x hx
  have h := MulAction.card_mul_card_filter_smul_eq (Perm α) (⟨x, hx⟩ : ι ↪ α) ⟨y, hy⟩
  have hpos : 0 < Fintype.card (ι ↪ α) := Fintype.card_pos_iff.2 ⟨⟨x, hx⟩⟩
  rw [Fintype.card_perm, ← factorial_mul_descFactorial hle, ← Fintype.card_embedding_eq, mul_comm] at h
  rw [← Nat.eq_of_mul_eq_mul_right hpos h]
  congr 1
  ext σ
  simp [DFunLike.ext_iff]

/-- The same count when constraints may be repeated: what matters is the number of distinct inputs. -/
theorem card_filter_forall_mem_apply_eq (s : Finset ι) {x y : ι → α} (h : ∀ i ∈ s, ∀ j ∈ s, x i = x j ↔ y i = y j)
    [DecidablePred fun σ : Perm α => ∀ i ∈ s, σ (x i) = y i] :
    #{σ : Perm α | ∀ i ∈ s, σ (x i) = y i} = (Fintype.card α - #(s.image x))! := by
  obtain ⟨τ, hτ⟩ := exists_forall_apply_eq s h
  rw [← Fintype.card_coe (s.image x),
    ← card_filter_forall_apply_eq Subtype.val_injective (τ.injective.comp Subtype.val_injective)]
  congr 1
  ext σ
  simp +contextual [hτ]

/-- Each tuple of distinct points is the image of `x` under `(n - k)!` permutations. -/
theorem sum_smul_embedding [Fintype ι] {M : Type*} [AddCommMonoid M] (x : ι ↪ α) (f : (ι ↪ α) → M) :
    ∑ σ : Perm α, f (σ • x) = (Fintype.card α - Fintype.card ι)! • ∑ y, f y := by
  classical
  rw [← sum_fiberwise univ fun σ : Perm α => σ • x, smul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← card_filter_forall_apply_eq x.injective y.injective, ← sum_const]
  refine sum_congr (by ext σ; simp [DFunLike.ext_iff]) fun σ hσ => ?_
  exact congrArg f (Embedding.ext (mem_filter.1 hσ).2)

theorem card_filter_apply_eq (a b : α) : #{σ : Perm α | σ a = b} = (Fintype.card α - 1)! := by
  simpa using card_filter_forall_mem_apply_eq {()} (x := fun _ => a) (y := fun _ => b) (by simp)

/-- The value of a uniform permutation at one point is uniform. -/
theorem sum_apply {M : Type*} [AddCommMonoid M] (a : α) (f : α → M) :
    ∑ σ : Perm α, f (σ a) = (Fintype.card α - 1)! • ∑ b, f b := by
  rw [← sum_fiberwise univ fun σ : Perm α => σ a, smul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← card_filter_apply_eq a b, ← sum_const]
  exact sum_congr rfl fun σ hσ => congrArg f (mem_filter.1 hσ).2

end Equiv.Perm
