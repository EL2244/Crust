import Mathlib

/-! # Sums of few members of a set -/

namespace SumsOfProducts

open Set Pointwise

section AddCommMonoid

variable {M M' ι : Type*} [AddCommMonoid M] [AddCommMonoid M'] {N N' : ℕ} {S S' : Set M} {x y : M}

/-- The sums of at most `N` members of `S`, with repetitions. This is the `N`-fold sumset of `S ∪ {0}`. -/
def sumsOf (N : ℕ) (S : Set M) : Set M := N • insert 0 S

@[simp] theorem sumsOf_zero : sumsOf 0 S = {0} := rfl

theorem zero_mem_sumsOf : 0 ∈ sumsOf N S := zero_mem_nsmul (mem_insert 0 S)

theorem subset_sumsOf (hN : 0 < N) : S ⊆ sumsOf N S := (subset_insert 0 S).trans (subset_nsmul (mem_insert 0 S) hN.ne')

@[gcongr] theorem sumsOf_mono (hN : N ≤ N') (hS : S ⊆ S') : sumsOf N S ⊆ sumsOf N' S' :=
  nsmul_subset_nsmul (insert_subset_insert hS) (mem_insert 0 S') hN

theorem add_mem_sumsOf (hx : x ∈ sumsOf N S) (hy : y ∈ sumsOf N' S) : x + y ∈ sumsOf (N + N') S := by
  rw [sumsOf, add_nsmul]
  exact add_mem_add hx hy

theorem sum_mem_sumsOf_mul {s : Finset ι} {g : ι → M} (h : ∀ i ∈ s, g i ∈ sumsOf N S) :
    ∑ i ∈ s, g i ∈ sumsOf (s.card * N) S := by
  rw [sumsOf, mul_nsmul', ← Finset.sum_const]
  exact finsetSum_mem_finsetSum _ _ _ h

theorem sum_mem_sumsOf {s : Finset ι} {g : ι → M} (hs : s.card ≤ N) (h : ∀ i ∈ s, g i ∈ S) :
    ∑ i ∈ s, g i ∈ sumsOf N S :=
  sumsOf_mono (by simpa using hs) le_rfl (sum_mem_sumsOf_mul fun i hi => subset_sumsOf Nat.one_pos (h i hi))

/-- If zero is allowed as a term, the sum can be given exactly `N` terms. -/
theorem exists_terms_of_zero_mem (h0 : 0 ∈ S) (hx : x ∈ sumsOf N S) :
    ∃ g : Fin N → M, (∀ i, g i ∈ S) ∧ ∑ i, g i = x := by
  rwa [sumsOf, insert_eq_of_mem h0, mem_nsmul_iff_sum] at hx

/-- A short sum, with its terms numbered. -/
theorem exists_terms (hx : x ∈ sumsOf N S) : ∃ n ≤ N, ∃ g : Fin n → M, (∀ i, g i ∈ S) ∧ ∑ i, g i = x := by
  induction N generalizing x with
  | zero => exact ⟨0, le_rfl, Fin.elim0, by simpa [eq_comm] using hx⟩
  | succ N ih =>
    rw [sumsOf, succ_nsmul'] at hx
    obtain ⟨a, ha, y, hy, rfl⟩ := mem_add.1 hx
    obtain ⟨n, hn, g, mem, rfl⟩ := ih hy
    obtain rfl | ha := ha
    · exact ⟨n, by omega, g, mem, (zero_add _).symm⟩
    · exact ⟨n + 1, by omega, Fin.cons a g, Fin.cases ha mem, Fin.sum_cons a g⟩

/-- An additive map that sends each member of `S` to a short sum sends each short sum to a short sum. -/
theorem map_mem_sumsOf {T : Set M'} (φ : M →+ M') (hx : x ∈ sumsOf N S) (h : ∀ a ∈ S, φ a ∈ sumsOf N' T) :
    φ x ∈ sumsOf (N * N') T := by
  obtain ⟨n, hn, g, mem, rfl⟩ := exists_terms hx
  rw [map_sum]
  exact sumsOf_mono (by simpa using Nat.mul_le_mul_right N' hn) le_rfl (sum_mem_sumsOf_mul fun i _ => h _ (mem i))

theorem sumsOf_trans (hx : x ∈ sumsOf N S) (h : S ⊆ sumsOf N' S') : x ∈ sumsOf (N * N') S' :=
  map_mem_sumsOf (AddMonoidHom.id M) hx h

theorem sumsOf_subset_submodule {R : Type*} [Semiring R] [Module R M] {V : Submodule R M} (h : S ⊆ V) :
    sumsOf N S ⊆ V := fun _ hx => by
  obtain ⟨n, -, g, mem, rfl⟩ := exists_terms hx
  exact V.sum_mem fun i _ => h (mem i)

end AddCommMonoid

theorem mul_mem_sumsOf {R : Type*} [Semiring R] {N N' : ℕ} {S S' T : Set R} {x y : R} (hx : x ∈ sumsOf N S)
    (hy : y ∈ sumsOf N' S') (h : ∀ a ∈ S, ∀ b ∈ S', a * b ∈ T) : x * y ∈ sumsOf (N * N') T :=
  map_mem_sumsOf (AddMonoidHom.mulRight y) hx fun a ha =>
    mul_one N' ▸ map_mem_sumsOf (AddMonoidHom.mulLeft a) hy fun b hb => subset_sumsOf Nat.one_pos (h a ha b hb)

end SumsOfProducts
