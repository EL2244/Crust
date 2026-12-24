import QuantumSponge.Circuit.Ranks

/-! # Numbering the values that are not in a database

A fresh answer of the permutation is one of the N − |J| values that `J` does not use. They are numbered in increasing order. Both
directions of this numbering are counts, so each takes one pass over the sorted database. -/

noncomputable section
namespace QuantumSponge.Circuit
open Finset
variable {κ : Type} (key : κ → ℕ) (T : Finset κ)

/-- The number of values below `n` that are not keys. -/
def freeBelow (n : ℕ) : ℕ := n - #(T.filter (key · < n))

/-- The value with the number `i`. -/
def nthFree (i : ℕ) : ℕ := i + #(T.filter fun k => freeBelow key T (key k) ≤ i)

variable {key T} {m n : ℕ}

theorem count_free_add (inj : Set.InjOn key T) (n : ℕ) : Nat.count (· ∉ T.image key) n + #(T.filter (key · < n)) = n := by
  have used : (T.filter (key · < n)).image key = (range n).filter (· ∈ T.image key) := by grind
  rw [Nat.count_eq_card_filter_range, ← card_image_of_injOn (inj.mono (filter_subset _ T)), used, add_comm,
    card_filter_add_card_filter_not, card_range]

theorem freeBelow_eq_count (inj : Set.InjOn key T) (n : ℕ) : freeBelow key T n = Nat.count (· ∉ T.image key) n :=
  Nat.sub_eq_of_eq_add (count_free_add inj n).symm

theorem freeBelow_lt_iff (inj : Set.InjOn key T) (free : ∀ k ∈ T, key k ≠ n) : freeBelow key T n < freeBelow key T m ↔ n < m := by
  rw [freeBelow_eq_count inj, freeBelow_eq_count inj]
  exact ⟨Nat.lt_of_count_lt_count, Nat.count_strict_mono (by simpa using free)⟩

theorem nthFree_freeBelow (inj : Set.InjOn key T) (free : ∀ k ∈ T, key k ≠ n) : nthFree key T (freeBelow key T n) = n := by
  have same : T.filter (fun k => freeBelow key T (key k) ≤ freeBelow key T n) = T.filter (key · < n) :=
    filter_congr fun k hk => by rw [← not_lt, freeBelow_lt_iff inj free]; have := free k hk; omega
  rw [nthFree, same, freeBelow_eq_count inj, count_free_add inj]

end QuantumSponge.Circuit
