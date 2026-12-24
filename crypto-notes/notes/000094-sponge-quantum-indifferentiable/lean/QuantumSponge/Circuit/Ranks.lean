import Mathlib

/-! # The place of an item in a sorted list

A quantum memory must not show the order in which its records came, so a set is stored in the order of a key. -/

noncomputable section
namespace QuantumSponge.Circuit
open Finset
variable {κ : Type} (key : κ → ℕ) (T : Finset κ)

/-- The number of items of `T` that come before `k`. -/
def rank (k : κ) : ℕ := #(T.filter (key · < key k))

/-- The list of the numbers `f k`, in the order of the items, continued by zeros. -/
def column (f : κ → ℕ) (i : ℕ) : ℕ := ∑ k ∈ T, if rank key T k = i then f k else 0

variable {key T} {S T' : Finset κ} {k k' k₀ : κ}

theorem rank_le_card : rank key T k ≤ #T := card_filter_le _ _

theorem rank_lt_rank (hk : k ∈ T) : rank key T k < rank key T k' ↔ key k < key k' :=
  ⟨lt_imp_lt_of_le_imp_le fun le => card_le_card (monotone_filter_right T fun _ _ lt => lt.trans_le le), fun lt =>
    card_lt_card ⟨monotone_filter_right T fun _ _ h => h.trans lt, not_subset.2 ⟨k, mem_filter.2 ⟨hk, lt⟩, by simp⟩⟩⟩

theorem rank_inj (inj : Set.InjOn key T) (hk : k ∈ T) (hk' : k' ∈ T) : rank key T k = rank key T k' ↔ k = k' := by
  refine ⟨fun eq => inj hk hk' ?_, congrArg _⟩
  have := rank_lt_rank (key := key) (k' := k') hk
  have := rank_lt_rank (key := key) (k' := k) hk'
  omega

theorem rank_lt_of_initial (initial : ∀ k ∈ S, ∀ k' ∈ T, key k' < key k → k' ∈ S) (hk : k ∈ S) : rank key T k < #S :=
  card_lt_card ⟨fun k' h => initial k hk k' (mem_filter.1 h).1 (mem_filter.1 h).2, fun sub => lt_irrefl (key k) (mem_filter.1 (sub hk)).2⟩

theorem rank_lt_card (hk : k ∈ T) : rank key T k < #T := rank_lt_of_initial (fun _ _ _ h _ => h) hk

/-- The first items fill the first rows. -/
theorem image_rank (inj : Set.InjOn key T) (sub : S ⊆ T) (initial : ∀ k ∈ S, ∀ k' ∈ T, key k' < key k → k' ∈ S) :
    S.image (rank key T) = range #S :=
  eq_of_subset_of_card_le (image_subset_iff.2 fun _ hk => mem_range.2 (rank_lt_of_initial initial hk))
    (by rw [card_range, card_image_of_injOn fun _ hk _ hk' => (rank_inj inj (sub hk) (sub hk')).1])

theorem exists_rank (inj : Set.InjOn key T) {i : ℕ} (hi : i < #T) : ∃ k ∈ T, rank key T k = i :=
  mem_image.1 (by rw [image_rank inj (Subset.refl T) fun _ _ _ h _ => h]; exact mem_range.2 hi)

theorem sum_rank (inj : Set.InjOn key T) (sub : S ⊆ T) (initial : ∀ k ∈ S, ∀ k' ∈ T, key k' < key k → k' ∈ S) (a : ℕ → ℕ) :
    ∑ i ∈ range #S, a i = ∑ k ∈ S, a (rank key T k) := by
  rw [← image_rank inj sub initial, sum_image fun _ hk _ hk' => (rank_inj inj (sub hk) (sub hk')).1]

theorem column_rank (inj : Set.InjOn key T) (hk : k ∈ T) (f : κ → ℕ) : column key T f (rank key T k) = f k :=
  (sum_eq_single_of_mem k hk fun _ hk' ne => ite_eq_right (mt (rank_inj inj hk' hk).1 ne)).trans (ite_eq_left rfl)

theorem column_of_le {i : ℕ} (le : #T ≤ i) (f : κ → ℕ) : column key T f i = 0 :=
  sum_eq_zero fun _ hk => ite_eq_right ((rank_lt_card hk).trans_le le).ne

theorem column_cases (inj : Set.InjOn key T) (i : ℕ) :
    (#T ≤ i ∧ ∀ f, column key T f i = 0) ∨ ∃ k ∈ T, rank key T k = i ∧ ∀ f, column key T f i = f k := by
  rcases le_or_gt #T i with le | lt
  · exact .inl ⟨le, column_of_le le⟩
  · obtain ⟨k, hk, rfl⟩ := exists_rank inj lt
    exact .inr ⟨k, hk, rfl, column_rank inj hk⟩

variable [DecidableEq κ]

theorem card_change (same : ∀ k, k ≠ k₀ → (k ∈ T ↔ k ∈ T')) : #T' + (if k₀ ∈ T then 1 else 0) = #T + if k₀ ∈ T' then 1 else 0 := by
  have count (T : Finset κ) : #T = #(T.erase k₀) + if k₀ ∈ T then 1 else 0 := by
    split_ifs with h
    exacts [(card_erase_add_one h).symm, congrArg card (erase_eq_of_notMem h).symm]
  rw [count T, count T', show T.erase k₀ = T'.erase k₀ by grind, Nat.add_right_comm]

omit [DecidableEq κ] in
theorem rank_self_change (same : ∀ k, k ≠ k₀ → (k ∈ T ↔ k ∈ T')) : rank key T' k₀ = rank key T k₀ := congrArg card (by grind)

/-- When one item comes or goes, the later ones move by a row. -/
theorem rank_change (inj : Set.InjOn key T) (inj' : Set.InjOn key T') (same : ∀ k, k ≠ k₀ → (k ∈ T ↔ k ∈ T')) (hk : k ∈ T) (hk' : k ∈ T') :
    rank key T' k = if rank key T k < rank key T k₀ then rank key T k
      else rank key T k + (if k₀ ∈ T' then 1 else 0) - if k₀ ∈ T then 1 else 0 := by
  have count := card_change (T := T.filter (key · < key k)) (T' := T'.filter (key · < key k)) (k₀ := k₀)
    fun j ne => by simp only [mem_filter, same j ne]
  have tie (eq : key k₀ = key k) : k₀ ∈ T ↔ k₀ ∈ T' := ⟨fun h => inj h hk eq ▸ hk', fun h => inj' h hk' eq ▸ hk⟩
  simp only [rank_lt_rank hk]
  simp only [mem_filter] at count
  unfold rank
  by_cases h : k₀ ∈ T <;> by_cases h' : k₀ ∈ T' <;>
    simp only [h, h', true_and, false_and, ite_true, ite_false, iff_true, iff_false, not_true, imp_false] at count tie ⊢ <;>
    split_ifs at count ⊢ <;> omega

end QuantumSponge.Circuit
