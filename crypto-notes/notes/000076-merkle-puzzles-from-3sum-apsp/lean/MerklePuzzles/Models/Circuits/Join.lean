import MerklePuzzles.Models.Circuits.Sorting

/-!
# Looking up many keys at once (Fact 8.5)

Sort the queries together with the records, form partial sums of the values, and sort back. This gives every query the
total value of the records with a smaller key. The difference of the totals for a query and for its successor belongs
to the records with an equal key.

The paper copies each record to the queries that follow it. Adding the values up instead gives the lookup and the count
of Fact 8.5 at once.
-/

noncomputable section
namespace MerklePuzzles.Circuits
open Finset

section Correctness
variable {r b n m k : ℕ} {key value : ℕ → ℕ}

theorem sum_sortBy_lt {i : ℕ} (hi : i ≤ 2 ^ r) : ∑ k ∈ range i, sortBy n b key value k < 2 ^ (r + b) :=
  calc ∑ k ∈ range i, sortBy n b key value k
    _ ≤ ∑ _k ∈ range i, (2 ^ b - 1) := sum_le_sum fun k _ => Nat.le_sub_one_of_lt (sortBy_lt k)
    _ ≤ 2 ^ r * (2 ^ b - 1) := by simpa using Nat.mul_le_mul_right (2 ^ b - 1) hi
    _ < _ := pow_add 2 r b ▸ Nat.mul_lt_mul_of_pos_left (Nat.sub_lt b.two_pow_pos one_pos) r.two_pow_pos

/-- Sort `n ≤ 2 ^ r` items by key, form partial sums, and sort back. -/
def sumBelow (n r b : ℕ) (key value : ℕ → ℕ) : ℕ → ℕ :=
  sortBy n (r + b) (sortBy n r key id) fun i => ∑ k ∈ range i, sortBy n b key value k

/-- Each item gets the total value of the items with a smaller key. -/
theorem sumBelow_eq (few : n ≤ 2 ^ r) (distinct : Function.Injective fun k : Fin n => key k)
    (lt : ∀ k < n, value k < 2 ^ b) (k : Fin n) :
    sumBelow n r b key value k = ∑ l ∈ range n, if key l < key k then value l else 0 := by
  obtain ⟨σ, sorted⟩ : ∃ σ : Equiv.Perm (Fin n), StrictMono fun i => key (σ i) :=
    ⟨_, (Tuple.monotone_sort fun k : Fin n => key k).strictMono_of_injective (distinct.comp (Equiv.injective _))⟩
  -- Sorting the places by the keys writes down the permutation `σ`, and sorting by these places undoes it.
  have back : StrictMono fun k => sortBy n r key id (σ.symm k) := by
    simpa only [sortBy_eq (value := id) σ sorted fun _ h => h.trans_le few, σ.apply_symm_apply, id]
      using Fin.val_strictMono
  obtain ⟨i, rfl⟩ := σ.surjective k
  have earlier : range i = {l ∈ range n | l < i.val} := by grind
  rw [sumBelow, sortBy_eq σ.symm back fun _ h => sum_sortBy_lt (h.le.trans few), σ.symm_apply_apply, earlier,
    sum_filter, sum_range, sum_range]
  exact Fintype.sum_equiv σ _ _ fun l => if_congr sorted.lt_iff_lt.symm (sortBy_eq σ sorted lt l) rfl

/-- The `m` queries are listed before the `m` records, and equal keys are ordered by their place. -/
def totalBelow (m r b : ℕ) (key value query : ℕ → ℕ) : ℕ → ℕ :=
  sumBelow (m + m) r b (fun k => (if k < m then query k else key (k - m)) * 2 ^ r + k)
    fun k => if k < m then 0 else value (k - m)

/-- Each query gets the total value of the records with a smaller key. -/
theorem totalBelow_eq {query : ℕ → ℕ} (few : m + m ≤ 2 ^ r) (lt : ∀ k, value k < 2 ^ b) (hk : k < m) :
    totalBelow m r b key value query k = ∑ l ∈ range m, if key l < query k then value l else 0 := by
  refine (sumBelow_eq few (fun k l same => Fin.ext ?_) (fun k _ => ?_) ⟨k, by omega⟩).trans ?_
  · have place (x : ℕ) (k : Fin (m + m)) : (x * 2 ^ r + k) % 2 ^ r = k := Nat.mul_add_mod_of_lt (k.2.trans_le few)
    exact (place _ k).symm.trans ((congrArg (· % 2 ^ r) same).trans (place _ l))
  · split
    exacts [b.two_pow_pos, lt _]
  dsimp only
  rw [sum_range_add, sum_eq_zero fun l hl => by simp [mem_range.1 hl], zero_add]
  refine sum_congr rfl fun l hl => ?_
  rw [mem_range] at hl
  refine if_congr ((pack_lt_pack (by omega) (by omega)).trans ?_) (by simp) rfl
  rw [ite_eq_right (by omega), ite_eq_left hk, Nat.add_sub_cancel_left]
  omega

end Correctness

/-! ## The size of the circuit -/

namespace Steps
variable {Γ : Type} {A : Set (Γ → ℕ)} {w s r b c m n : ℕ} {key value query : Γ → ℕ → ℕ}

theorem sumBelow (hk : Steps w A s (entries n key)) (hv : Steps w A 0 (entries n value)) (few : n ≤ 2 ^ r)
    (key_lt : ∀ k < n, ∀ γ, key γ k < 2 ^ c) (value_lt : ∀ k < n, ∀ γ, value γ k < 2 ^ b) (room : c + r + r + b ≤ w) :
    Steps w A (2 * s + 4 * sortSteps n r) (entries n fun γ => sumBelow n r b (key γ) (value γ)) := by
  have places : Steps w A 0 (entries n fun _ => id) :=
    array (s := 0) fun i hi => const (hi.trans_le (few.trans (Nat.pow_le_pow_right two_pos (by omega))))
  have sums := (hk.sortBy hv few key_lt value_lt (by omega)).partialSums
    fun γ i hi => (sum_sortBy_lt (hi.trans few)).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  refine ((hk.sortBy (b := r) places few key_lt (fun _ h _ => h.trans_le few) (by omega)).sortBy sums few
    (fun i _ _ => sortBy_lt i) (fun _ hi _ => sum_sortBy_lt (hi.le.trans few)) (by omega)).mono ?_
  unfold sortSteps
  omega

theorem totalBelow (hk : ∀ i, (fun γ => key γ i) ∈ A) (hv : ∀ i, (fun γ => value γ i) ∈ A)
    (hq : ∀ i, Steps w A 3 {fun γ => query γ i}) (fit : Fit b A) (query_le : ∀ i γ, query γ i ≤ 2 ^ b)
    (few : m + m ≤ 2 ^ r) (room : 2 * b + 3 * r + 1 ≤ w) :
    Steps w A (8 * sortSteps (m + m) r) (entries (m + m) fun γ => totalBelow m r b (key γ) (value γ) (query γ)) := by
  have key_lt (k : ℕ) (γ : Γ) : (if k < m then query γ k else key γ (k - m)) < 2 ^ (b + 1) := by
    have := query_le k γ
    have := fit _ (hk (k - m)) γ
    split <;> omega
  refine (sumBelow (c := b + 1 + r) (array (s := 6) fun k lt => ?_) (array (s := 0) fun k _ => ?_) few
    (fun k lt γ => pack_lt (key_lt k γ) (lt.trans_le few)) (fun k _ γ => ?_) (by omega)).mono
    (by unfold sortSteps; omega)
  · refine pack (s := 3) ?_ (const (lt.trans_le (few.trans (Nat.pow_le_pow_right two_pos (by omega)))))
      (key_lt k) (fun _ => lt.trans_le few) (by omega)
    split
    exacts [hq k, (of_mem (hk _)).mono (by omega)]
  · split
    exacts [const w.two_pow_pos, of_mem (hv _)]
  · split
    exacts [b.two_pow_pos, fit _ (hv _) γ]

/-- **Fact 8.5.** With numbers of `b` bits, `m` queries to `m` records take `O(m log² m)` steps. -/
theorem join (hk : ∀ i, (fun γ => key γ i) ∈ A) (hv : ∀ i, (fun γ => value γ i) ∈ A)
    (hq : ∀ i, (fun γ => query γ i) ∈ A) (fit : Fit b A) (few : m + m ≤ 2 ^ r) (room : 2 * b + 3 * r + 1 ≤ w) :
    Steps w A (17 * sortSteps (m + m) r)
      (entries m fun γ i => ∑ k ∈ range m, if key γ k = query γ i then value γ k else 0) := by
  have lt : 2 ^ b < 2 ^ w := Nat.pow_lt_pow_right one_lt_two (by omega)
  have below (e : ℕ) (he : e ≤ 1) : Steps w A (8 * sortSteps (m + m) r)
      (entries m fun γ i => ∑ k ∈ range m, if key γ k < query γ i + e then value γ k else 0) := by
    have le (i : ℕ) (γ : Γ) : query γ i + e ≤ 2 ^ b := by have := fit _ (hq i) γ; omega
    refine (totalBelow (query := fun γ i => query γ i + e) hk hv (fun i => (of_mem (hq i)).add
      (const (by have := b.two_pow_pos; omega)) fun γ => (le i γ).trans_lt lt) fit le few room).subset ?_
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, by omega, funext fun γ =>
      (totalBelow_eq (query := fun i => query γ i + e) few (fun k => fit _ (hv k) γ) hi).symm⟩
  refine ((below 1 le_rfl).zip (below 0 zero_le_one) fun i _ _ upper lower => (upper.sub lower).congr fun γ => ?_).mono
    (by unfold sortSteps; omega)
  refine Nat.sub_eq_of_eq_add ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun k _ => by split_ifs <;> omega

end Steps
end MerklePuzzles.Circuits
