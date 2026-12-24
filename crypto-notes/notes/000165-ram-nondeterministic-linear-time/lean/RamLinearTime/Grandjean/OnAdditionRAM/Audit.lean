import RamLinearTime.Programming.Transcript

/-! # Checking a transcript by sorting

When the steps are sorted by the cell that they access, and then by time, the last access to a cell stands right before the next one. So
the values in a transcript can be checked in constant time for each step. The sorted order need not be computed: it is guessed, together
with its inverse, and checked in the same pass. -/

namespace RamLinearTime.OnAdditionRAM

/-- Step `i` comes before step `j` in the order by cell and then by time. -/
def Before (cell : ℕ → ℕ) (i j : ℕ) : Prop := cell i < cell j ∨ cell i = cell j ∧ i < j

/-- The check at `k` that `order 0, …, order (t - 1)` are the first `t` steps in this order. -/
def SortedAt (cell : ℕ → ℕ) (t : ℕ) (order rank : ℕ → ℕ) (k : ℕ) : Prop :=
  order k < t ∧ rank k < t ∧ order (rank k) = k ∧ (k + 1 < t → Before cell (order k) (order (k + 1)))

theorem exists_sorted (cell : ℕ → ℕ) (t : ℕ) : ∃ order rank : ℕ → ℕ, ∀ k < t, SortedAt cell t order rank k := by
  let σ := Tuple.sort fun i : Fin t => cell i
  obtain ⟨mono, ties⟩ := (Tuple.eq_sort_iff (σ := σ)).1 rfl
  refine ⟨fun k => if lt : k < t then σ ⟨k, lt⟩ else 0, fun k => if lt : k < t then σ.symm ⟨k, lt⟩ else 0, fun k lt =>
    ⟨by simp [lt], by simp [lt], by simp [lt], fun next => ?_⟩⟩
  have adjacent : (⟨k, lt⟩ : Fin t) < ⟨k + 1, next⟩ := k.lt_succ_self
  simp only [lt, next, dite_eq_left]
  exact (mono adjacent.le).lt_or_eq.imp_right fun same => ⟨same, ties _ _ adjacent same⟩

variable {cell order rank s v : ℕ → ℕ} {t k : ℕ}

/-- In the sorted order, links join neighbours. -/
theorem link_iff_neighbours (sorted : ∀ k < t, SortedAt cell t order rank k) (lt : k < t) (i : ℕ) :
    Link cell i (order k) ↔ (0 < k ∧ cell (order (k - 1)) = cell (order k)) ∧ i = order (k - 1) := by
  have mono {a b : ℕ} (ab : a < b) (bt : b < t) : Before cell (order a) (order b) := by
    induction b, ab using Nat.le_induction with
    | base => exact (sorted a (by omega)).2.2.2 bt
    | succ b _ ih => have := (sorted b (by omega)).2.2.2 bt; have := ih (by omega); grind [Before]
  -- An earlier access to the same cell is the neighbour, or comes before it.
  have earlier (j) (early : j < order k) (same : cell j = cell (order k)) :
      0 < k ∧ cell (order (k - 1)) = cell (order k) ∧ j ≤ order (k - 1) := by
    obtain ⟨-, inside, eq, -⟩ := sorted j (early.trans (sorted k lt).1)
    have := @mono k (rank j)
    have := @mono (rank j) (k - 1)
    have := @mono (k - 1) k
    clear mono sorted
    grind [Before]
  have neighbour := @mono (k - 1) k
  clear mono sorted
  refine ⟨fun link => ?_, ?_⟩
  · have := earlier i link.1 link.2.1.symm
    have := link.2.2 (order (k - 1))
    grind [Before, Link]
  · rintro ⟨h, rfl⟩
    exact ⟨by grind [Before], h.2.symm, fun j _ early same => by have := earlier j early (same.trans h.2); omega⟩

/-- The check at `k` of the claim that, for `i < t`, step `i` of `A` starts in the state `s i` and finds the value `v i`. -/
def Audit (A : Automaton) (t : ℕ) (s v order rank : ℕ → ℕ) (k : ℕ) : Prop :=
  let cell (i : ℕ) := A.address i (s i)
  let last := order (k - 1)
  s 0 = 0 ∧ (k < t → s (k + 1) = A.next k (s k) (v k) ∧ SortedAt cell t order rank k ∧
    v (order k) = if 0 < k ∧ cell last = cell (order k) then A.store last (s last) (v last) else 0)

variable {A : Automaton}

/-- **A transcript that passes the audit is consistent.** -/
theorem consistent_of_audit (audit : ∀ k ≤ t, Audit A t s v order rank k) : A.Consistent s v t := by
  have sorted (k) (lt : k < t) := ((audit k lt.le).2 lt).2.1
  have value (k) (lt : k < t) := ((audit k lt.le).2 lt).2.2
  have place (j) (lt : j < t) : ∃ k < t, order k = j := ⟨_, (sorted j lt).2.1, (sorted j lt).2.2.1⟩
  refine ⟨(audit t le_rfl).1, fun i lt => ((audit i lt.le).2 lt).1, fun j lt first => ?_, fun j lt i link => ?_⟩ <;>
    obtain ⟨k, inside, rfl⟩ := place j lt
  · exact (value k inside).trans (ite_eq_right fun h => first _ ((link_iff_neighbours sorted inside _).2 ⟨h, rfl⟩).1 h.2)
  · obtain ⟨h, rfl⟩ := (link_iff_neighbours sorted inside i).1 link
    exact (value k inside).trans (ite_eq_left h)

/-- **The true transcript passes the audit.** -/
theorem audit_of_true (state : ∀ i ≤ t, s i = A.state i) (found : ∀ i < t, v i = A.found i)
    (sorted : ∀ k < t, SortedAt A.cell t order rank k) (k : ℕ) : Audit A t s v order rank k := by
  refine ⟨state 0 t.zero_le, fun lt => ⟨by rw [state _ lt, state k lt.le, found k lt, A.state_succ], ?_⟩⟩
  have cell (k) (lt : k < t) : A.address (order k) (s (order k)) = A.cell (order k) := congrArg _ (state _ (sorted k lt).1.le)
  obtain ⟨inside, rank_lt, inverse, before⟩ := sorted k lt
  have last := (sorted (k - 1) (by omega)).1
  refine ⟨⟨inside, rank_lt, inverse, fun next => by simpa only [Before, cell k lt, cell _ next] using before next⟩, ?_⟩
  simp only [cell k lt, cell (k - 1) (by omega)]
  rw [found _ inside, found _ last, state _ last.le]
  split_ifs with h
  · exact A.found_of_link ((link_iff_neighbours sorted lt _).2 ⟨h, rfl⟩)
  · refine A.found_of_first fun i early same => ?_
    obtain ⟨i', -, link⟩ := exists_link (cell := A.cell) early same
    exact h ((link_iff_neighbours sorted lt i').1 link).1

end RamLinearTime.OnAdditionRAM
