import QuantumSponge.Circuit.Held
import QuantumSponge.Circuit.Ranks

/-! # Working on a sorted list

The items of a finite set fill the first rows, in the order of their keys. Sums and searches take one pass, adding or removing an
item shifts the later rows, and a subset is gathered by sorting. -/

noncomputable section
namespace QuantumSponge.Circuit
open Complexity Finset
variable {P : Type} [Scale P] {X α ι : P → Type} [∀ p, Bits (α p)] (e : ∀ p, X p → α p) (key : ∀ p, ι p → ℕ)
  (T : ∀ p, X p → Finset (ι p))

def inOrder (p : P) (x : X p) (k : ι p) (i : ℕ) : Prop := k ∈ T p x ∧ rank (key p) (T p x) k = i

/-- The set `T x` fits into the rows, and its size is known. -/
structure Listed : Prop where
  inj : ∀ p x, Set.InjOn (key p) (T p x)
  small : ∀ p x, #(T p x) ≤ rows p
  card : Scalar e fun p x => #(T p x)

variable {e key T} {T' : ∀ p, X p → Finset (ι p)} {f g : ∀ p, X p → ι p → ℕ} {Q : ∀ p, X p → ι p → Prop} {q : ∀ p, X p → ι p}

theorem held_rank : Held e (inOrder key T) fun p x k => rank (key p) (T p x) k := ⟨_, .index, fun _ _ _ _ _ h => h.2.symm⟩

theorem sum_flag {κ : Type} (S : Finset κ) (Q : κ → Prop) [DecidablePred Q] : ∑ k ∈ S, flag (Q k) = #(S.filter Q) := by
  simp only [card_filter, flag_eq]

theorem sum_flag_pos {κ : Type} (S : Finset κ) (Q : κ → Prop) : 0 < ∑ k ∈ S, flag (Q k) ↔ ∃ k ∈ S, Q k := by
  classical
  rw [sum_flag, card_pos, filter_nonempty_iff]

theorem Held.ofColumn (inj : ∀ p x, Set.InjOn (key p) (T p x)) (h : Held e byIndex fun p x => column (key p) (T p x) (f p x)) :
    Held e (inOrder key T) f := ⟨_, h.arr, fun p x _ _ _ h => h.2 ▸ column_rank (inj p x) h.1 _⟩

namespace Listed
variable (L : Listed e key T)
include L

theorem rank_le (p x) (k : ι p) : rank (key p) (T p x) k ≤ rows p := rank_le_card.trans (L.small p x)

theorem column (hf : Held e (inOrder key T) f) : Held e byIndex fun p x => column (key p) (T p x) (f p x) := by
  obtain ⟨a, ha, eq⟩ := hf
  refine ((Arr.index.held.lt L.card.spread).ite ha.held (.numeral 0)).congr fun p x i => ?_
  rcases column_cases (L.inj p x) i with ⟨le, value⟩ | ⟨k, hk, rfl, value⟩
  · rw [ite_eq_right (not_lt.2 le), value]
  · rw [ite_eq_left (rank_lt_card hk), value, eq p x k _ (L.rank_le p x k) ⟨hk, rfl⟩]

theorem sum (hf : Held e (inOrder key T) f) : Scalar e fun p x => ∑ k ∈ T p x, f p x k :=
  ((L.column hf).prefixSums.lookup L.card L.small).congr fun p x _ =>
    (sum_rank (L.inj p x) (Subset.refl _) (fun _ _ _ h _ => h) _).trans (sum_congr rfl fun _ hk => column_rank (L.inj p x) hk _)

theorem sumBefore (hf : Held e (inOrder key T) f) :
    Held e (inOrder key T) fun p x k => ∑ j ∈ (T p x).filter (key p · < key p k), f p x j := by
  refine ⟨_, (L.column hf).prefixSums.arr, ?_⟩
  rintro p x k _ - ⟨-, rfl⟩
  exact (sum_rank (L.inj p x) (filter_subset _ _) (fun _ h _ h' lt => mem_filter.2 ⟨h', lt.trans (mem_filter.1 h).2⟩) _).trans
    (sum_congr rfl fun _ hk => column_rank (L.inj p x) (mem_filter.1 hk).1 _)

theorem any (hQ : Tested e (inOrder key T) Q) : Test e fun p x => ∃ k ∈ T p x, Q p x k :=
  ((Held.numeral 0).lt (L.sum hQ.held)).congr fun _ _ _ => sum_flag_pos _ _

theorem anyBefore (hQ : Tested e (inOrder key T) Q) : Tested e (inOrder key T) fun p x k => ∃ j ∈ T p x, Q p x j ∧ key p j < key p k :=
  ((Held.numeral 0).lt (L.sumBefore hQ.held)).congr fun _ _ _ => (sum_flag_pos _ _).trans (exists_congr fun _ => by
    rw [mem_filter]; tauto)

theorem anyAfter (hQ : Tested e (inOrder key T) Q) : Tested e (inOrder key T) fun p x k => ∃ j ∈ T p x, Q p x j ∧ key p k < key p j := by
  classical
  refine (((L.sumBefore hQ.held).add hQ.held).lt (L.sum hQ.held).spread).congrOn fun p x k _ hk => ?_
  have split : ∑ j ∈ T p x, flag (Q p x j) = ∑ j ∈ T p x, ((if key p j < key p k then flag (Q p x j) else 0) +
      (if j = k then flag (Q p x j) else 0) + flag (Q p x j ∧ key p k < key p j)) := sum_congr rfl fun j hj => by
    have tie : j = k ↔ key p j = key p k := ⟨congrArg _, fun h => L.inj p x hj hk.1 h⟩
    by_cases h : Q p x j <;> simp only [flag_eq, h, tie, true_and, false_and, ite_true, ite_false, ite_self]
    split_ifs <;> omega
  rw [← sum_flag_pos, split, sum_add_distrib, sum_add_distrib, sum_ite_eq', ite_eq_left hk.1, sum_filter]
  omega

/-- The row in which an item is, or would be. -/
theorem rankOf (before : Tested e (inOrder key T) fun p x k => key p k < key p (q p x)) :
    Scalar e fun p x => rank (key p) (T p x) (q p x) := (L.sum before.held).congr fun _ _ _ => sum_flag _ _

/-- The number that belongs to one item, or 0 if it is absent. -/
theorem pick (is : Tested e (inOrder key T) fun p x k => k = q p x) (hf : Held e (inOrder key T) f)
    (absent : ∀ p x, q p x ∉ T p x → f p x (q p x) = 0) : Scalar e fun p x => f p x (q p x) := by
  classical
  refine (L.sum (is.ite hf (.numeral 0))).congr fun p x _ => (sum_ite_eq' _ _ _).trans ?_
  split_ifs with h
  exacts [rfl, (absent p x h).symm]

theorem mem (is : Tested e (inOrder key T) fun p x k => k = q p x) : Test e fun p x => q p x ∈ T p x :=
  (L.any is).congr fun _ _ _ => by simp

/-- The list after the item `q` has come or gone. -/
theorem change (same : ∀ p x k, k ≠ q p x → (k ∈ T p x ↔ k ∈ T' p x)) (inj : ∀ p x, Set.InjOn (key p) (T' p x))
    (small : ∀ p x, #(T' p x) ≤ rows p) (row : Scalar e fun p x => rank (key p) (T p x) (q p x))
    (was : Test e fun p x => q p x ∈ T p x) (will : Test e fun p x => q p x ∈ T' p x) :
    Listed e key T' ∧ ∀ {f g : ∀ p, X p → ι p → ℕ}, Held e (inOrder key T) f → (Scalar e fun p x => g p x (q p x)) →
      (∀ p x k, k ∈ T p x → k ≠ q p x → f p x k = g p x k) → Held e (inOrder key T') g := by
  classical
  refine ⟨⟨inj, small, ((L.card.add will.held).sub was.held).congr fun p x _ => ?_⟩, fun {f g} hf new agree => ?_⟩
  · simp only [flag_eq]
    have := card_change (same p x)
    omega
  obtain ⟨a, ha, eq⟩ := hf
  have next := (ha.reindex (fun p i => min (i + 1) (rows p)) fun _ _ => min_le_right _ _).held
  have previous := (ha.reindex (fun p i => min (i - 1) (rows p)) fun _ _ => min_le_right _ _).held
  refine ⟨_, ((will.spread.and (Arr.index.held.eq row.spread)).ite new.spread ((Arr.index.held.lt row.spread).ite ha.held
    (was.spread.ite (will.spread.ite ha.held next) (will.spread.ite previous ha.held)))).arr, ?_⟩
  rintro p x k _ - ⟨hk', rfl⟩
  rw [← rank_self_change (same p x)]
  by_cases is : k = q p x
  · subst is
    exact ite_eq_left ⟨hk', rfl⟩
  have hk := (same p x k is).2 hk'
  have fits := L.rank_le p x k
  rw [ite_eq_right fun h => is ((rank_inj (inj p x) hk' h.1).1 h.2), ← agree p x k hk is, ← eq p x k _ fits ⟨hk, rfl⟩]
  rw [rank_change (inj p x) (L.inj p x) (fun k ne => (same p x k ne).symm) hk' hk] at fits ⊢
  split_ifs at fits ⊢ <;> exact congrArg (a p x) (by omega)

/-- The items with a given property, gathered in the first rows. -/
theorem gather [∀ p x, DecidablePred (Q p x)] (hQ : Tested e (inOrder key T) Q) (hf : Held e (inOrder key T) f) :
    Held e (inOrder key fun p x => (T p x).filter (Q p x)) f := by
  have target : Held e (inOrder key T) fun p x k => rank (key p) ((T p x).filter (Q p x)) k :=
    (L.sumBefore hQ.held).congr fun p x k => by rw [sum_flag, rank, filter_comm]
  have inj (p x) : Set.InjOn (key p) ((T p x).filter (Q p x)) := (L.inj p x).mono fun _ h => (mem_filter.1 h).1
  obtain ⟨a, ha, address⟩ : ∃ a, Arr e a ∧ ∀ p x i j, j < rows p →
      (a p x i = j ↔ ∃ k ∈ (T p x).filter (Q p x), rank (key p) (T p x) k = i ∧ rank (key p) ((T p x).filter (Q p x)) k = j) := by
    refine ⟨_, (((L.column hQ.held).eq (.numeral 0)).ite .lastRow (L.column target)).arr, fun p x i j lt => ⟨fun h => ?_, ?_⟩⟩
    · rcases column_cases (L.inj p x) i with ⟨-, value⟩ | ⟨k, hk, row, value⟩ <;> simp only [value] at h
      · rw [ite_true] at h; omega
      · by_cases yes : Q p x k
        · exact ⟨k, mem_filter.2 ⟨hk, yes⟩, row, by simpa [flag, yes] using h⟩
        · rw [ite_eq_left (by simp [flag, yes])] at h; omega
    · rintro ⟨k, hk, rfl, rfl⟩
      simp [column_rank (L.inj p x) (mem_filter.1 hk).1, flag, (mem_filter.1 hk).2]
  have few {p x j} (h : j < #((T p x).filter (Q p x))) : j < rows p := h.trans_le ((card_filter_le _ _).trans (L.small p x))
  obtain ⟨c, hc, moved⟩ := ha.scatter (L.column hf).arr (fun p x => #((T p x).filter (Q p x)))
    (fun p x j hj => (exists_rank (inj p x) hj).elim fun k h => ⟨_, L.rank_le p x k, (address p x _ j (few hj)).2 ⟨k, h.1, rfl, h.2⟩⟩)
    fun p x i _ i' _ lt eq => by
      obtain ⟨k, hk, row, h⟩ := (address p x i _ (few lt)).1 rfl
      obtain ⟨k', hk', row', h'⟩ := (address p x i' _ (few lt)).1 eq.symm
      rw [← row, ← row', (rank_inj (inj p x) hk hk').1 (h.trans h'.symm)]
  refine ⟨c, hc, ?_⟩
  rintro p x k _ - ⟨hk, rfl⟩
  have lt := rank_lt_card (key := key p) hk
  have at' := (address p x _ _ (few lt)).2 ⟨k, hk, rfl, rfl⟩
  have := moved p x _ (L.rank_le p x k) (at'.trans_lt lt)
  rw [at'] at this
  exact this.trans (column_rank (L.inj p x) (mem_filter.1 hk).1 _)

end Listed

end QuantumSponge.Circuit
