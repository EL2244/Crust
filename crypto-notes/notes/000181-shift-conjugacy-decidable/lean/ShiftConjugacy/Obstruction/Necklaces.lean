import ShiftConjugacy.Periods.LeastPeriods
/-!
# Base points of periodic orbits

To say how far a conjugacy turns an orbit, we need a base point on each orbit. To say whether it permutes the orbits
evenly, we need an order on them. An ordered alphabet gives both. The base point is the one that begins with the least
word, and this word, the *necklace*, names the orbit and puts the orbits in order.
-/
namespace ShiftConjugacy.SignGyration
open SymbolicDynamics.FullShift Periods
variable {α L : Type} {x : ℤ → α} {j d : ℕ} {i i' : ℤ}

theorem shift_comm (i i' : ℤ) (x : ℤ → α) : shift i (shift i' x) = shift i' (shift i x) := by
  rw [← shift_add, add_comm, shift_add]

theorem shift_inj {x y : ℤ → α} : shift i x = shift i y ↔ x = y :=
  ⟨fun h => by simpa [← shift_add] using congrArg (shift (-i)) h, congrArg _⟩

theorem shift_eq_self_iff : shift i x = x ↔ (leastPeriod x : ℤ) ∣ i := periodic_iff_shift_eq.symm.trans periodic_iff_dvd

theorem shift_of_dvd (h : shift i x = x) (hi : i ∣ i') : shift i' x = x :=
  shift_eq_self_iff.2 ((shift_eq_self_iff.1 h).trans hi)

/-- `x` is periodic, and its least period is `j`. -/
structure Period (x : ℤ → α) (j : ℕ) : Prop where
  pos : 0 < j
  least : leastPeriod x = j

namespace Period

theorem fixed (h : Period x j) (i : ℤ) : shift i x = x ↔ (j : ℤ) ∣ i := h.least ▸ shift_eq_self_iff

theorem of_fixed (pos : 0 < j) (h : ∀ i : ℤ, shift i x = x ↔ (j : ℤ) ∣ i) : Period x j :=
  ⟨pos, Nat.dvd_right_iff_eq.1 fun k => by rw [← Int.natCast_dvd_natCast, ← shift_eq_self_iff, h, Int.ofNat_dvd]⟩

theorem self (h : Period x j) : shift (j : ℤ) x = x := (h.fixed j).2 dvd_rfl

theorem dvd_iff (h : Period x d) : shift (j : ℤ) x = x ↔ d ∣ j := (h.fixed j).trans Int.natCast_dvd_natCast

theorem unique (h : Period x j) (h' : Period x d) : j = d := h.least.symm.trans h'.least

protected theorem shift (h : Period x j) (i : ℤ) : Period (shift i x) j :=
  ⟨h.pos, (leastPeriod_shift i x).trans h.least⟩

theorem shift_eq_iff (h : Period x j) : shift i x = shift i' x ↔ (i : ZMod j) = i' := by
  rw [← shift_inj (i := -i'), ← shift_add, ← shift_add, add_neg_cancel, shift_zero, h.fixed, eq_comm,
    ZMod.intCast_eq_intCast_iff_dvd_sub, sub_eq_add_neg]

theorem exists_shift (h : Period x j) (i : ℤ) : ∃ n < j, shift i x = shift (n : ℤ) x :=
  have : NeZero j := ⟨h.pos.ne'⟩
  ⟨(i : ZMod j).val, ZMod.val_lt _, h.shift_eq_iff.2 (by rw [Int.cast_natCast, ZMod.natCast_zmod_val])⟩

/-- Every symbol occurs in the first period. -/
theorem apply_natMod (h : Period x j) (s : ℤ) : x (s.natMod j) = x s := by
  rw [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 h.pos.ne')),
    periodic_emod (periodic_iff_shift_eq.2 h.self)]

theorem eq_of_forall_lt {y : ℤ → α} (h : Period x j) (h' : Period y j) (e : ∀ s < j, x (s : ℕ) = y (s : ℕ)) : x = y :=
  funext fun s => by rw [← h.apply_natMod, ← h'.apply_natMod s, e _ (Int.natMod_lt h.pos.ne')]

end Period

theorem exists_period (hj : 0 < j) (h : shift (j : ℤ) x = x) : ∃ d, Period x d :=
  ⟨_, Nat.pos_of_dvd_of_pos (Int.natCast_dvd_natCast.1 (shift_eq_self_iff.1 h)) hj, rfl⟩

/-- Sequences that are fixed by the same shifts have the same least period. -/
theorem period_congr {β : Type} {y : ℤ → β} (h : ∀ i : ℤ, shift i y = y ↔ shift i x = x) : Period y j ↔ Period x j :=
  ⟨fun p => .of_fixed p.pos fun i => (h i).symm.trans (p.fixed i),
    fun p => .of_fixed p.pos fun i => (h i).trans (p.fixed i)⟩

/-! ## Base points -/

/-- The first `j` letters. -/
def word (j : ℕ) (y : ℤ → L) : List L := (List.range j).map fun s : ℕ => y s

variable {y y' : ℤ → L}

theorem Period.eq_of_word_eq (h : Period y j) (h' : Period y' j) (e : word j y = word j y') : y = y' :=
  h.eq_of_forall_lt h' fun s hs => List.map_inj_left.1 e s (List.mem_range.2 hs)

variable [LinearOrder L]

/-- The distance from `y` to the base point of its orbit. -/
def start (j : ℕ) (y : ℤ → L) : ℕ :=
  (List.range j).findIdx fun i : ℕ => (List.range j).all fun i' : ℕ => ¬ word j (shift i' y) < word j (shift i y)

/-- The word of the base point. It names the orbit, and orders the orbits. -/
def necklace (j : ℕ) (y : ℤ → L) : List L := word j (shift (start j y) y)

/-- The necklace is the least of the rotations. -/
theorem start_spec (hj : 0 < j) (y : ℤ → L) : start j y < j ∧ ∀ i < j, ¬ word j (shift (i : ℕ) y) < necklace j y := by
  obtain ⟨i, hi, least⟩ := (Finset.range j).exists_min_image (fun i : ℕ => word j (shift i y)) ⟨0, by simpa⟩
  have lt : start j y < (List.range j).length :=
    List.findIdx_lt_length_of_exists ⟨i, List.mem_range.2 (Finset.mem_range.1 hi), List.all_eq_true.2 fun i' hi' =>
      decide_eq_true (not_lt_of_ge (least i' (Finset.mem_range.2 (List.mem_range.1 hi'))))⟩
  refine ⟨by simpa using lt, fun i hi => ?_⟩
  unfold start at lt
  have := List.findIdx_getElem (w := lt)
  simp only [List.getElem_range] at this
  exact of_decide_eq_true (List.all_eq_true.1 this i (List.mem_range.2 hi))

namespace Period

theorem not_lt_necklace (h : Period y j) (i : ℤ) : ¬ word j (shift i y) < necklace j y := by
  obtain ⟨n, hn, e⟩ := h.exists_shift i
  rw [e]; exact (start_spec h.pos y).2 n hn

/-- The necklace depends only on the orbit. -/
theorem necklace_shift (h : Period y j) (i : ℤ) : necklace j (shift i y) = necklace j y := by
  have h1 := h.not_lt_necklace (i + start j (shift i y))
  have h2 := (h.shift i).not_lt_necklace (start j y - i)
  rw [shift_add] at h1
  rw [← shift_add, add_sub_cancel] at h2
  exact le_antisymm (not_lt.1 h2) (not_lt.1 h1)

theorem shift_start_eq (h : Period y j) (h' : Period y' j) (e : necklace j y = necklace j y') :
    shift (start j y : ℤ) y = shift (start j y' : ℤ) y' := (h.shift _).eq_of_word_eq (h'.shift _) e

/-- Shifting brings the base point nearer. -/
theorem start_shift (h : Period y j) (i : ℤ) : (start j (shift i y) : ZMod j) = start j y - i := by
  have := (h.shift i).shift_start_eq h (h.necklace_shift i)
  rw [← shift_add, h.shift_eq_iff] at this
  push_cast at this
  exact eq_sub_of_add_eq' this

theorem start_eq_iff (h : Period y j) {n : ℕ} (hn : n < j) : start j y = n ↔ (start j y : ZMod j) = n := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (start_spec h.pos y).1]

theorem start_shift_eq_zero (h : Period y j) : start j (shift i y) = 0 ↔ (start j y : ZMod j) = i := by
  rw [(h.shift i).start_eq_iff h.pos, h.start_shift, Nat.cast_zero, sub_eq_zero]

end Period

/-- The order of words depends only on the order of their letters. -/
theorem map_lt_map_congr {a b a' b' : α → L} (l : List α)
    (h : ∀ s, (a s < b s ↔ a' s < b' s) ∧ (b s < a s ↔ b' s < a' s)) :
    l.map a < l.map b ↔ l.map a' < l.map b' := by
  induction l with
  | nil => exact Iff.rfl
  | cons s l ih =>
    have : a s = b s ↔ a' s = b' s := by simp only [le_antisymm_iff, ← not_lt, h s]
    simp only [List.map_cons, List.cons_lt_cons_iff, ih, this, h s]

end ShiftConjugacy.SignGyration
