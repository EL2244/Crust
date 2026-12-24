import Mathlib

/-! # Leighton's columnsort, on small and large items

An array is sorted in four rounds. Each round divides the places into `q` *columns* of `m` places and sorts each column.
As usual for sorting networks, it is enough to consider two kinds of items, small and large.

1. The columns are intervals. If the array is now written in rows of `q` places, at most `q` rows are mixed.
2. The columns are the residue classes modulo `q`. This brings the mixed rows together, in a zone of `q * q` places.
3. The columns are the intervals again.
4. The columns are the intervals shifted by half their length. The zone lies in one column of round 3 or of round 4.

We leave the items in their places between the rounds, and change the columns instead. -/

noncomputable section
namespace ArbitraryGates.Columnsort
open Finset Function
variable {q m n low high : ℕ}

/-! ## Columns -/

/-- A division of the places into `q` columns, each listed in increasing order. -/
structure Columns (q m : ℕ) where
  place : Fin q × Fin m ≃ Fin (q * m)
  increasing : ∀ c j j', j ≤ j' → (place (c, j)).val ≤ place (c, j')

/-- The column `c` consists of the `m` places from `m * c` on. -/
def intervals (q m : ℕ) : Columns q m := ⟨finProdFinEquiv, fun _ _ _ le => Nat.add_le_add_right le _⟩

theorem val_intervals (c : Fin q) (j : Fin m) : ((intervals q m).place (c, j)).val = j + m * c := rfl

/-- The column `c` consists of the places that leave the remainder `c` when divided by `q`. -/
def residues (q m : ℕ) : Columns q m :=
  ⟨((Equiv.prodComm _ _).trans finProdFinEquiv).trans (finCongr (Nat.mul_comm m q)),
    fun _ _ _ le => Nat.add_le_add_left (Nat.mul_le_mul_left q le) _⟩

theorem val_residues (c : Fin q) (j : Fin m) : ((residues q m).place (c, j)).val = c + q * j := rfl

/-- The second half of the first interval goes to the end of the array, and the other intervals move up. -/
def shift (h : ℕ) (p : Fin (q * (2 * h))) : Fin (q * (2 * h)) :=
  ⟨if p.val < h then p else if p.val < 2 * h then p + (q * (2 * h) - 2 * h) else p - h, by split_ifs <;> omega⟩

theorem val_shift {h : ℕ} (p : Fin (q * (2 * h))) :
    (shift h p).val = if p.val < h then p.val else if p.val < 2 * h then p + (q * (2 * h) - 2 * h) else p - h := rfl

/-- The shifted intervals. The two half intervals at the ends of the array make up one column. -/
def shiftedIntervals (q h : ℕ) : Columns q (2 * h) where
  place := (intervals q _).place.trans <| .ofBijective (shift h) <| Finite.injective_iff_bijective.1 fun p p' same => by
    have : 2 * h ≤ q * (2 * h) := Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right p.pos)
    simp only [shift, Fin.ext_iff] at same ⊢
    split_ifs at same <;> omega
  increasing c j j' le := by
    have : 2 * h * c = 0 ∨ 2 * h ≤ 2 * h * c :=
      c.val.eq_zero_or_pos.imp (by simp +contextual) (Nat.le_mul_of_pos_right _)
    show (shift h ((intervals q _).place (c, j))).val ≤ shift h ((intervals q _).place (c, j'))
    rw [val_shift, val_shift, val_intervals, val_intervals]
    split_ifs <;> omega

/-! ## Rounds -/

open Classical in
/-- The number of small items. -/
def count (small : Fin m → Prop) : ℕ := (univ.filter small).card

theorem lt_count {small : Fin m → Prop} {j : Fin m} (h : ∀ i ≤ j, small i) : j < count small :=
  (Fin.card_Iic j).ge.trans (card_le_card fun i hi => by simpa using h i (by simpa using hi))

theorem count_le {small : Fin m → Prop} {j : Fin m} (h : ∀ i, j ≤ i → ¬small i) : count small ≤ j :=
  (card_le_card fun i hi => mem_Iio.2 (lt_of_not_ge fun le => h i le (by simpa using hi))).trans (Fin.card_Iio j).le

/-- A round brings the small items of each column to its front. `X` says where the small items are before the round,
and `Y` where they are after it. -/
def Round (C : Columns q m) (X Y : Fin (q * m) → Prop) : Prop :=
  ∀ c j, Y (C.place (c, j)) ↔ j < count fun i => X (C.place (c, i))

/-- The array is sorted except for the zone from `low` to `high`. -/
def SortedOutside (X : Fin n → Prop) (low high : ℕ) : Prop := ∀ p, (p.val < low → X p) ∧ (high ≤ p.val → ¬X p)

variable {C : Columns q m} {X Y Z : Fin (q * m) → Prop}

/-- No round makes the zone larger. -/
theorem Round.keeps (round : Round C X Y) (zone : SortedOutside X low high) : SortedOutside Y low high := by
  refine C.place.surjective.forall.2 fun (c, j) => ?_
  rw [round c j, not_lt]
  exact ⟨fun front => lt_count fun i le => (zone _).1 ((C.increasing c i j le).trans_lt front),
    fun back => count_le fun i le => (zone _).2 (back.trans (C.increasing c j i le))⟩

/-- A round finishes the work if one of its columns is an interval that contains the zone. -/
theorem Round.cleans (round : Round C X Y) (zone : SortedOutside X low high) (c : Fin q) (start : ℕ)
    (interval : ∀ j, (C.place (c, j)).val = j + start) (contains : start ≤ low ∧ min high (q * m) ≤ start + m) :
    ∃ t, SortedOutside Y t t := by
  refine ⟨start + min m (count fun i => X (C.place (c, i))), fun p => ?_⟩
  by_cases inside : start ≤ p.val ∧ p.val < start + m
  · have column := round c ⟨p - start, by omega⟩
    rw [show C.place (c, ⟨p - start, _⟩) = p from Fin.ext (by simp only [interval]; omega)] at column
    simp only [column]
    omega
  · exact ⟨fun _ => (round.keeps zone p).1 (by omega), fun _ => (round.keeps zone p).2 (by omega)⟩

/-- After the first round, each interval has at most one mixed row. So all residue classes have about equally many small
items. -/
theorem Round.balanced {e : ℕ} {X Y : Fin (q * (q * e)) → Prop} (first : Round (intervals q (q * e)) X Y) :
    ∃ t, ∀ c, t ≤ count (fun j => Y ((residues q _).place (c, j))) ∧
      count (fun j => Y ((residues q _).place (c, j))) ≤ t + q := by
  classical
  let smalls (c : Fin q) := count fun i => X ((intervals q _).place (c, i))
  -- An interval consists of `e` rows. The row `j` lies in the interval `j / e`.
  let home (j : Fin (q * e)) : Fin q := ⟨j / e, Nat.div_lt_of_lt_mul (Nat.mul_comm q e ▸ j.2)⟩
  have entry (c : Fin q) (j : Fin (q * e)) : Y ((residues q _).place (c, j)) ↔ c + q * (j % e) < smalls (home j) := by
    have row := Nat.mul_le_mul_left q (show j % e + 1 ≤ e from Nat.mod_lt _ (Nat.pos_of_mul_pos_left j.pos))
    refine (iff_of_eq (congrArg Y (Fin.ext ?_))).trans (first (home j) ⟨c + q * (j % e), by linarith [c.2]⟩)
    simp only [val_residues, val_intervals, home]
    rw [Nat.add_assoc, Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div]
  let mixed := univ.filter fun j : Fin (q * e) => smalls (home j) / q = j % e
  have few : mixed.card ≤ q := by
    refine (card_le_card_of_injOn home (fun _ _ => mem_univ _) fun j hj j' hj' same => Fin.ext ?_).trans (by simp)
    rw [← Nat.mod_add_div j e, ← Nat.mod_add_div j' e, ← (mem_filter.1 hj).2, ← (mem_filter.1 hj').2, same,
      show j.val / e = j' / e from congrArg Fin.val same]
  refine ⟨count fun j => ∀ c, Y ((residues q _).place (c, j)), fun c => ⟨card_le_card fun j => ?_, ?_⟩⟩
  · simpa using fun all => all c
  refine (card_le_card fun j small => ?_).trans ((card_union_le _ mixed).trans (Nat.add_le_add_left few _))
  simp only [mixed, mem_union, mem_filter, mem_univ, true_and, entry] at small ⊢
  refine or_iff_not_imp_left.2 fun notAll => ?_
  obtain ⟨c', large⟩ := not_forall.1 notAll
  exact Nat.div_eq_of_lt_le (by linarith [Nat.zero_le c]) (by linarith [c'.2, not_lt.1 large])

/-- Two rounds leave a zone of `q * q` places. -/
theorem two_rounds (rows : q ∣ m) (first : Round (intervals q m) X Y) (second : Round (residues q m) Y Z) :
    ∃ low, SortedOutside Z low (low + q * q) := by
  obtain ⟨e, rfl⟩ := rows
  obtain ⟨t, balanced⟩ := first.balanced
  refine ⟨q * t, (residues q _).place.surjective.forall.2 fun (c, j) => ?_⟩
  rw [second c j, val_residues, not_lt]
  refine ⟨fun front => lt_of_lt_of_le ?_ (balanced c).1, fun back => (balanced c).2.trans (Nat.le_of_lt_succ ?_)⟩
  · exact Nat.lt_of_mul_lt_mul_left (a := q) (by omega)
  · exact Nat.lt_of_mul_lt_mul_left (a := q) (by rw [Nat.mul_add, Nat.mul_succ]; omega)

/-- **Columnsort sorts.** -/
theorem four_rounds {h : ℕ} {X₀ X₁ X₂ X₃ X₄ : Fin (q * (2 * h)) → Prop} (rows : q ∣ 2 * h) (long : q * q ≤ h)
    (first : Round (intervals q _) X₀ X₁) (second : Round (residues q _) X₁ X₂) (third : Round (intervals q _) X₂ X₃)
    (fourth : Round (shiftedIntervals q h) X₃ X₄) : ∃ t, SortedOutside X₄ t t := by
  obtain ⟨low, zone⟩ := two_rounds rows first second
  rcases Nat.lt_or_ge low (q * (2 * h)) with inside | beyond
  swap
  · exact ⟨low, fun p => ⟨(fourth.keeps (third.keeps zone) p).1, by omega⟩⟩
  -- The zone begins at the place `j` of the interval `c`.
  obtain ⟨⟨c, j⟩, begins⟩ := (intervals q _).place.surjective ⟨low, inside⟩
  obtain rfl : j + 2 * h * c = low := congrArg Fin.val begins
  by_cases crosses : h ≤ j ∧ c + 1 < q
  · refine fourth.cleans (third.keeps zone) ⟨c + 1, crosses.2⟩ (2 * h * c + h) (fun i => ?_) (by omega)
    show (shift h ((intervals q _).place (_, i))).val = _
    simp only [shift, val_intervals, Nat.mul_add]
    split_ifs <;> omega
  · have last : c + 1 = q → q * (2 * h) = 2 * h * c + 2 * h := fun last => by nth_rw 1 [← last]; ring
    exact (third.cleans zone c _ (val_intervals c) (by omega)).imp fun _ => fourth.keeps

end ArbitraryGates.Columnsort
