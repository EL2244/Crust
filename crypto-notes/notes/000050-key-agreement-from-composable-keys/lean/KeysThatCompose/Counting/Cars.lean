import KeysThatCompose.Counting.Literals
import KeysThatCompose.Counting.Parking

/-!
# Hidden marks as cars (Section 9.2)

A hidden mark `i` comes with a symmetry. We try to make its key fix one more letter at a time, and when it fixes all
letters the car has reached the end of the street. A key that fixes the letters below `j` and sends `q > j` to `j` parks
in column `q`. There are only `n - 4` columns for `n - 3` hidden marks, and of two cars in one column, one can always
drive on: the one with the smaller `j` by rule (d), or if `j` is the same, the one with the later mark by rule (c).

For the parking lemma it has to be the later car that gives way. So we send in the marks `n²` times, in batches, and lay
out `n² + n` copies of the columns. Batch `b` uses copy `b + j` when it is at the letter `j`, so that an earlier batch
in the same copy is always at a later letter. (The paper instead pushes the parked cars up one row between batches.)
The `n²(n - 3)` cars are still too many for the `(n² + n)(n - 4)` spots.
-/

noncomputable section
namespace KeysThatCompose.Counting
open Complexity Derivations Finset

/-- The entry `(b, i, j, q)` is the literal `symmetry i j q` in batch `b`. -/
abbrev Entry (n : ℕ) : Type := Fin (n ^ 2) × Coordinate n × Fin n × Fin n

def spots (n : ℕ) : ℕ := (n ^ 2 + n) * (n - 4)

def cars (n : ℕ) : ℕ := n ^ 2 * (20 * n)

variable {n : ℕ} {X : Type} [MulAction (Key n) X] (w : Tuple n X)

/-- The letter after `j`, if there is one. -/
def nextLetter (j : Fin n) : Fin n := ⟨min (j + 1) (n - 1), by omega⟩

/-- Only marks that change their block have cars, and they start at `j = q = 2`. -/
def carColor : Entry n → ℕ := fun (b, i, j, q) =>
  if i ∈ changed w ∧ (2 ≤ j.val ∧ q.val = j.val ∨ 3 ≤ j.val ∧ j.val < q.val) then spots n + 1 + (b * (20 * n) + i)
  else 0

/-- An entry with `j < q` parks in column `q` of copy `b + j`. One with `q = j` cannot park, and keeps its car only if
`j` is the last letter. -/
def spotColor : Entry n → ℕ := fun (b, i, j, q) =>
  if i ∈ changed w ∧ 3 ≤ j.val ∧ j.val < q.val then 1 + ((b + j) * (n - 4) + (q - 4))
  else if j.val + 1 = n then carColor w (b, i, j, q) else 0

/-- Entries are ordered by batch, then by mark, then by letter, and then by decreasing column. -/
def rank : Entry n → ℕ := fun (b, i, j, q) => ((b * (20 * n) + i) * n + j) * n + (n - 1 - q)

/-- How an entry drives on when it meets one that is at the letter `j'`: by rule (a), (c) or (d). -/
def driveOn (j' : Fin n) : Entry n → Deduction (Entry n) (Triple (Tuple n (Key n))) (Triple (Tuple n X)) (Fin n) :=
  fun (b, i, j, q) =>
    if q = j then
      ⟨.keep (thrice w) (symmetry i j j).lift, (symmetry i j j).lift, (splitCases w i (nextLetter j)).lift,
        fun τ => (b, i, nextLetter j, τ.getD (nextLetter j))⟩
    else if j' = j then .inOneRound (thrice w) (divide i j).lift (symmetry i j j).lift (b, i, j, j)
    else ⟨conjugate w i j j' q, conjugating i j j' q, conjugated i j j' q, fun _ => (b, i, j, j')⟩

def street : Street (Entry n) (Triple (Tuple n (Key n))) (Triple (Tuple n X)) (Fin n) where
  literal := fun (_, i, j, q) => (symmetry i j q).lift
  rank := rank
  spots := spots n
  before := carColor w
  after := spotColor w
  deduce := fun (_, _, j', _) e => driveOn w j' e
  look := fun (_, i, _, _) pair => isMarked w i (pair 0 0)

/-! ## Comparing numbers digit by digit -/

section
variable {a a' A x x' N : ℕ}

theorem digits_lt_mul (ha : a < A) (hx : x < N) : a * N + x < A * N :=
  calc a * N + x < (a + 1) * N := by rw [Nat.succ_mul]; omega
    _ ≤ A * N := Nat.mul_le_mul_right N ha

theorem digits_lt_iff (hx : x < N) (hx' : x' < N) : a * N + x < a' * N + x' ↔ a < a' ∨ a = a' ∧ x < x' := by
  rcases lt_trichotomy a a' with lt | rfl | gt
  · have := digits_lt_mul lt hx
    omega
  · omega
  · have := digits_lt_mul gt hx'
    omega

theorem digits_eq_iff (hx : x < N) (hx' : x' < N) : a * N + x = a' * N + x' ↔ a = a' ∧ x = x' := by
  have := digits_lt_iff (a := a) (a' := a') hx hx'
  have := digits_lt_iff (a := a') (a' := a) hx' hx
  omega

end

/-! ## The hypotheses of the parking lemma -/

variable {w} {b b' : Fin (n ^ 2)} {i i' : Coordinate n} {j j' q q' : Fin n}

theorem rank_lt_iff : rank (b, i, j, q) < rank (b', i', j', q') ↔
    b.val < b'.val ∨ b.val = b'.val ∧
      (i.val < i'.val ∨ i.val = i'.val ∧ (j.val < j'.val ∨ j.val = j'.val ∧ q'.val < q.val)) := by
  simp only [rank]
  rw [digits_lt_iff (by omega) (by omega), digits_lt_iff j.2 j'.2, digits_eq_iff j.2 j'.2, digits_lt_iff i.2 i'.2,
    digits_eq_iff i.2 i'.2]
  omega

theorem rank_lt (e : Entry n) : rank e < cars n * n * n :=
  digits_lt_mul (digits_lt_mul (digits_lt_mul e.1.2 e.2.1.2) e.2.2.1.2) (by have := e.2.2.2.2; omega)

theorem carColor_cases (e : Entry n) : carColor w e = 0 ∨ spots n < carColor w e ∧ carColor w e ≤ spots n + cars n := by
  obtain ⟨b, i, j, q⟩ := e
  have : b.val * (20 * n) + i.val < cars n := digits_lt_mul b.2 i.2
  simp only [carColor]
  split_ifs <;> omega

theorem parks_iff : (street w).Parks (b, i, j, q) ↔ i ∈ changed w ∧ 3 ≤ j.val ∧ j.val < q.val := by
  have car := carColor_cases (w := w) (b, i, j, q)
  simp only [Street.Parks, street, spotColor]
  split_ifs with column
  · have : (b.val + j.val) * (n - 4) + (q.val - 4) < spots n := digits_lt_mul (Nat.add_lt_add b.2 j.2) (by omega)
    exact iff_of_true (by omega) column
  all_goals exact iff_of_false (by omega) column

/-- An entry has to drive on either because its key fixes the letter `j`, or because it shares its column with an
earlier mark at the same letter, or with any mark at a later letter. -/
theorem meets_cases (h : (street w).Meets (b', i', j', q') (b, i, j, q)) : i ∈ changed w ∧
    (i' = i ∧ j' = j ∧ q' = j ∧ q = j ∧ 2 ≤ j.val ∧ j.val + 1 < n ∨
      q' = q ∧ 3 ≤ j.val ∧ j' < q ∧ (j' = j ∧ i'.val < i.val ∨ j < j')) := by
  by_cases parks : (street w).Parks (b, i, j, q)
  · obtain ⟨earlier, same⟩ := (ite_eq_left parks).mp h
    have column := parks_iff.1 parks
    have column' := parks_iff.1 (show (street w).Parks (b', i', j', q') by rwa [Street.Parks, same])
    simp only [street, spotColor, ite_eq_left column, ite_eq_left column', Nat.add_left_cancel_iff] at same
    have spot := (digits_eq_iff (by omega) (by omega)).1 same
    have order := rank_lt_iff.1 earlier
    exact ⟨column.1, .inr (by omega)⟩
  · obtain ⟨same, changes⟩ := (ite_eq_right parks).mp h
    cases same
    simp only [street, spotColor, ite_eq_right (mt parks_iff.2 parks), carColor] at changes
    rw [parks_iff] at parks
    grind

variable (w) in
/-- **Of two cars in one spot, the later can drive on.** -/
theorem valid_street : (street w).Valid (thrice w) (spots n + cars n) where
  masks _ := (isMask_uniformIn _).lift
  rank := by
    rintro ⟨b, i, j, q⟩ ⟨b', i', j', q'⟩ same
    have := mt rank_lt_iff.2 same.not_lt
    have := mt rank_lt_iff.2 same.symm.not_lt
    simp only [Prod.mk.injEq, Fin.ext_iff]
    omega
  before := carColor_cases
  after := by
    rintro ⟨b, i, j, q⟩
    by_cases parks : (street w).Parks (b, i, j, q)
    · exact .inr ⟨parks.2, by simp [street, carColor, parks_iff.1 parks]⟩
    · simp only [street, spotColor, ite_eq_right (mt parks_iff.2 parks)]
      split_ifs <;> omega
  drivesOn := by
    rintro ⟨b', i', j', q'⟩ ⟨b, i, j, q⟩ meets
    obtain ⟨hi, ⟨rfl, rfl, rfl, rfl, two, more⟩ | ⟨rfl, three, moved, ⟨rfl, earlier⟩ | later⟩⟩ := meets_cases meets
    · -- (a) The key fixes the current letter, and we ask about the next.
      have next : (nextLetter q).val = q.val + 1 := by simp only [nextLetter]; omega
      simp only [street, driveOn, ite_true]
      refine ⟨⟨rfl, rfl⟩, Inference.valid_keep (isMask_uniformIn _).lift, (isMask_uniformIn _).lift,
        ⟨_, (valid_splitCases two next).lift, fun _ _ => rfl⟩, fun τ hτ => ?_⟩
      obtain ⟨image, le, rfl⟩ := (mem_slots_splitCases (w := w) (i := i')).1 hτ
      exact ⟨(ite_eq_left ⟨hi, by simp only [Option.getD_some]; omega⟩).trans (ite_eq_left ⟨hi, by omega⟩).symm,
        rank_lt_iff.2 (by omega)⟩
    · -- (c) An earlier mark is at the same letter.
      simp only [street, driveOn, ite_eq_right moved.ne', ite_true]
      exact Deduction.valid_inOneRound (literal := (street w).literal) (e := (b, i, j', j')) rfl
        (valid_divide earlier three moved).lift (isMask_uniformIn _).lift
        ⟨(ite_eq_left ⟨hi, by omega⟩).trans (ite_eq_left ⟨hi, by omega⟩).symm, rank_lt_iff.2 (by omega)⟩
    · -- (d) An earlier batch is at a later letter.
      simp only [street, driveOn, ite_eq_right (later.trans moved).ne', ite_eq_right later.ne']
      exact ⟨⟨rfl, rfl⟩, valid_conjugate three later moved, isMask_conjugating,
        ⟨_, valid_conjugated three later moved, fun _ _ => rfl⟩,
        fun _ _ => ⟨(ite_eq_left ⟨hi, by omega⟩).trans (ite_eq_left ⟨hi, by omega⟩).symm, rank_lt_iff.2 (by omega)⟩⟩

/-- At the end of the street no key is left, and the mark changes its block. -/
theorem look_street (e : Entry n) (atEnd : (street w).spots < (street w).after e) (pair : F2 → Triple (Tuple n X))
    (v : F2) (held : ((street w).literal e).HeldBy (thrice w) pair v) : (street w).look e pair = v := by
  obtain ⟨b, i, j, q⟩ := e
  have parks := mt (parks_iff (w := w) (b := b) (i := i) (j := j) (q := q)).2 fun parks => atEnd.not_ge parks.2
  obtain ⟨hi, last, rfl⟩ : i ∈ changed w ∧ j.val + 1 = n ∧ q = j := by
    simp only [street, spotColor, ite_eq_right parks, carColor] at atEnd
    grind
  exact (isMarked_eq hi last (held.of_lift 0)).trans (add_zero v)

end KeysThatCompose.Counting
