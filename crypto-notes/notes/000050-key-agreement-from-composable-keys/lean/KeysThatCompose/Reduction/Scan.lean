import KeysThatCompose.Marks

/-!
# Finding distinguishers for `n` marks (Section 4)

An observer who notices whenever `n - 3` marks are left out must see more than half of the `2 n` marks of a full tuple.
To find them, go through the coordinates once, and leave out each mark whose absence she does not notice. Fewer than
`n - 3` marks can be left out in this way, and each of the others comes with a setting in which she does notice it. This
scan takes the place of the paper's procedure Find.

The observer's response `φ` is known only through an integer `estimate`, and the unit is chosen so that the estimate is
off by at most 2.
-/

noncomputable section
namespace KeysThatCompose.Reduction
open Complexity Finset

section
variable {n : ℕ} {X β : Type} [MulAction (Key n) X]

/-! ## Distinguishers -/

/-- Each coordinate `i` of a tuple `w` has a distinguisher, whose response to the tuple `y` is `D w i y`. -/
abbrev Distinguishers (n : ℕ) (X β : Type) : Type := Tuple n X → Coordinate n → Tuple n X → β

/-- The distinguisher for coordinate `i` ignores marks before `i`, and keys that fix the first three letters. -/
structure IgnoresMasks (D : Distinguishers n X ℝ) : Prop where
  mark : ∀ w i y, ∀ k < i, D w i (mark k • y) = D w i y
  key : ∀ w i y (d : Key n), (∀ p : Fin n, p.val < 3 → d p = p) → D w i (d • y) = D w i y

/-- The coordinates of `w` whose distinguishers see their mark. -/
def seen (D : Distinguishers n X ℝ) (ε : ℝ) (w : Tuple n X) : Finset (Coordinate n) :=
  {i | ε ≤ |D w i (mark i • w) - D w i w|}

/-! ## The scan -/

variable (estimate : Observer n X ℤ) (θ : ℕ) (w : Tuple n X)

/-- The marks in `S` have been left out. Leave out mark `k` as well, unless that moves the estimate by more than `θ`. -/
def scanStep (k : ℕ) (S : Finset (Coordinate n)) : Finset (Coordinate n) :=
  if h : k < 20 * n then
    if ⟨k, h⟩ ∈ changed w ∧ |estimate w (markedOutside w S) - estimate w (markedOutside w (insert ⟨k, h⟩ S))| ≤ θ then
      insert ⟨k, h⟩ S
    else S
  else S

/-- The marks before `k` that the scan leaves out. -/
def leftOut : ℕ → Finset (Coordinate n)
  | 0 => ∅
  | k + 1 => scanStep estimate θ w k (leftOut k)

/-- The distinguisher for coordinate `i` shows the observer what the scan showed her on reaching `i`, with its own input
in place `i`. -/
def found (φ : Observer n X β) : Distinguishers n X β := fun w i y =>
  φ w (Function.update (markedOutside w (leftOut estimate θ w i)) i y)

theorem ignoresMasks_found {φ : Observer n X ℝ} (h : IsMasked φ) :
    IgnoresMasks (found estimate θ φ) where
  mark w i y k before := by
    simpa [found] using h.mark w (Function.update (markedOutside w (leftOut estimate θ w i)) i y) i k before
  key w i y d fixes := by
    simpa [found] using h.key w (Function.update (markedOutside w (leftOut estimate θ w i)) i y) i d fixes

theorem of_mem_leftOut {k : ℕ} {i : Coordinate n} (h : i ∈ leftOut estimate θ w k) : i ∈ changed w ∧ i.val < k := by
  induction k with
  | zero => simp [leftOut] at h
  | succ k ih =>
    rw [leftOut, scanStep] at h
    split_ifs at h with _ unnoticed
    · rcases mem_insert.1 h with rfl | h
      exacts [⟨unnoticed.1, k.lt_succ_self⟩, (ih h).imp_right Nat.lt_succ_of_lt]
    all_goals exact (ih h).imp_right Nat.lt_succ_of_lt

/-- The marks that are left out hardly move the estimate. -/
theorem drift_leftOut (k : ℕ) :
    |estimate w (markedOutside w ∅) - estimate w (markedOutside w (leftOut estimate θ w k))| ≤ k * θ := by
  induction k with
  | zero => simp [leftOut]
  | succ k ih =>
    rw [leftOut, scanStep, Nat.cast_succ, add_mul, one_mul]
    split_ifs with _ unnoticed
    · exact (abs_sub_le _ _ _).trans (add_le_add ih unnoticed.2)
    all_goals exact ih.trans (le_add_of_nonneg_right θ.cast_nonneg)

/-- Every other mark that changes a block was noticed. -/
theorem noticed_of_notMem_leftOut {k : ℕ} {i : Coordinate n} (changes : i ∈ changed w) (passed : i.val < k)
    (kept : i ∉ leftOut estimate θ w k) :
    θ < |found estimate θ estimate w i (mark i • w) - found estimate θ estimate w i w| := by
  induction k, passed using Nat.le_induction with
  | base =>
    have fresh : i ∉ leftOut estimate θ w i := fun h => (of_mem_leftOut estimate θ w h).2.false
    have marked : markedOutside w (leftOut estimate θ w i) i = mark i • w := ite_eq_right fresh
    have unmarked (S) : Function.update (markedOutside w S) i w = markedOutside w (insert i S) := by
      funext k
      by_cases same : k = i <;> simp [markedOutside, same]
    rw [found, found, unmarked, ← marked, Function.update_eq_self]
    by_contra unnoticed
    rw [leftOut, scanStep, dite_eq_left i.2, ite_eq_left ⟨changes, not_lt.1 unnoticed⟩] at kept
    exact kept (mem_insert_self _ _)
  | succ k _ ih =>
    refine ih fun h => kept ?_
    rw [leftOut, scanStep]
    split_ifs
    exacts [mem_insert_of_mem h, h, h]

variable {estimate w} in
/-- **The scan finds distinguishers for `n` marks.** -/
theorem le_card_seen {φ : Observer n X ℝ} (accurate : ∀ y, |estimate w y - φ w y| ≤ 2)
    (full : Full w) (sees : SeesMarks φ (20 * n * θ + 5) w) : n ≤ #(seen (found estimate θ φ) (θ - 4) w) := by
  have close (y y') : |(|(estimate w y - estimate w y' : ℝ)|) - (|φ w y - φ w y'|)| ≤ 4 := by
    obtain ⟨_, _⟩ := abs_le.1 (accurate y)
    obtain ⟨_, _⟩ := abs_le.1 (accurate y')
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans (abs_le.2 ⟨by linarith, by linarith⟩)
  have few : #(leftOut estimate θ w (20 * n)) < n - 3 := not_le.1 fun many => by
    have large := sees _ (fun _ h => (of_mem_leftOut estimate θ w h).1) many
    have small := Int.cast_le (R := ℝ).2 (drift_leftOut estimate θ w (20 * n))
    push_cast at small
    linarith [(abs_le.1 (close (markedOutside w ∅) (markedOutside w (leftOut estimate θ w (20 * n))))).1]
  have others : changed w ⊆ leftOut estimate θ w (20 * n) ∪ seen (found estimate θ φ) (θ - 4) w := fun i changes => by
    refine mem_union.2 (or_iff_not_imp_left.2 fun kept => mem_filter.2 ⟨mem_univ i, ?_⟩)
    have noticed := Int.cast_lt (R := ℝ).2 (noticed_of_notMem_leftOut estimate θ w changes i.2 kept)
    push_cast at noticed
    exact sub_le_comm.1 ((sub_le_sub_right noticed.le _).trans (abs_le.1 (close _ _)).2)
  have := (le_trans full (card_le_card others)).trans (card_union_le _ _)
  omega

end

/-! ## Running time -/

variable {α : Type} {e : α → Tree} {n θ : α → ℕ} {X : α → Type} [∀ a, Coded (X a)] [∀ a, MulAction (Key (n a)) (X a)]

@[ptime] theorem ptime_markedOutside {w : ∀ a, Tuple (n a) (X a)} {S : ∀ a, Finset (Coordinate (n a))}
    (hX : PAction e (fun a => Key (n a)) X) (hn : PTime e n) (hw : PTime e w) (hS : PTime e S) :
    PTime e fun a => markedOutside (w a) (S a) := by
  unfold markedOutside
  ptime

/-- The estimates of the distinguishers are computed in polynomial time. -/
structure PDistinguishers (e : α → Tree) (D' : ∀ a, Distinguishers (n a) (X a) ℤ) : Prop where
  run : PTime (ext e fun a => Tuple (n a) (X a) × Coordinate (n a) × Tuple (n a) (X a))
    fun p => D' p.1 p.2.1 p.2.2.1 p.2.2.2

omit [∀ a, MulAction (Key (n a)) (X a)] in
theorem PDistinguishers.pull {α' : Type} {e' : α' → Tree} {D' : ∀ a, Distinguishers (n a) (X a) ℤ}
    (h : PDistinguishers e D') (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PDistinguishers e' fun a => D' (φ a) :=
  ⟨h.run.pull _ (hφ.ext_map fun a => Tuple (n a) (X a) × Coordinate (n a) × Tuple (n a) (X a))⟩

theorem pdistinguishers_found {estimate : ∀ a, Observer (n a) (X a) ℤ} (hX : PAction e (fun a => Key (n a)) X)
    (hn : PTime e n) (hθ : PTime e θ)
    (h : PTime (ext e fun a => Tuple (n a) (X a) × Shown (n a) (X a)) fun p => estimate p.1 p.2.1 p.2.2) :
    PDistinguishers e fun a => found (estimate a) (θ a) (estimate a) := by
  have scan : PTime (ext e fun a => Tuple (n a) (X a) × ℕ) fun p => leftOut (estimate p.1) (θ p.1) p.2.1 p.2.2 :=
    PTime.recurrence (σ := fun p : Σ a, Tuple (n a) (X a) × ℕ => leftOut (estimate p.1) (θ p.1) p.2.1)
      (f := fun p => scanStep (estimate p.1) (θ p.1) p.2.1) (by ptime) (fun _ _ _ => rfl) (by ptime) .empty
      (by unfold scanStep; ptime)
  constructor
  unfold found
  ptime

end KeysThatCompose.Reduction
