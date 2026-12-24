import NashFromLpn.Boxes.Ideal
import NashFromLpn.Boxes.PuncturedKeys

/-!
# A lock that gives up early (Sections 3.2 and 8.1)

The program for one level of the tree holds two keys, one for the shares of its own level and one for those of the level below.
It narrows both while it reads an address. Then it compares the guess with the combination bit by bit, and falls into the dead
state `0` at the first mistake. So each box exists along one input only.

The paper has a separate program for the leaves, and a different depth for each level. Here one program of depth `2 d` serves all
levels. Its input is the address, the guess and then zeros, and a leaf is a box with the combination 0.
-/

noncomputable section
namespace NashFromLpn
open Complexity Cryptography PathHiding

variable {N d : ℕ} (G : Generator N)

/-- The share that the key `k` gives to the node `p`, as in (8.1). -/
def share (d : ℕ) (k : Str N) (p : List F2) : Str d := expand G _ ((tree G).walk k p)

/-- The input that tries the guess `w` on the box at `p`. -/
def attempt (p : List F2) (w : Str d) : Str (2 * d) := register _ (p ++ List.ofFn w)

theorem ofFn_attempt {p : List F2} (short : p.length ≤ d) (w : Str d) :
    List.ofFn (attempt p w) = p ++ (List.ofFn w ++ List.replicate (d - p.length) 0) := by
  rw [attempt, ofFn_register (by simp; omega), List.append_assoc]
  congr 3
  simp
  omega

theorem attempt_injective {p : List F2} (short : p.length ≤ d) : Function.Injective (attempt (d := d) p) := fun w w' h => by
  simpa only [ofFn_attempt short, List.append_cancel_left_eq, List.append_cancel_right_eq, List.ofFn_injective.eq_iff]
    using congrArg List.ofFn h

@[small_rule] theorem isProj_attempt (p : List F2) : IsProj (attempt (d := d) p) := isProj_register p

namespace Lock

/-! ## The program -/

/-- The first half of a state is in use while the address is read, and the second half afterwards. The paper's `⊥` is `0`. -/
abbrev State (N d : ℕ) : Type := (Str d × F2 × Str N × Str N) × Str (2 * d) × F2 × Str d

/-- The paper's `Test`. This state expects the bits `w` and holds the output `o`. -/
def test (w : Str (2 * d)) (o : F2 × Str d) : State N d := (0, w, o)

/-- The paper's `Keys`. This state has `j` more bits of the address to read, where `j` is written in unary. When none are left, it
works out the combination and the share, and forgets its keys. The bit `locked` is 0 on the level of the leaves. -/
def keys (j : Str d) (locked : F2) (k k' : Str N) : State N d :=
  if j = 0 then
    test (attempt [] (if locked = 1 then expand G _ ((tree G).next k' 0) + expand G _ ((tree G).next k' 1) else 0))
      (1, expand G _ k)
  else ((j, locked, k, k'), 0)

def program (d : ℕ) : TreeProgram (State N d) (F2 × Str d) where
  next := fun ((j, locked, k, k'), w, o) b =>
    if j ≠ 0 then keys G (shiftIn j 0) locked ((tree G).next k b) ((tree G).next k' b)
    else if b = front w then test (shiftIn w 0) o else 0
  out := fun (_, _, o) => o

/-- The state of the program for level `i` that has the keys `k` and `k'`, and `j` more bits of the address to read. -/
def reading (d i j : ℕ) (k k' : Str N) : State N d :=
  keys G (register d (List.replicate j 1)) (if i < d then 1 else 0) k k'

/-- The initial state for level `i`. -/
def start (d i : ℕ) (k k' : Str N) : State N d := reading G d i i k k'

/-! ## Reading the guess -/

theorem next_test (w : Str (2 * d)) (o : F2 × Str d) (b : F2) :
    (program G d).next (test w o) b = if b = front w then test (shiftIn w 0) o else 0 := ite_eq_right (not_not.2 rfl)

theorem next_dead (b : F2) : (program G d).next 0 b = 0 :=
  (next_test G 0 0 b).trans (by rw [shiftIn_zero]; exact ite_self 0)

/-- Only the expected bits lead to the output. -/
theorem out_walk_test {w guess : List F2} (fits : w.length ≤ 2 * d) (same : guess.length = w.length) (o : F2 × Str d) :
    (program G d).out ((program G d).walk (test (register _ w) o) guess) = if guess = w then o else 0 := by
  induction w generalizing guess with
  | nil => rw [List.length_eq_zero_iff.1 same]; rfl
  | cons c w ih =>
    obtain _ | ⟨b, guess⟩ := guess
    · cases same
    rw [TreeProgram.walk_cons, next_test, front_register fits, shiftIn_register fits]
    by_cases right : b = c
    · simpa [right] using ih (Nat.le_of_succ_le fits) (Nat.succ.inj same)
    · simp only [right, ite_false, walk_dead (next_dead G), List.cons.injEq, false_and]
      rfl

/-- Every mistake leads straight to the dead state. -/
theorem Co_test {w : List F2} (fits : w.length ≤ 2 * d) (o : F2 × Str d) :
    Co (program G d) (test (register _ w) o) w = List.replicate w.length 0 := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    simp [Co, next_test, front_register fits, shiftIn_register fits, ih (Nat.le_of_succ_le fits), List.replicate_succ]

/-! ## Reading the address -/

theorem walk_reading {i j : ℕ} {p : List F2} (short : p.length ≤ j) (fits : j ≤ d) (k k' : Str N) :
    (program G d).walk (reading G d i j k k') p =
      reading G d i (j - p.length) ((tree G).walk k p) ((tree G).walk k' p) := by
  induction p generalizing j k k' with
  | nil => rfl
  | cons b p ih =>
    obtain _ | j := j
    · cases short
    have room : (List.replicate j (1 : F2)).length < d := by simpa using fits
    have more : register d (1 :: List.replicate j (1 : F2)) ≠ 0 := fun h => by simpa [h] using front_register room 1
    have step : (program G d).next (reading G d i (j + 1) k k') b = reading G d i j ((tree G).next k b) ((tree G).next k' b) := by
      rw [reading, List.replicate_succ, keys, ite_eq_right more, reading, ← shiftIn_register room 1]
      exact ite_eq_left more
    simp [step, ih (Nat.le_of_succ_le_succ short) (Nat.le_of_succ_le fits)]

variable {p : List F2} (short : p.length ≤ d) (k k' : Str N)
include short

/-- After the address, the state is the box at that address. -/
theorem walk_address : (program G d).walk (start G d p.length k k') p =
    test (register _ (List.ofFn (combination (share G d k') p) ++ List.replicate (d - p.length) 0)) (1, share G d k p) := by
  rw [start, walk_reading G le_rfl short, register_append_zeros]
  by_cases inner : p.length < d <;> simp [reading, keys, attempt, combination, share, TreeProgram.walk_append, inner]

/-! ## Lemma 8.1 -/

/-- **(a)** The program makes the boxes of its level. -/
theorem opens_for_combination (w : Str d) : (program G d).value (start G d p.length k k') (attempt p w) =
    if w = combination (share G d k') p then (1, share G d k p) else 0 := by
  rw [TreeProgram.value, ofFn_attempt short, TreeProgram.walk_append, walk_address G short,
    out_walk_test G (by simp; omega) (by simp)]
  simp only [List.append_cancel_right_eq, List.ofFn_injective.eq_iff]

omit short in
/-- The co-path of an address on level `i`, computed from the two punctured keys. -/
def siblings (i : ℕ) (K K' : Fin (2 * d) → Str N) : Fin (2 * d) → State N d :=
  fun j => if j < i then reading G d i (i - (j + 1)) (K j) (K' j) else 0

/-- **(b)** The co-path of an address depends only on the two keys punctured there. The second may be punctured further down. -/
theorem coPath_from_punctured_keys (q : List F2) : register _ (Co (program G d) (start G d p.length k k') p) =
    siblings G p.length (puncture G _ k p) (puncture G _ k' (p ++ q)) := by
  funext j
  by_cases above : j < p.length
  · have length : (p.take j ++ [p[j.val] + 1]).length = j + 1 := by simp [above.le]
    simp only [register, siblings, puncture, Co_append, ite_eq_left above, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simpa using above)]
    simp only [List.getElem?_eq_getElem, length_Co, above, Option.getD_some, getElem_Co]
    rw [start, walk_reading G (by omega) short, length]
  · simp [register, siblings, above]

/-- **(c)** Off the path of the right guess, there is nothing but that co-path and dead states. -/
theorem box_on_one_path : (program G d).coPath (start G d p.length k k') (attempt p (combination (share G d k') p)) =
    register _ (Co (program G d) (start G d p.length k k') p) := by
  rw [coPath_eq_register, ofFn_attempt short, Co_append, walk_address G short, Co_test G (by simp; omega), register_append_zeros]

end Lock
end NashFromLpn
