import RamSpace.Background.Strings

/-!
# One step of a Turing machine that is described by a number

The description is a nest of tables. All work tapes are interleaved in the digits of one number in base three. The tapes move
and the heads stand still, so the cells under the heads are always the lowest digits.
-/

namespace RamSpace.Universal

open Complexity TuringMachine Context

/-! ## Every number is a table -/

/-- A number without its leading bit. -/
def low (d : ℕ) : ℕ := d - 2 ^ d.log2

/-- The entries of `d` are the digits of `low d`, in a base that is read off the length of `d`. -/
def entry (d i : ℕ) : ℕ := low d / low d.log2 ^ i % low d.log2

theorem log2_two_pow_add {x k : ℕ} (h : x ≤ k) : (2 ^ k + x).log2 = k := by
  have := h.trans_lt Nat.lt_two_pow_self
  rw [Nat.log2_eq_iff (by omega), pow_succ]
  omega

theorem low_two_pow_add {x k : ℕ} (h : x ≤ k) : low (2 ^ k + x) = x := by
  rw [low, log2_two_pow_add h, Nat.add_sub_cancel_left]

theorem exists_table {ι : Type} [Numbered ι] [Counted ι] (f : ι → ℕ) : ∃ d, ∀ i, entry d (num i) = f i := by
  obtain ⟨base, lt⟩ : ∃ base, ∀ j, f (nth j) < base :=
    ⟨_, fun j => Nat.lt_succ_of_le (Finset.le_sup (f := fun j => f (nth j)) (Finset.mem_univ j))⟩
  obtain ⟨x, hx⟩ : ∃ x, ∀ j : Fin (count ι), x / base ^ j.val % base = f (nth j) := ⟨_, ofDigits_digit lt⟩
  have le : x ≤ 2 ^ (base + x) + base := by have := @Nat.lt_two_pow_self (base + x); omega
  refine ⟨2 ^ (2 ^ (base + x) + base) + x, fun i => ?_⟩
  obtain ⟨j, rfl⟩ := nth_bijective.2 i
  rw [entry, low_two_pow_add le, log2_two_pow_add le, low_two_pow_add (Nat.le_add_right ..), num_nth, hx]

/-! ## The tapes -/

/-- With `k` tapes, the digit `j` is the cell of the tape `j % k` at the place `j / k`. -/
def digit (tapes j : ℕ) : ℕ := tapes / 3 ^ j % 3

/-- The places `0, 1, 2, 3, …` are at the distances `0, -1, 1, -2, …` from the head. -/
def distance (p : ℕ) : ℤ := if p % 2 = 0 then p / 2 else -((p + 1) / 2)

/-- The place to the left of `p`, `p` itself or the place to its right, as `move` is 0, 1 or 2. -/
def neighbor (p move : ℕ) : ℕ :=
  if move = 1 then p else if (p + move / 2) % 2 = 1 then p + 2 else if p = 0 then 1 else p - 2

/-- The digit `j` after the heads have written and moved, as the two tables say. -/
def newDigit (k writes moves tapes j : ℕ) : ℕ :=
  if k = 0 then 0
  else if neighbor (j / k) (entry moves (j % k)) = 0 then entry writes (j % k) % 3
  else digit tapes (k * neighbor (j / k) (entry moves (j % k)) + j % k)

def newTapes (k writes moves tapes : ℕ) : ℕ :=
  ofDigits 3 fun j : Fin (Nat.size tapes + 3 * k) => newDigit k writes moves tapes j

theorem newDigit_lt (k writes moves tapes j : ℕ) : newDigit k writes moves tapes j < 3 := by
  unfold newDigit digit
  split_ifs <;> omega

theorem lt_three_pow_iff {tapes n : ℕ} : tapes < 3 ^ n ↔ ∀ j ≥ n, digit tapes j = 0 := by
  refine ⟨fun h j le => by rw [digit, Nat.div_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by decide) le))], fun h => ?_⟩
  have same (j) (le : n ≤ j) : tapes % 3 ^ j = tapes % 3 ^ n := by
    induction j, le using Nat.le_induction with
    | base => rfl
    | succ j le ih => rw [Nat.mod_pow_succ, ← digit, h j le, ih]; rfl
  rw [← Nat.mod_eq_of_lt ((Nat.le_add_left tapes n).trans_lt (Nat.lt_pow_self (show 1 < 3 by decide))),
    same _ (Nat.le_add_right ..)]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

/-- No digit is lost: the nonblank part of a tape grows by at most two places. -/
theorem digit_newTapes (k writes moves tapes j : ℕ) :
    digit (newTapes k writes moves tapes) j = newDigit k writes moves tapes j := by
  rcases lt_or_ge j (Nat.size tapes + 3 * k) with lt | far
  · exact ofDigits_digit (fun _ => newDigit_lt ..) ⟨j, lt⟩
  rw [newTapes, lt_three_pow_iff.1 (ofDigits_lt fun _ => newDigit_lt ..) j far, newDigit]
  split
  · rfl
  have three : 3 ≤ j / k := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have near : j / k ≤ neighbor (j / k) (entry moves (j % k)) + 2 := by unfold neighbor; split_ifs <;> omega
  have scaled := Nat.mul_le_mul_left k near
  have := Nat.div_add_mod j k
  rw [Nat.mul_add] at scaled
  rw [ite_eq_right (by omega),
    lt_three_pow_iff.1 ((Nat.lt_size_self tapes).trans_le (Nat.pow_le_pow_left (by decide) _)) _ (by omega)]

/-! ## The step -/

/-- The state (0 once the machine has halted), the position in the input, the work tapes and the output. -/
abbrev Snapshot : Type := ℕ × ℕ × ℕ × List Bool

def start (d : ℕ) : Snapshot := (entry d 1, 1, 0, [])

/-- The entries of the description `d` are `2 ^ k` for `k` tapes, the start state and the table of actions. Those of an
action are the next state, the move of the input head, the symbols written, the other heads' moves and the bit printed. -/
def step (d : ℕ) (z : List Bool) (c : Snapshot) : Snapshot :=
  let k := (entry d 0).log2
  let action := entry (entry (entry (entry d 2) (c.1 - 1)) (num (inputCell z c.2.1))) (c.2.2.1 % 3 ^ k)
  if c.1 = 0 then c else
    (entry action 0, min (c.2.1 + entry action 1 - 1) (z.length + 1), newTapes k (entry action 2) (entry action 3) c.2.2.1,
      c.2.2.2 ++ List.replicate (min (entry action 4) 1) (decide (entry action 4 = 2)))

/-! ## The step takes linear space -/

variable {α : Type} {Γ : Context α} {d i k writes moves tapes : α → ℕ} {z : α → List Bool}

theorem fits_log2 (hd : Γ.Computes d) : Γ.Fits fun a => (d a).log2 :=
  hd.fits_natSize.of_le fun _ => (log2_eq_natSize_sub_one _).trans_le (Nat.sub_le ..)

theorem computes_three_pow (hk : Γ.Computes k) (fits : Γ.Fits k) : Γ.Computes fun a => 3 ^ k a :=
  (Computes.const 3).pow hk (((fits.const_mul (Nat.size 3)).add (.const 1)).of_le fun _ =>
    (natSize_pow_le ..).trans_eq (by rw [mul_comm]))

@[space_rule] theorem computes_entry (hd : Γ.Computes d) (hi : Γ.Computes i) : Γ.Computes fun a => entry (d a) (i a) :=
  have low {d : α → ℕ} (hd : Γ.Computes d) : Γ.Computes fun a => low (d a) := hd.sub (hd.log2.two_pow (fits_log2 hd))
  ((low hd).div_pow (low hd.log2) hi).mod (low hd.log2)

@[space_rule] theorem computes_digit (h : Γ.Computes tapes) (hi : Γ.Computes i) :
    Γ.Computes fun a => digit (tapes a) (i a) :=
  (h.div_pow (.const 3) hi).mod (.const 3)

@[space_rule] theorem computes_neighbor (hi : Γ.Computes i) (hk : Γ.Computes k) :
    Γ.Computes fun a => neighbor (i a) (k a) := by
  unfold neighbor
  space

@[space_rule] theorem computes_newTapes (hk : Γ.Computes k) (fits : Γ.Fits k) (hw : Γ.Computes writes)
    (hm : Γ.Computes moves) (h : Γ.Computes tapes) : Γ.Computes fun a => newTapes (k a) (writes a) (moves a) (tapes a) :=
  .ofDigits (fun _ _ => newDigit_lt ..) (.const 3) (by space) (computes_three_pow (by space) (by space)).fits_natSize
    (by unfold newDigit; space)

@[space_rule] theorem computes_inputCell (hz : Γ.Reads z) (hi : Γ.Computes i) : Γ.Computes fun a => inputCell (z a) (i a) :=
  .congr (f := fun a => if i a = 0 then none else (z a)[i a - 1]?) (by space) fun a => by cases i a <;> rfl

@[space_rule] theorem computes_step {c : α → Snapshot} (hd : Γ.Computes d) (hz : Γ.Reads z) (hc : Γ.Computes c) :
    Γ.Computes fun a => step (d a) (z a) (c a) := by
  have short := hc.snd.snd.snd.fits.of_le fun a => length_le_size (c a).2.2.2
  have print {n : α → ℕ} {b : α → Bool} (hn : Γ.Computes n) (hb : Γ.Computes b) :
      Γ.Computes fun a => (c a).2.2.2 ++ List.replicate (min (n a) 1) (b a) :=
    (hc.snd.snd.snd.reads.append (.replicate (hn.min (.const 1)) hb)).computes
      ((short.add (.const 1)).of_le fun a => by simp)
  have first := computes_entry hd (.const 0)
  unfold step
  space [fits_log2 first, computes_three_pow first.log2 (fits_log2 first)]

end RamSpace.Universal
