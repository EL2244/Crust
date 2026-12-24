import Bisection.Certificate.Masks

/-! # Moving the entries of a table

Each operation puts every entry where its description says, and makes no digit large. For a block we need only that
no entry grows. -/

namespace Bisection.Certificate

variable {width blocks b c : ℕ} {t : Rows}

/-- All digits in all rows are below `2 ^ 34`. -/
def Rows.Small (t : Rows) : Prop := ∀ i, Certificate.Small (t.row i)

/-! ## Skewing -/

theorem Rows.digit_skewBits (hb : b < blocks) (hc : c < width) (k : ℕ) (t : Rows) (i : ℕ) :
    digit ((t.skewBits width blocks k).row i) (width * b + c) = digit (t.row (i + c % 2 ^ k)) (width * b + c) := by
  induction k generalizing t with
  | zero => simp [skewBits, Nat.mod_one]
  | succ k ih =>
    obtain ⟨inside, -, column⟩ := position_eq hb hc
    have bit (c : ℕ) : ((c.shiftRight k).mod 2).mul (2 ^ 84 - 1) = c / 2 ^ k % 2 * (2 ^ 84 - 1) :=
      congrArg (· % 2 * (2 ^ 84 - 1)) (Nat.shiftRight_eq_div_pow c k)
    simp only [skewBits, ih, row_of, force_eq, bit]
    rw [digit_select (p := c / 2 ^ k % 2 = 1), Nat.mod_pow_succ]
    · obtain h | h := (c / 2 ^ k).mod_two_eq_zero_or_one <;> simp [h, Nat.add_assoc]
    · rw [digit_pattern fun c => by omega, ite_eq_left inside, column]
      split <;> omega

theorem Rows.digit_skew (hb : b < blocks) (hc : c < width) (t : Rows) (i : ℕ) :
    digit ((t.skew width blocks).row i) (width * b + c) = digit (t.row (i + c)) (width * b + c) := by
  have := Nat.lt_log2_self (n := width - 1)
  rw [skew, digit_skewBits hb hc, Nat.mod_eq_of_lt (by omega)]

theorem Rows.Small.skew (small : t.Small) : (t.skew width blocks).Small := by
  rw [Rows.skew]
  induction (width - 1).log2 + 1 generalizing t with
  | zero => exact small
  | succ k ih =>
    rw [skewBits]
    exact ih fun i => by simpa only [row_of, force_eq] using (small _).select (small _) _

/-! ## Transposing -/

private theorem digit_ones (k j : ℕ) : digit (2 ^ (84 * k) - 1) j = if j < k then 2 ^ 84 - 1 else 0 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  split <;> simp only [testBit_digit, Nat.testBit_two_pow_sub_one] <;> simp <;> omega

theorem digit_rotate (hb : b < blocks) (hc : c < width) (k n : ℕ) :
    digit (rotate width (join width (List.range blocks) fun _ => 1) k n) (width * b + c) =
      digit n (width * b + if c < width - k then c + k else c - (width - k)) := by
  have copies (l : List ℕ) (m : ℕ) : (join width l fun _ => 1) * m = join width l fun _ => m := by
    induction l with
    | nil => simp [join_nil]
    | cons i l ih => simp only [join_cons, ← ih, Nat.shiftLeft_eq, Nat.add_mul, Nat.one_mul, Nat.mul_right_comm]
  rw [rotate, digit_select (p := c < width - k), digit_shiftRight, digit_shiftLeft]
  · split
    · exact congrArg _ (by omega)
    · exact (ite_eq_left (by omega)).trans (congrArg _ (by omega))
  · rw [Nat.shiftLeft_eq, ← Nat.mul_sub_one, copies, digit_join_block _ (by simpa using hb) hc, digit_ones]
    exact fun _ j h => by rw [digit_ones, ite_eq_right (by omega)]

theorem Rows.digit_transpose (hb : b < blocks) (hc : c < width) (t : Rows) (i : ℕ) :
    digit ((t.transpose width blocks).row i) (width * b + c) =
      if i < width then digit (t.row c) (width * b + i) else 0 := by
  simp only [transpose, row_of, force_eq, Bool.cond_eq_ite, Nat.blt_eq]
  split
  · rw [digit_rotate hb hc]
    generalize moved : (if c < width - i then c + i else c - (width - i)) = c'
    have hc' : c' < width := by split at moved <;> omega
    have source : (width - i + c') % width = c := by
      split at moved
      · rw [show width - i + c' = c + width by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
      · rw [show width - i + c' = c by omega, Nat.mod_eq_of_lt hc]
    rw [digit_skew hb hc', row_of, source, digit_rotate hb hc']
    exact congrArg _ (by split at moved <;> split <;> omega)
  · exact zero_digit _

theorem Rows.Small.transpose (small : t.Small) : (t.transpose width blocks).Small := fun i => by
  have rotated {starts k n : ℕ} (h : Certificate.Small n) : Certificate.Small (rotate width starts k n) :=
    (h.shiftRight _).select (h.shiftLeft _) _
  simp only [Rows.transpose, row_of, force_eq, Bool.cond_eq_ite]
  split
  · exact rotated (Rows.Small.skew (fun i => rotated (small _)) _)
  · exact .zero

/-! ## Taking a block -/

theorem Rows.row_block (t : Rows) (b i : ℕ) :
    (t.block width b).row i = t.row i >>> (84 * (width * b)) &&& entryMask width 1 := rfl

theorem Rows.small_block (t : Rows) (b : ℕ) : (t.block width b).Small := fun _ => small_and_entryMask _

theorem Rows.short_block (t : Rows) (b i : ℕ) : Short width ((t.block width b).row i) := fun j h =>
  short_and_entryMask _ j (by omega)

theorem Rows.digit_block_le (t : Rows) (b i c : ℕ) :
    digit ((t.block width b).row i) c ≤ if c < width then digit (t.row i) (width * b + c) else 0 := by
  rw [row_block, digit_and_entryMask, digit_shiftRight, Nat.mul_one]
  split <;> omega

end Bisection.Certificate
