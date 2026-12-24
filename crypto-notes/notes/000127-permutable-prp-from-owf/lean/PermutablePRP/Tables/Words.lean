import Shared.Complexity.PolyTime.Binary.Nat

/-!
# Points and their prefixes

A point below `N` is written with `width N` bits. A string is stored with its *last* bit first, so that the paper's `ua` is
`a :: u`, and "`u` is a prefix of `x`" is `u <:+ x`. A prefix stands for an interval of rows or of columns.
-/

noncomputable section
namespace PermutablePRP
open Complexity Finset

/-- A string of bits, last bit first. -/
abbrev Word : Type := List Bool

/-- The paper's `n`. -/
abbrev width (N : ℕ) : ℕ := Nat.clog 2 N

variable {N n : ℕ} {u v w : Word}

/-- The string of a point. -/
def word (x : Fin N) : Word := (List.range (width N)).map x.val.testBit

/-- The number with the digits `u`. -/
def number (u : Word) : ℕ := Nat.ofDigits 2 (u.map Bool.toNat)

theorem number_cons (a : Bool) (u : Word) : number (a :: u) = (number u).bit a := by
  simp [number, Nat.ofDigits_cons, Nat.bit_val, add_comm]

theorem testBit_number (u : Word) (i : ℕ) : (number u).testBit i = u.getD i false := by
  induction u generalizing i with
  | nil => simp [number]
  | cons a u ih =>
    cases i <;> simp only [number_cons, Nat.testBit_bit_zero, Nat.testBit_bit_succ, ih, List.getD_cons_zero, List.getD_cons_succ]

@[simp] theorem length_word (x : Fin N) : (word x).length = width N := by simp [word]

theorem width_le (h : N ≤ 2 ^ n) : width N ≤ n := Nat.clog_le_of_le_pow h

theorem lt_two_pow_width (x : Fin N) : x.val < 2 ^ width N := x.2.trans_le (Nat.le_pow_clog one_lt_two N)

@[simp] theorem number_word (x : Fin N) : number (word x) = x := by
  refine (Nat.eq_of_testBit_eq fun i => ?_).trans (Nat.mod_eq_of_lt (lt_two_pow_width x))
  by_cases h : i < width N <;> simp [testBit_number, word, h]

@[simp] theorem word_inj {x y : Fin N} : word x = word y ↔ x = y :=
  ⟨fun h => Fin.ext (by simpa using congrArg number h), congrArg word⟩

theorem suffix_word_of_length {x : Fin N} (h : u.length = width N) : u <:+ word x ↔ u = word x :=
  ⟨fun s => s.eq_of_length (by simpa using h), fun e => e ▸ List.suffix_rfl⟩

/-! ## Proper prefixes -/

/-- The proper prefixes of a string, longest first. -/
def prefixes (u : Word) : List Word := u.tails.tail

@[simp] theorem prefixes_nil : prefixes [] = [] := rfl

theorem prefixes_cons (a : Bool) (u : Word) : prefixes (a :: u) = u :: prefixes u := by cases u <;> rfl

@[simp] theorem length_prefixes (u : Word) : (prefixes u).length = u.length := by simp [prefixes]

theorem mem_prefixes_cons {a : Bool} : u ∈ prefixes (a :: w) ↔ u <:+ w := List.mem_tails u w

theorem mem_prefixes : u ∈ prefixes w ↔ u <:+ w ∧ u.length < w.length := by
  rcases w with _ | ⟨a, w⟩
  · simp
  · rw [mem_prefixes_cons, List.suffix_cons_iff]
    exact ⟨fun h => ⟨.inr h, Nat.lt_succ_of_le h.length_le⟩, fun ⟨h, lt⟩ => h.resolve_left (by rintro rfl; simp at lt)⟩

theorem mem_prefixes_iff_exists : u ∈ prefixes w ↔ ∃ a, a :: u <:+ w := by
  induction w with
  | nil => simp
  | cons a w ih => simp only [prefixes_cons, List.mem_cons, ih, List.suffix_cons_iff, exists_or, List.cons.injEq, exists_eq_left]

theorem mem_prefixes_of_suffix (h : u <:+ v) (h' : v ∈ prefixes w) : u ∈ prefixes w :=
  mem_prefixes.2 ⟨h.trans (mem_prefixes.1 h').1, h.length_le.trans_lt (mem_prefixes.1 h').2⟩

theorem prefixes_suffix (h : u <:+ w) : prefixes u <:+ prefixes w := by
  obtain ⟨t, rfl⟩ := h
  induction t with
  | nil => exact List.suffix_rfl
  | cons a t ih => exact ih.trans (List.tail_suffix (t ++ u).tails)

/-! ## Additive functions of an interval -/

/-- The value on an interval is the sum of the values on its two halves. -/
def Splits (n : ℕ) (f : Word → ℕ) : Prop := ∀ u : Word, u.length < n → f (false :: u) + f (true :: u) = f u

/-- A point whose string begins with `u` goes on with exactly one of the two bits. -/
theorem splits_card {α : Type} (s : Finset α) (f : α → Fin N) : Splits (width N) fun u => #{x ∈ s | u <:+ word (f x)} := by
  intro u short
  simp only [card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have either : u <:+ word (f x) ↔ false :: u <:+ word (f x) ∨ true :: u <:+ word (f x) := by
    simpa [mem_prefixes, short] using mem_prefixes_iff_exists (u := u) (w := word (f x))
  have notBoth (h : false :: u <:+ word (f x)) (h' : true :: u <:+ word (f x)) : False := by
    simpa using (List.suffix_of_suffix_length_le h h' le_rfl).eq_of_length rfl
  split_ifs <;> simp_all

namespace Splits
variable {f g : Word → ℕ}

theorem le (h : Splits n f) (hu : u.length ≤ n) : f u ≤ f [] := by
  induction u with
  | nil => rfl
  | cons a u ih => have := h u hu; have := ih (Nat.le_of_succ_le hu); cases a <;> omega

/-- Such a function is determined by its values on single points. -/
theorem ext (hf : Splits n f) (hg : Splits n g) (points : ∀ w : Word, w.length = n → f w = g w) (hu : u.length ≤ n) :
    f u = g u := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hu
  induction k generalizing u with
  | zero => exact points u hk.symm
  | succ k ih =>
    have half (a : Bool) : f (a :: u) = g (a :: u) := ih (by simp; omega) (by simp; omega)
    rw [← hf u (by omega), ← hg u (by omega), half, half]

/-- If the total is 1, then it all sits on one point. -/
theorem exists_point (h : Splits n f) (one : f [] = 1) :
    ∃ w : Word, w.length = n ∧ ∀ u : Word, u.length = n → f u = if u = w then 1 else 0 := by
  induction n with
  | zero => exact ⟨[], rfl, by simpa⟩
  | succ n ih =>
    obtain ⟨w, hw, eq⟩ := ih fun u hu => h u (by omega)
    refine ⟨decide (f (true :: w) = 1) :: w, by simpa, ?_⟩
    rintro (_ | ⟨a, u⟩) hu
    · simp at hu
    · have hu : u.length = n := by simpa using hu
      have sum := (h u (by omega)).trans (eq u hu)
      simp only [List.cons.injEq]
      by_cases same : u = w
      · subst same
        cases a <;> simp at sum ⊢ <;> split_ifs <;> omega
      · cases a <;> simp [same] at sum ⊢ <;> omega

end Splits

/-! ## The number of points in an interval -/

/-- The paper's `N_u`. -/
def size (N : ℕ) (u : Word) : ℕ := #{x : Fin N | u <:+ word x}

theorem splits_size : Splits (width N) (size N) := splits_card univ id

@[simp] theorem size_nil : size N [] = N := by simp [size]

@[simp] theorem size_word (x : Fin N) : size N (word x) = 1 := by simp [size, suffix_word_of_length, filter_eq]

theorem exists_of_size_pos (hu : u.length = width N) (h : 0 < size N u) : ∃ x : Fin N, u = word x := by
  obtain ⟨x, hx⟩ := card_pos.1 h
  exact ⟨x, by simpa [suffix_word_of_length hu] using hx⟩

theorem suffix_word_iff {k : ℕ} (h : width N = u.length + k) (x : Fin N) : u <:+ word x ↔ x.val / 2 ^ k = number u := by
  have drop (w : Word) : number w / 2 ^ k = number (w.drop k) :=
    Nat.eq_of_testBit_eq fun i => by simp [testBit_number, Nat.testBit_div_two_pow, add_comm]
  rw [List.suffix_iff_eq_drop, length_word, h, Nat.add_sub_cancel_left, ← number_word x, drop, eq_comm]
  refine ⟨congrArg number, fun same => List.ext_getElem (by simp [h]) fun i hx hu => ?_⟩
  rw [← List.getD_eq_getElem _ false hx, ← List.getD_eq_getElem _ false hu, ← testBit_number, same, testBit_number]

theorem size_eq (N : ℕ) (u : Word) : size N u =
    if u.length ≤ width N then min (2 ^ (width N - u.length)) (N - number u * 2 ^ (width N - u.length)) else 0 := by
  split_ifs with h
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
    have interval (M : ℕ) : ∑ x ∈ range M, (if x / 2 ^ k = number u then 1 else 0) = min (2 ^ k) (M - number u * 2 ^ k) := by
      induction M with
      | zero => simp
      | succ M ih =>
        have := Nat.two_pow_pos k
        rw [sum_range_succ, ih]
        simp only [Nat.div_eq_iff this]
        split_ifs <;> omega
    rw [size, card_filter, hk, Nat.add_sub_cancel_left, ← interval, ← Fin.sum_univ_eq_sum_range]
    simp only [suffix_word_iff hk]
  · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun x _ s => h (by simpa using s.length_le))

/-! ## Running times -/

variable {α : Type} {e : α → Tree} {N : α → ℕ} {u : α → Word}

@[ptime] theorem ptime_word {x : ∀ a, Fin (N a)} (hN : BTime e N) (hx : BTime e fun a => (x a).val) :
    PTime e fun a => word (x a) := by
  unfold word
  polytime

@[ptime] theorem btime_number (hu : PTime e u) : BTime e fun a => number (u a) := by
  have eq (u : Word) : number u = ∑ i ∈ range u.length, if u.getD i false then 2 ^ i else 0 := by
    induction u with
    | nil => rfl
    | cons a u ih => cases a <;> simp [number_cons, ih, sum_range_succ', mul_sum, pow_succ']
  simp only [eq]
  polytime

@[ptime] theorem pdec_suffix {w : α → Word} (hu : PTime e u) (hw : PTime e w) : PDec e fun a => u a <:+ w a :=
  (PDec.isPrefix hu.reverse hw.reverse).congr fun _ => List.reverse_prefix.symm

@[ptime] theorem ptime_prefixes (hu : PTime e u) : PTime e fun a => prefixes (u a) := by
  have eq (u : Word) : prefixes u = (List.range u.length).map fun i => u.drop (i + 1) :=
    List.ext_getElem (by simp) (by simp [prefixes])
  simp only [eq]
  polytime

@[ptime] theorem btime_size (hN : BTime e N) (hu : PTime e u) : BTime e fun a => size (N a) (u a) := by
  simp only [size_eq]
  polytime

end PermutablePRP
