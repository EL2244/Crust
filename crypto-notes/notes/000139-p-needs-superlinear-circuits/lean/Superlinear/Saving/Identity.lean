import Superlinear.Indicator
import Superlinear.Saving.Expansion

/-! # Two crossing wires (Lemma 11.1)

    a     a'
      ╲ ╱
      ╱ ╲
    b'    b

Two wires join `a` to `b` and `a'` to `b'`. With `N` bits on each, they send `2N` bits from the top to the bottom, and
`2N` bits from the left to the right. But they are the sum of two terms, of which the first sends about `0.9N` bits from
top to bottom, and the second a little under `2N` bits from left to right.

For one bit, twice the crossing is `β - α`. For `N` bits, expand `∏ᵢ (β i - α i)`, so that a term with `j` factors `α`
has the sign `(-1) ^ j`. In the first sum we replace this sign by a polynomial of low degree, which agrees with it for
`j` near `N / 4`. The second sum is the error. -/

noncomputable section
namespace Superlinear
open Finset

/-- `Ψ` sends `r` bits between `x` and `y`: it is a sum of `2 ^ r` products of a function of `x` and a function of `y`,
whose values are integers of the given height. -/
def Sends {X Y : Type} (r height : ℕ) (Ψ : X → Y → ℝ) : Prop :=
  ∃ (f : X → ℕ → ℝ) (g : Y → ℕ → ℝ), (∀ x z, HasHeight height (f x z)) ∧ (∀ y z, HasHeight height (g y z)) ∧
    ∀ x y, Ψ x y = ∑ z ∈ range (2 ^ r), f x z * g y z

/-- The products may have any names, and only the set `S` of those that can be nonzero has to be small. -/
theorem Sends.of_sum {X Y T : Type} [Fintype T] {r height : ℕ} {f : X → T → ℤ} {g : Y → T → ℤ} {S : Finset T}
    (few : S.card ≤ 2 ^ r) (support : ∀ x, ∀ t ∉ S, f x t = 0) (f_small : ∀ x t, |f x t| ≤ 2 ^ height)
    (g_small : ∀ y t, |g y t| ≤ 2 ^ height) : Sends r height fun x y => ((∑ t, f x t * g y t : ℤ) : ℝ) := by
  -- List the members of `S`, and pad the list with zeros.
  let listed (u : T → ℤ) (z : ℕ) : ℝ := if h : z < S.card then u (S.equivFin.symm ⟨z, h⟩) else 0
  have heights {u : T → ℤ} (small : ∀ t, |u t| ≤ 2 ^ height) (z : ℕ) : HasHeight height (listed u z) := by
    simp only [listed]
    split_ifs
    exacts [⟨⟨_, rfl⟩, by exact_mod_cast small _⟩, .zero]
  refine ⟨fun x => listed (f x), fun y => listed (g y), fun x => heights (f_small x), fun y => heights (g_small y),
    fun x y => ?_⟩
  calc _ = ((∑ t ∈ S, f x t * g y t : ℤ) : ℝ) := by
        rw [sum_subset (subset_univ S) fun t _ outside => by simp [support x t outside]]
    _ = ∑ z ∈ range S.card, listed (f x) z * listed (g y) z := by
        rw [← sum_coe_sort S, ← S.equivFin.symm.sum_comp, ← Fin.sum_univ_eq_sum_range]
        simp [listed]
    _ = _ := sum_subset (range_mono few) fun z _ padding => mul_eq_zero_of_left (dite_eq_right (by simpa using padding)) _

namespace Crossing

/-! ## One bit -/

/-- Between left and right, this is one product. -/
def α (a a' b b' : Bool) : ℤ := (a.toInt - b'.toInt) * (a'.toInt - b.toInt)

/-- This is chosen so that, between top and bottom, `α + β` is one product. -/
def β (a a' b b' : Bool) : ℤ := 2 * (a == a' && b == b').toInt - α a a' b b'

/-- **Equation (11.1).** -/
theorem one_bit : ∀ a a' b b' : Bool, β a a' b b' - α a a' b b' = if a = b ∧ a' = b' then 2 else 0 := by decide

/-- Five products of a function of the top and a function of the bottom. The product `none` is `α + β`. The other four,
one for each value of the top, add up to `α`. -/
def top : Option (Bool × Bool) → Bool → Bool → ℤ
  | none, a, a' => 2 * (a == a').toInt
  | some value, a, a' => (value == (a, a')).toInt

@[inherit_doc top]
def bottom : Option (Bool × Bool) → Bool → Bool → ℤ
  | none, b, b' => (b == b').toInt
  | some value, b, b' => α value.1 value.2 b b'

theorem top_bottom (a a' b b' : Bool) :
    (∑ t, if Option.isSome t then top t a a' * bottom t b b' else 0) = α a a' b b' ∧
    (∑ t, if Option.isSome t then 0 else top t a a' * bottom t b b') = α a a' b b' + β a a' b b' := by
  simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool]
  revert a a' b b'
  decide

/-- Four products of the function `side 2` of the left and the function `side 1` of the right. The first is `α`, and the
other three add up to `β`. -/
def side (factor : ℤ) : Bool × Bool → Bool → Bool → ℤ
  | (true, true), x, y => x.toInt - y.toInt
  | (true, false), x, y => (x != y).toInt
  | (false, value), x, y => factor * (x == value && y == value).toInt

/-- Of these four products, the one that is `α`. -/
def isAlpha (t : Bool × Bool) : Bool := t.1 && t.2

/-- **Equation (11.2).** -/
theorem left_right (a a' b b' : Bool) :
    (∑ t, if isAlpha t then side 2 t a b' * side 1 t a' b else 0) = α a a' b b' ∧
    (∑ t, if isAlpha t then 0 else side 2 t a b' * side 1 t a' b) = β a a' b b' := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  revert a a' b b'
  decide

/-! ## The two sums

For `N` bits, a word of `N` letters names one of these products for each bit. -/

variable {T : Type} {N : ℕ} {c : ℕ → ℤ}

/-- The product, over all bits of the two numbers `x`, of the functions that the word names. -/
def bitwise (f : T → Bool → Bool → ℤ) (x : ℕ × ℕ) (word : Fin N → T) : ℤ :=
  ∏ i, f (word i) (x.1.testBit i) (x.2.testBit i)

variable (N c) in
/-- The expansion with the polynomial `newton c` in place of the sign, as a function of the top and the bottom. -/
def firstSum (x y : ℕ × ℕ) : ℤ :=
  ∑ word : Fin N → _, c (marks Option.isSome word) * bitwise top x word * bitwise bottom y word

variable (c) in
/-- By how much the polynomial misses the sign. -/
def signError (j : ℕ) : ℤ := (-1) ^ j - newton c j

variable (N c) in
/-- What the first sum leaves over, as a function of the left and the right. -/
def secondSum (x y : ℕ × ℕ) : ℤ :=
  ∑ word : Fin N → _, signError c (marks isAlpha word) * bitwise (side 2) x word * bitwise (side 1) y word

theorem bits_eq_iff {x y : ℕ} (hx : x < 2 ^ N) (hy : y < 2 ^ N) : (∀ i : Fin N, x.testBit i = y.testBit i) ↔ x = y := by
  refine ⟨fun same => ?_, fun same _ => same ▸ rfl⟩
  rw [← Nat.mod_eq_of_lt hx, ← Nat.mod_eq_of_lt hy]
  exact Nat.eq_of_testBit_eq fun i => by by_cases hi : i < N <;> simp [hi, fun hi => same ⟨i, hi⟩]

/-- Whatever the polynomial is, the two sums add up to the crossing. -/
theorem firstSum_add_secondSum {a a' b b' : ℕ} (ha : a < 2 ^ N) (ha' : a' < 2 ^ N) (hb : b < 2 ^ N) (hb' : b' < 2 ^ N) :
    firstSum N c (a, a') (b, b') + secondSum N c (a, b') (a', b) = if a = b ∧ a' = b' then 2 ^ N else 0 :=
  let αs (i : Fin N) := α (a.testBit i) (a'.testBit i) (b.testBit i) (b'.testBit i)
  let βs (i : Fin N) := β (a.testBit i) (a'.testBit i) (b.testBit i) (b'.testBit i)
  have first : firstSum N c (a, a') (b, b') = expansion (newton c) αs βs := by
    simp only [firstSum, mul_assoc, bitwise, ← prod_mul_distrib]
    rw [sum_words _ c fun i t => top t (a.testBit i) (a'.testBit i) * bottom t (b.testBit i) (b'.testBit i)]
    simp only [top_bottom, expansion_newton, αs, βs]
  have second : secondSum N c (a, b') (a', b) = expansion (signError c) αs βs := by
    simp only [secondSum, mul_assoc, bitwise, ← prod_mul_distrib]
    rw [sum_words _ _ fun i t => side 2 t (a.testBit i) (b'.testBit i) * side 1 t (a'.testBit i) (b.testBit i)]
    simp only [left_right, αs, βs]
  calc _ = expansion ((-1) ^ ·) αs βs := by
        rw [first, second, ← expansion_add]
        simp only [signError, add_sub_cancel]
    _ = ∏ i, (βs i - αs i) := by simp only [expansion_pow, neg_one_mul, neg_add_eq_sub]
    _ = _ := by
        simp only [αs, βs, one_bit, Fintype.prod_ite_zero, Fin.prod_const, forall_and, bits_eq_iff ha hb,
          bits_eq_iff ha' hb']

/-! ## The polynomial -/

/-- Almost all words of the second sum have between `3N / 16` and `21N / 64` letters `α`. -/
abbrev Typical (N j : ℕ) : Prop := 3 * N / 16 ≤ j ∧ j ≤ 21 * N / 64

/-- The number of typical values. -/
abbrev width (N : ℕ) : ℕ := 21 * N / 64 + 1 - 3 * N / 16

variable (N c) in
/-- The polynomial with the coefficients `c` interpolates the sign at the typical values. -/
structure Interpolates : Prop where
  degree : ∀ i, width N ≤ i → c i = 0
  small : ∀ i, |c i| ≤ 2 ^ (2 * (N + 1) ^ 2)
  agrees : ∀ j, Typical N j → signError c j = 0

theorem exists_interpolates (N : ℕ) : ∃ c, Interpolates N c := by
  obtain ⟨c, degree, small, agrees⟩ := interpolate_sign (3 * N / 16) (width N) 1
  refine ⟨c, degree, fun i => (small i).trans ?_, fun j typical => ?_⟩
  · rw [abs_one, mul_one, sq, ← Nat.mul_assoc]
    exact pow_le_pow_right₀ (by decide) (Nat.mul_le_mul (by omega) (by unfold width; omega))
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le typical.1
    rw [signError, agrees i (by unfold width; omega), one_mul, sub_self]

/-! ## Counting the products -/

/-- The words of the first sum that the degree allows. The letter `none` has the weight 32. -/
theorem card_low_degree (N : ℕ) :
    #{word : Fin N → Option (Bool × Bool) | marks Option.isSome word < width N} ≤ 2 ^ (57 * N / 64 + 11) := by
  unfold width
  refine le_two_pow_of_log 83 16 (few_words (!·.isSome) (e := 5) (total := 36) (N - (21 * N / 64 + 1 - 3 * N / 16))
    (fun word low => ?_) (by simp [Fintype.sum_option])) (by decide) (by omega)
  have := And.intro (mem_filter.1 low).2 (marks_add_unmarked Option.isSome word)
  omega

/-- The words of the second sum that are not typical. -/
theorem card_atypical (N : ℕ) :
    #{word : Fin N → Bool × Bool | ¬Typical N (marks isAlpha word)} ≤ 2 ^ (511 * N / 256 + 2) := by
  -- To count the words with too few letters `α`, give the other three letters the weight 2.
  have tooFew : #{word : Fin N → Bool × Bool | marks isAlpha word < 3 * N / 16} ≤ 2 ^ (511 * N / 256 + 1) := by
    refine le_two_pow_of_log 719 256 (few_words (!isAlpha ·) (e := 1) (total := 7) (N - 3 * N / 16)
      (fun word few => ?_) (by simp [Fintype.sum_prod_type, isAlpha])) (by decide +kernel) (by omega)
    have := And.intro (mem_filter.1 few).2 (marks_add_unmarked isAlpha word)
    omega
  -- To count those with too many, give `α` the weight 2.
  have tooMany : #{word : Fin N → Bool × Bool | 21 * N / 64 < marks isAlpha word} ≤ 2 ^ (511 * N / 256 + 1) :=
    le_two_pow_of_log 595 256 (few_words isAlpha (e := 1) (total := 5) (21 * N / 64 + 1)
      (fun _ many => (mem_filter.1 many).2) (by simp [Fintype.sum_prod_type, isAlpha])) (by decide +kernel) (by omega)
  refine le_trans (card_le_card fun word => ?_)
    (((card_union_le _ _).trans (Nat.add_le_add tooFew tooMany)).trans (Nat.two_pow_succ _).ge)
  simp only [mem_union, mem_filter, mem_univ, true_and, Typical]
  omega

/-! ## The heights -/

theorem abs_bitwise_le {f : T → Bool → Bool → ℤ} (small : ∀ t x y, |f t x y| ≤ 2) (x : ℕ × ℕ) (word : Fin N → T) :
    |bitwise f x word| ≤ 2 ^ N := by
  rw [bitwise, abs_prod]
  exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => small _ _ _).trans (by simp)

theorem Interpolates.abs_signError_le (interpolates : Interpolates N c) {j : ℕ} (le : j ≤ N) :
    |signError c j| ≤ 2 ^ (N + 2 * (N + 1) ^ 2 + 1) := by
  have polynomial : |newton c j| ≤ 2 ^ (N + 2 * (N + 1) ^ 2) :=
    ((abs_newton_le interpolates.small j).trans (pow_add _ _ _).ge).trans (pow_le_pow_right₀ (by decide) (by omega))
  have sign : |(-1 : ℤ) ^ j| ≤ 2 ^ (N + 2 * (N + 1) ^ 2) := (abs_neg_one_pow j).trans_le (one_le_pow₀ (by decide))
  rw [pow_succ (2 : ℤ), mul_two]
  exact (abs_sub _ _).trans (add_le_add sign polynomial)

/-- Both sums have this form: a coefficient for each word, which vanishes outside a small set `S`, times one small
factor for each bit on either side. -/
theorem sends_of_words [Fintype T] {r h : ℕ} {coefficient : (Fin N → T) → ℤ} {f g : T → Bool → Bool → ℤ}
    {S : Finset (Fin N → T)} (few : S.card ≤ 2 ^ r) (support : ∀ word ∉ S, coefficient word = 0)
    (height : ∀ word, |coefficient word| ≤ 2 ^ h) (room : h + N ≤ 512 * (N + 1) ^ 2)
    (f_small : ∀ t x y, |f t x y| ≤ 2) (g_small : ∀ t x y, |g t x y| ≤ 2) :
    Sends r (512 * (N + 1) ^ 2) fun x y =>
      ((∑ word, coefficient word * bitwise f x word * bitwise g y word : ℤ) : ℝ) := by
  refine .of_sum few (fun x word outside => by rw [support word outside, zero_mul]) (fun x word => ?_)
    fun y word => (abs_bitwise_le g_small y word).trans (pow_le_pow_right₀ (by decide) (by omega))
  refine le_trans ?_ (pow_le_pow_right₀ (by decide) room)
  rw [abs_mul, pow_add]
  exact mul_le_mul (height word) (abs_bitwise_le f_small x word) (abs_nonneg _) (by positivity)

/-- **Step 4.** Because of the low degree, the first sum sends few bits from top to bottom. -/
theorem Interpolates.firstSum_sends (interpolates : Interpolates N c) :
    Sends (57 * N / 64 + 11) (512 * (N + 1) ^ 2) fun x y => firstSum N c x y :=
  have := Nat.le_self_pow two_ne_zero (N + 1)
  sends_of_words (card_low_degree N) (fun word high => interpolates.degree _ (by simpa using high))
    (fun _ => interpolates.small _) (by omega) (by decide) (by decide)

/-- **Step 5.** Because the typical words drop out, the second sum sends few bits from left to right. -/
theorem Interpolates.secondSum_sends (interpolates : Interpolates N c) :
    Sends (511 * N / 256 + 2) (512 * (N + 1) ^ 2) fun x y => secondSum N c x y :=
  have := Nat.le_self_pow two_ne_zero (N + 1)
  sends_of_words (card_atypical N)
    (fun word outside => interpolates.agrees _ (of_not_not fun h => outside (mem_filter.2 ⟨mem_univ _, h⟩)))
    (fun word => interpolates.abs_signError_le (Nat.le.intro (marks_add_unmarked isAlpha word)))
    (by omega) (by decide) (by decide)

end Crossing

open Crossing in
/-- **Lemma 11.1.** Up to the factor `2 ^ N`, two crossing wires of `N` bits are the sum of a function that sends
`r ≤ 0.9N + 52` bits from top to bottom, and one that sends `r' ≤ 1.997N + 2` bits from left to right. -/
theorem crossing_wires (N : ℕ) : ∃ (r r' : ℕ) (vertical horizontal : ℕ × ℕ → ℕ × ℕ → ℝ),
    10 * r ≤ 9 * N + 512 ∧ 256 * r' ≤ 511 * N + 512 ∧
    Sends r (512 * (N + 1) ^ 2) vertical ∧ Sends r' (512 * (N + 1) ^ 2) horizontal ∧
    ∀ a < 2 ^ N, ∀ a' < 2 ^ N, ∀ b < 2 ^ N, ∀ b' < 2 ^ N,
      vertical (a, a') (b, b') + horizontal (a, b') (a', b) = 2 ^ N * 𝟙[a = b ∧ a' = b'] := by
  obtain ⟨c, interpolates⟩ := exists_interpolates N
  refine ⟨_, _, _, _, by omega, by omega, interpolates.firstSum_sends, interpolates.secondSum_sends,
    fun a ha a' ha' b hb b' hb' => ?_⟩
  rw [← Int.cast_add, firstSum_add_secondSum ha ha' hb hb']
  split_ifs with same <;> simp [same]

end Superlinear
