import Mathlib
import ConcreteGap.Cut.Certificate.Packed

/-!
# The slots of a number

A number is read in base `2 ^ w`. Masks and shifts act on each slot, and so do sums as long as there is no carry. The second
half of the file says what the loops of `Loops.lean` compute.
-/

namespace ConcreteGap.Certificate
open Finset

/-- The digit `i` of `x` in base `2 ^ w`. -/
def slot (w x i : ℕ) : ℕ := x >>> (w * i) % 2 ^ w

variable {w x y n i : ℕ}

theorem slot_lt (w x i : ℕ) : slot w x i < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)

@[simp] theorem slot_zero (w i : ℕ) : slot w 0 i = 0 := by simp [slot]

theorem testBit_slot (w x i b : ℕ) : (slot w x i).testBit b = (decide (b < w) && x.testBit (w * i + b)) := by
  rw [slot, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem slot_and (w x y i : ℕ) : slot w (x &&& y) i = slot w x i &&& slot w y i := by
  rw [slot, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]; rfl

theorem slot_or (w x y i : ℕ) : slot w (x ||| y) i = slot w x i ||| slot w y i := by
  rw [slot, Nat.shiftRight_or_distrib, Nat.or_mod_two_pow]; rfl

theorem slot_shiftRight (w x k i : ℕ) : slot w (x >>> (w * k)) i = slot w x (k + i) := by
  rw [slot, slot, mul_add, Nat.shiftRight_add]

theorem bit_lt_iff {b : ℕ} (small : b < w) : w * i + b < w * n ↔ i < n := by
  rw [mul_comm w n, ← Nat.div_lt_iff_lt_mul (by omega), Nat.mul_add_div (by omega), Nat.div_eq_of_lt small, add_zero]

theorem slot_shiftLeft (w x k i : ℕ) : slot w (x <<< (w * k)) i = if k ≤ i then slot w x (i - k) else 0 := by
  refine Nat.eq_of_testBit_eq fun b => ?_
  split
  · next le =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
    simp [testBit_slot, mul_add, add_assoc]
  · next gt =>
    by_cases small : b < w
    · simp [testBit_slot, Nat.not_le.2 ((bit_lt_iff small).2 (not_le.1 gt))]
    · simp [testBit_slot, small]

/-- A long field is a run of `n` short slots. -/
theorem slot_slot (w n x u i : ℕ) : slot w (slot (w * n) x u) i = if i < n then slot w x (n * u + i) else 0 := by
  refine Nat.eq_of_testBit_eq fun b => ?_
  by_cases small : b < w
  · split <;> simp [testBit_slot, bit_lt_iff small, mul_add, mul_assoc, add_assoc, *]
  · split <;> simp [testBit_slot, small]

theorem slot_eq_zero (short : x < 2 ^ (w * n)) (beyond : n ≤ i) : slot w x i = 0 := by
  rw [slot, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt
    (short.trans_le (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left w beyond))), Nat.zero_mod]

theorem slot_single (small : x < 2 ^ w) (k i : ℕ) : slot w (x <<< (w * k)) i = if k = i then x else 0 := by
  rw [slot_shiftLeft]
  rcases lt_trichotomy k i with lt | rfl | gt
  · rw [slot_eq_zero (n := 1) (by rwa [mul_one]) (by omega), ite_self, ite_eq_right lt.ne]
  · simp [slot, Nat.mod_eq_of_lt small]
  · rw [ite_eq_right (by omega), ite_eq_right gt.ne']

/-- Without carries, numbers are added slot by slot. -/
theorem slot_add (fits : ∀ i, slot w x i + slot w y i < 2 ^ w) (i : ℕ) : slot w (x + y) i = slot w x i + slot w y i := by
  have next (x i : ℕ) : slot w x (i + 1) = slot w (x / 2 ^ w) i := by
    rw [add_comm, ← slot_shiftRight, mul_one, Nat.shiftRight_eq_div_pow]
  induction i generalizing x y with
  | zero => exact (Nat.add_mod _ _ _).trans (Nat.mod_eq_of_lt (fits 0))
  | succ i ih =>
    rw [next, next, next, Nat.add_div (Nat.two_pow_pos w), ite_eq_right (by exact Nat.not_le.2 (fits 0))]
    exact ih fun j => by simpa only [next] using fits (j + 1)

theorem slot_const_mul {c : ℕ} (fits : ∀ i, c * slot w x i < 2 ^ w) (i : ℕ) : slot w (c * x) i = c * slot w x i := by
  induction c generalizing i with
  | zero => simp
  | succ c ih =>
    simp only [Nat.succ_mul] at fits ⊢
    have earlier := ih fun j => (Nat.le_add_right _ _).trans_lt (fits j)
    rw [slot_add (by simpa only [earlier] using fits), earlier]

theorem slot_linear {ι : Type} {s : Finset ι} {c y : ι → ℕ} (fits : ∀ i, ∑ a ∈ s, c a * slot w (y a) i < 2 ^ w) (i : ℕ) :
    slot w (∑ a ∈ s, c a * y a) i = ∑ a ∈ s, c a * slot w (y a) i := by
  induction s using Finset.cons_induction generalizing i with
  | empty => simp
  | cons a s _ ih =>
    simp only [sum_cons] at fits ⊢
    have first := slot_const_mul fun j => (Nat.le_add_right _ _).trans_lt (fits j)
    have rest := ih fun j => (Nat.le_add_left _ _).trans_lt (fits j)
    rw [slot_add (by simpa only [first, rest] using fits), first, rest]

/-- Small numbers that are put side by side can be read back. -/
theorem slot_pack {c : ℕ → ℕ} (small : ∀ k < n, c k < 2 ^ w) (i : ℕ) :
    slot w (∑ k ∈ range n, c k <<< (w * k)) i = if i < n then c i else 0 := by
  have parts (i : ℕ) : ∑ k ∈ range n, 1 * slot w (c k <<< (w * k)) i = if i < n then c i else 0 := by
    rw [sum_congr rfl fun k mem => by rw [one_mul, slot_single (small k (mem_range.1 mem))]]
    simp
  rw [← parts, ← slot_linear fun j => by rw [parts]; split; exacts [small j ‹_›, Nat.two_pow_pos w]]
  simp only [one_mul]

theorem sum_slots (w x n : ℕ) : ∑ k ∈ range n, slot w x k * (2 ^ w) ^ k = x % 2 ^ (w * n) := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih => rw [sum_range_succ, ih, pow_mul, pow_mul, Nat.mod_pow_succ, slot, Nat.shiftRight_eq_div_pow, pow_mul, mul_comm]

theorem lt_of_shiftRight_eq_zero (zero : Nat.beq (x >>> n) 0 = true) : x < 2 ^ n :=
  Nat.lt_of_div_eq_zero (Nat.two_pow_pos n) (Nat.shiftRight_eq_div_pow x n ▸ Nat.eq_of_beq_eq_true zero)

/-! ## The loops -/

variable {α β : Type}

@[simp] theorem nth_nil (d : α) (i : ℕ) : nth d [] i = d := by simp [nth_eq]

@[simp] theorem nth_cons_zero (d a : α) (l : List α) : nth d (a :: l) 0 = a := rfl

@[simp] theorem nth_cons_succ (d a : α) (l : List α) (i : ℕ) : nth d (a :: l) (i + 1) = nth d l i := by simp [nth_eq]

theorem nth_drop (d : α) (l : List α) (k i : ℕ) : nth d (drop l k) i = nth d l (k + i) := by simp [nth_eq, drop_eq]

theorem withNumeral_eq (n : ℕ) (f : ℕ → α) : withNumeral n f = f n := by cases n <;> rfl

theorem nth_map_or (f : α → β) (d : α) (e : β) (l : List α) (i : ℕ) :
    nth e (map f l) i = f (nth d l i) ∨ nth e (map f l) i = e ∧ nth d l i = d := by
  induction l generalizing i with
  | nil => exact .inr ⟨nth_nil _ _, nth_nil _ _⟩
  | cons a l ih =>
    rw [show map f (a :: l) = f a :: map f l from rfl]
    cases i <;> simp [ih]

theorem nth_map {f : ℕ → ℕ} (zero : f 0 = 0) (l : List ℕ) (i : ℕ) : nth 0 (map f l) i = f (nth 0 l i) :=
  (nth_map_or f 0 0 l i).elim id fun h => by rw [h.1, h.2, zero]

theorem length_map (f : α → β) (l : List α) : (map f l).length = l.length :=
  List.rec rfl (fun _ _ ih => congrArg Nat.succ ih) l

theorem nth_tabulate (d : α) (n : ℕ) (f : ℕ → α) (i : ℕ) : nth d (tabulate n f) i = if i < n then f i else d := by
  suffices ∀ k ≤ n, nth d (Nat.rec [] (fun k rest => f (Nat.sub n (Nat.succ k)) :: rest) k) i =
      if i < k then f (n - k + i) else d by rw [tabulate, this n le_rfl, Nat.sub_self, zero_add]
  intro k le
  induction k generalizing i with
  | zero => exact nth_nil d i
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      refine (nth_cons_succ ..).trans ((ih i (by omega)).trans ?_)
      simp only [Nat.add_lt_add_iff_right, show n - k + i = n - (k + 1) + (i + 1) by omega]

theorem length_tabulate (n : ℕ) (f : ℕ → α) : (tabulate n f).length = n := by
  suffices ∀ k, List.length (Nat.rec [] (fun k rest => f (Nat.sub n (Nat.succ k)) :: rest) k) = k from this n
  exact fun k => Nat.rec rfl (fun _ ih => congrArg Nat.succ ih) k

theorem total_eq (l : List ℕ) : total l = ∑ i ∈ range l.length, nth 0 l i := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [show total (a :: l) = a + total l from rfl, sum_range_succ', ih, add_comm a]

theorem dot_eq (l m : List ℕ) : dot l m = ∑ i ∈ range l.length, nth 0 l i * nth 0 m i := by
  induction l generalizing m with
  | nil => rfl
  | cons a l ih =>
    cases m with
    | nil => simp [show dot (a :: l) [] = 0 from rfl]
    | cons x m => simp [show dot (a :: l) (x :: m) = a * x + dot l m from rfl, sum_range_succ', ih, add_comm (a * x)]

theorem nth_tailSums (l : List ℕ) (k : ℕ) :
    nth 0 (tailSums l) k = ∑ i ∈ range l.length, (if k ≤ i then 1 else 0) * nth 0 l i := by
  induction l generalizing k with
  | nil => exact nth_nil 0 k
  | cons a l ih =>
    rw [show tailSums (a :: l) = (a + nth 0 (tailSums l) 0) :: tailSums l from rfl, List.length_cons, sum_range_succ']
    cases k <;> simp [ih, add_comm a]

theorem horner_eq (n : ℕ) (l : List ℕ) : horner n l = ∑ i ∈ range l.length, nth 0 l i <<< (n * i) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [show horner n (a :: l) = a + horner n l <<< n from rfl, List.length_cons, sum_range_succ', ih]
    simp [Nat.shiftLeft_eq, sum_mul, mul_add, pow_add, mul_assoc, add_comm a]

theorem joinFrom_eq (n count : ℕ) (f : ℕ → ℕ) (depth : ℕ) {start : ℕ} (inside : start < count) :
    joinFrom n count f depth start = ∑ i ∈ range (min (2 ^ depth) (count - start)), f (start + i) <<< (n * i) := by
  induction depth generalizing start with
  | zero => rw [show min (2 ^ 0) (count - start) = 1 by omega, sum_range_one]; rfl
  | succ k ih =>
    change (bif Nat.ble count (start + 2 ^ k) then joinFrom n count f k start
      else joinFrom n count f k start + joinFrom n count f k (start + 2 ^ k) <<< (n * 2 ^ k)) = _
    simp only [Bool.cond_eq_ite, Nat.ble_eq]
    split
    · rw [ih inside, show min (2 ^ (k + 1)) (count - start) = min (2 ^ k) (count - start) by omega]
    · rw [ih inside, ih (by omega), show min (2 ^ k) (count - start) = 2 ^ k by omega,
        show min (2 ^ (k + 1)) (count - start) = 2 ^ k + min (2 ^ k) (count - (start + 2 ^ k)) by omega, sum_range_add]
      simp only [Nat.shiftLeft_eq, sum_mul, add_assoc]
      exact congrArg _ (sum_congr rfl fun i _ => by ring)

theorem slot_join {count : ℕ} {f : ℕ → ℕ} (pos : 0 < count) (small : ∀ k < count, f k < 2 ^ n) (i : ℕ) :
    slot n (join n count f) i = if i < min (2 ^ 16) count then f i else 0 := by
  rw [join, joinFrom_eq _ _ _ _ pos]
  simp only [zero_add]
  exact slot_pack (fun k inside => small k (lt_min_iff.1 inside).2) i

theorem slot_low (n k x : ℕ) (inside : i < k) : slot n (x &&& (1 <<< (n * k) - 1)) i = slot n x i := by
  simpa [slot.eq_1 (n * k), inside, Nat.one_shiftLeft] using slot_slot n k x 0 i

theorem nth_splitOnto (n depth : ℕ) (short : x < 2 ^ (n * 2 ^ depth)) (rest : List ℕ) (i : ℕ) :
    nth 0 (splitOnto n depth x rest) i = if i < 2 ^ depth then slot n x i else nth 0 rest (i - 2 ^ depth) := by
  induction depth generalizing x rest i with
  | zero =>
    change nth 0 (x :: rest) i = _
    cases i <;> simp [slot, Nat.mod_eq_of_lt (show x < 2 ^ n by simpa using short)]
  | succ k ih =>
    change nth 0 (splitOnto n k (bif Nat.beq (x >>> (n * 2 ^ k)) 0 then x else x &&& (1 <<< (n * 2 ^ k) - 1))
      (splitOnto n k (x >>> (n * 2 ^ k)) rest)) i = _
    have low : x &&& (1 <<< (n * 2 ^ k) - 1) = x % 2 ^ (n * 2 ^ k) := by simp [Nat.one_shiftLeft]
    have either : (bif Nat.beq (x >>> (n * 2 ^ k)) 0 then x else x &&& (1 <<< (n * 2 ^ k) - 1)) =
        x &&& (1 <<< (n * 2 ^ k) - 1) := by
      cases zero : Nat.beq (x >>> (n * 2 ^ k)) 0
      · rfl
      · rw [low, Nat.mod_eq_of_lt (lt_of_shiftRight_eq_zero zero)]; rfl
    have high : x >>> (n * 2 ^ k) < 2 ^ (n * 2 ^ k) := by
      rwa [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, ← mul_add, ← mul_two]
    rw [either, ih (low ▸ Nat.mod_lt _ (Nat.two_pow_pos _)), ih high, slot_shiftRight]
    split_ifs <;> first | omega | exact slot_low _ _ _ ‹_› | exact congrArg _ (by omega)

/-- `split` returns the fields of a number, unless it gives up. -/
theorem nth_split (n x i : ℕ) : nth 0 (split n x) i = slot n x i ∨ nth 0 (split n x) i = 0 := by
  unfold split
  generalize 9 = depth
  cases short : Nat.beq (x >>> (n * 2 ^ depth)) 0
  · exact .inr (nth_nil 0 i)
  · rw [Bool.cond_true, nth_splitOnto n depth (lt_of_shiftRight_eq_zero short)]
    split <;> simp

/-- If `allFields` accepts, then every nonzero field passes the test. -/
theorem allFields_sound {test : ℕ → ℕ → Bool} {depth start : ℕ} (passes : allFields n test depth start x = true)
    (nonzero : slot n x i ≠ 0) : test (start + i) (slot n x i) = true := by
  have ne : x ≠ 0 := by rintro rfl; simp at nonzero
  induction depth generalizing start x i with
  | zero =>
    obtain zero | both := Bool.or_eq_true_iff.1 passes
    · exact absurd (Nat.eq_of_beq_eq_true zero) ne
    obtain ⟨short, passes⟩ := Bool.and_eq_true_iff.1 both
    have single := slot_single (lt_of_shiftRight_eq_zero short) 0 i
    rw [show slot n x i = _ from single] at nonzero ⊢
    obtain rfl : 0 = i := by by_contra ne; simp [ne] at nonzero
    exact passes
  | succ k ih =>
    obtain zero | both := Bool.or_eq_true_iff.1 passes
    · exact absurd (Nat.eq_of_beq_eq_true zero) ne
    obtain ⟨low, high⟩ := Bool.and_eq_true_iff.1 both
    rcases lt_or_ge i (2 ^ k) with lt | ge
    · rw [← slot_low n _ x lt] at nonzero ⊢
      exact ih low nonzero fun (zero : x &&& (1 <<< (n * 2 ^ k) - 1) = 0) => by simp [zero] at nonzero
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ge
      rw [← slot_shiftRight] at nonzero ⊢
      rw [← add_assoc]
      exact ih high nonzero fun (zero : x >>> (n * 2 ^ k) = 0) => by simp [zero] at nonzero

end ConcreteGap.Certificate
