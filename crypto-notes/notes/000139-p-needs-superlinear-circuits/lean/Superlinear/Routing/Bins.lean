import Superlinear.Routing.Tools

/-! # Bin placement (Section 17.2)

Each item of a cell names a *port*, and every port has a bin with room for `2 ^ c` items. One pass numbers the items by
their ports. A second pass sends each item to the place in its bin that its number gives. The items whose numbers are
too large overflow, and stay where they are. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
set_option synthInstance.maxSize 4096
variable {O : Oracle} {S Port α : Type} [Fintype S] [Fintype Port] [DecidableEq Port] {N n κ w : ℕ}
variable (port : α → Port) (c v : ℕ) (x : S → Bool × α)

/-- The number of earlier items of the cell `x` that have the same port as the item at a given location. -/
def queueNumber : S → ℕ := numberOf placeOf fun s => ((x s).1, port (x s).2)

/-- The number of items that have the port `q`. -/
def queueLength (q : Port) : ℕ := total x fun a => if port a = q then 1 else 0

/-- The items that do not fit into their bins. -/
def overflowing (s : S) : Bool × α := (decide ((x s).1 ∧ ¬queueNumber port x s < 2 ^ c), (x s).2)

omit [Fintype Port] in
/-- The items with the port `q` have the numbers 0, 1, 2, ..., each once. -/
theorem sum_queueNumber (q : Port) (f : ℕ → ℕ) :
    ∑ s, (if (x s).1 ∧ port (x s).2 = q then f (queueNumber port x s) else 0) =
      ∑ k ∈ range (queueLength port x q), f k := by
  simpa only [queueNumber, queueLength, total, card_filter, Prod.mk.injEq, ite_and] using
    sum_numberOf (fun s => ((x s).1, port (x s).2)) (true, q) f

/-- Each bin leaves out as many items as exceed its capacity. -/
theorem numItems_overflowing : numItems (overflowing port c x) = ∑ q, (queueLength port x q - 2 ^ c) := by
  have late (m : ℕ) : m - 2 ^ c = ∑ k ∈ range m, if k < 2 ^ c then 0 else 1 := by
    simp only [sum_ite, sum_const_zero, not_lt, range_eq_Ico, Ico_filter_le]
    simp
  simp only [late, ← sum_queueNumber]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  by_cases present : (x s).1 <;> by_cases early : queueNumber port x s < 2 ^ c <;>
    simp [overflowing, present, early, -not_lt]

variable [Strings α]

/-- An item that fits becomes a letter. Its destination is its port and its number. -/
def binLetters (s : S) : Letter (Port × Word c) v :=
  (decide ((x s).1 ∧ queueNumber port x s < 2 ^ c), (port (x s).2, bin c (queueNumber port x s)), recode (Word v) (x s))

/-- The contents of the bins. -/
def binned (place : Port × Word c) : Bool × α := recode (Bool × α) (bin v (inbox (binLetters port c v x) place))

omit [Fintype Port] in
/-- No two items are sent to the same place. -/
theorem binLetters_distinct (i j : S) (hi : (binLetters port c v x i).1) (hj : (binLetters port c v x j).1)
    (same : (binLetters port c v x j).2.1 = (binLetters port c v x i).2.1) : j = i := by
  obtain ⟨present, early⟩ := of_decide_eq_true hi
  obtain ⟨present', early'⟩ := of_decide_eq_true hj
  obtain ⟨samePort, sameNumber⟩ := Prod.mk.inj same
  exact numberOf_injective (key := fun s => ((x s).1, port (x s).2)) (Prod.ext (present'.trans present.symm) samePort)
    (bin_injOn early' early sameNumber)

/-- Every item is either in the bin of its port or overflows, and the bins hold nothing else. -/
theorem binned_add_overflowing (fits : len α < v) (φ : Port → α → ℕ) :
    ∑ q, total (fun k => binned port c v x (q, k)) (φ q) + total (overflowing port c x) (fun a => φ (port a) a) =
      total x fun a => φ (port a) a := by
  have onePlace (place : Port × Word c) := apply_inbox (p := place) (binLetters_distinct port c v x)
    (ψ := fun y => if (recode (Bool × α) y).1 then φ place.1 (recode (Bool × α) y).2 else 0)
    (by simp [recode_zero_flag])
  have decode (y : Bool × α) : recode (Bool × α) (recode (Word v) y) = y := recode_recode (by lengths; omega) y
  -- Turn the sum over the places into a sum over the letters, and compare item by item.
  refine (congrArg (· + _) ((Fintype.sum_prod_type _).symm.trans (sum_congr rfl fun t _ => onePlace t))).trans ?_
  simp only [total]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  by_cases present : (x s).1 <;> by_cases early : queueNumber port x s < 2 ^ c <;>
    simp [binLetters, overflowing, decode, present, early, -not_lt]

/-! ## The program

A cell has at most `2 * 2 ^ n` locations, and its bins have that many places in all. So a pass is over `2 ^ (n + 2)`
items. -/

variable [Strings Port] {port c v}

omit [Fintype Port] [Strings α] [Strings Port] in
theorem num_bin_queueNumber (slots : Fintype.card S ≤ 2 * 2 ^ n) (wide : n < v) (s : S) :
    num (bin v (queueNumber port x s)) = queueNumber port x s :=
  num_bin ((numberOf_lt _ _ s).trans_le (slots.trans (Nat.pow_succ' ▸ Nat.pow_le_pow_right two_pos wide)))

omit [Fintype Port] in
/-- One pass numbers the items of a cell by their ports. -/
theorem computes_queueNumber (M : Multiprefix O N (n + 2) κ w) (slots : Fintype.card S ≤ 2 * 2 ^ n)
    (ports : len Port ≤ n + 1) (circuit : HasCirc port v) (wide : w ≤ v) :
    Computes O N (fun (x : S → Bool × α) s => bin v (queueNumber port x s)) (26 * (κ * 2 ^ n * v)) := by
  have room := Nat.pow_add 2 n 2
  have numbers := M.number (K := Bool × Port) placeOf_injective (fun s : S => (placeOf_lt s).trans_le (by omega))
    (by lengths; omega) wide
  refine (numbers.on (s := Fintype.card S * v) _ fun (x : S → Bool × α) s => ((x s).1, port (x s).2)).le ?_
  rw [room]
  linarith [M.units wide (2 ^ n), Nat.mul_le_mul_right v slots]

/-- **Bin placement** takes two passes. -/
theorem bin_placement (M : Multiprefix O N (n + 2) κ w) (slots : Fintype.card S ≤ 2 * 2 ^ n)
    (bins : len Port + c = n + 1) (circuit : HasCirc port v) (fits : len α < v) (wide : w ≤ v) :
    Computes O N (fun x : S → Bool × α => (binned port c v x, overflowing port c x)) (200 * (κ * 2 ^ n * v)) := by
  have places : Fintype.card Port * 2 ^ c = 2 * 2 ^ n := by rw [card_strings, ← Nat.pow_add, bins, Nat.pow_succ']
  have room := Nat.pow_add 2 n 2
  have numbers := computes_queueNumber M slots (by omega) circuit wide
  have send := M.deliver (ι := S) (ι' := Port × Word c) (K := Port × Word c) (wide := wide)
  have inboxes := numbers.call send fun (x, number) =>
    (fun s => (decide ((x s).1 ∧ num (number s) < 2 ^ c), (port (x s).2, bin c (num (number s))),
      recode (Word v) (x s)), fun place => place)
  have program := (numbers.pair inboxes).map fun (x, number, received) =>
    (fun place => recode (Bool × α) (received place), fun s => (decide ((x s).1 ∧ ¬num (number s) < 2 ^ c), (x s).2))
  refine program.finish (fun x _ => ?value) ?cost
  case value =>
    simp only [num_bin_queueNumber x slots (show n < v by have := M.wide; omega)]
    rfl
  case cost =>
    have item : len α + 1 ≤ v := fits
    lengths
    rw [places, room]
    linarith [M.units wide (2 ^ n), Nat.two_pow_pos n, Nat.mul_le_mul_right v slots, Nat.mul_le_mul slots item,
      Nat.mul_le_mul_left (2 ^ n) item]

end Superlinear.Recursion
