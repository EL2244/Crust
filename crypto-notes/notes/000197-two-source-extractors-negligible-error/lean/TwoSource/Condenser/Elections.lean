import TwoSource.Basic

/-!
# The elections (Section 11.2)

An election is a tree of NOR gates of depth `2 h + 1`, with voters at its leaves. A vertex is given by its height and
its position in that layer. The roots are `0, 1, …`, and the children of `pos` are `pos * W + a`.

The second input is the label of the roots, and is passed down the tree. The vertices of heights `2 j` and `2 j - 1`
have labels of level `j`. A label is encoded at every second layer, and each grandchild gets one symbol of the
codeword. A label of level 1 gives the seeds of the voters below it.
-/

noncomputable section

namespace TwoSource

/-- The shape of the trees and their components. -/
structure Elections (α Label Seed Advice β : Type) where
  /-- The level of the label at a root. -/
  h : ℕ
  /-- The fan-in below the roots. -/
  W : ℕ
  /-- The fan-in of a root. -/
  W₀ : ℕ
  /-- `symbol j f c` is symbol number `c` of the codeword of a label `f` of level `j + 1`. It has level `j`. -/
  symbol : ℕ → Label → ℕ → Label
  /-- The seeds that a label of level 1 gives. -/
  sample : Label → ℕ → Seed
  /-- A number and a label of level 0, written as one advice string. -/
  advice : ℕ → Label → Advice
  /-- The function that the voters apply to the first input. -/
  extract : α → Seed → Advice → β

namespace Elections

variable {α Label Seed Advice β : Type} (E : Elections α Label Seed Advice β)

/-- The number of children of a vertex of height `i + 1`. -/
def arity (i : ℕ) : ℕ := if i = 2 * E.h then E.W₀ else E.W

/-- **Definition 11.2.** The label of the vertex `pos` of height `i`, when its parent has the label `f`. -/
def childLabel (i pos : ℕ) (f : Label) : Label :=
  if i % 2 = 0 ∧ 0 < i ∧ i < 2 * E.h then E.symbol (i / 2) f (pos % (E.W * E.W)) else f

/-- The two seeds of a voter. Voter number `b` under gate number `a` gets the seeds number `a` and `b`. -/
def seedOf (pos : ℕ) (z : Label) (second : Bool) : Seed :=
  E.sample z (if second then pos % E.W else pos / E.W % E.W)

/-- The two advice strings of a voter: its position, which of the two this is, and one more symbol of its label. -/
def adviceOf (pos : ℕ) (z : Label) (second : Bool) : Advice :=
  E.advice (2 * pos + if second then 1 else 0) (E.symbol 0 z (pos % (E.W * E.W)))

/-- **Definition 11.3.** `value x i pos f`: the vertex `pos` of height `i` with the label `f` has the value 1. A voter
votes 1 if its two strings are equal, that is, if their XOR is zero. -/
def value (x : α) : ℕ → ℕ → Label → Prop
  | 0, pos, z =>
    E.extract x (E.seedOf pos z false) (E.adviceOf pos z false) =
      E.extract x (E.seedOf pos z true) (E.adviceOf pos z true)
  | i + 1, pos, f => ∀ a < E.arity i, ¬value x i (pos * E.W + a) (E.childLabel i (pos * E.W + a) f)

open Classical in
/-- The results of `m` elections. -/
def result (m : ℕ) (x : α) (y : Label) : BitString m := fun r => if E.value x (2 * E.h + 1) r y then 1 else 0

/-- The label that reaches the vertex `pos` of height `i` when the roots have the label `y`. -/
def label (y : Label) (i pos : ℕ) : Label :=
  if i < 2 * E.h then E.childLabel i pos (label y (i + 1) (pos / E.W)) else y

/-! ## Positions and labels -/

variable {E} {i j pos a b W : ℕ} {f y : Label}

theorem child_div (ha : a < W) : (pos * W + a) / W = pos := by
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ha, Nat.add_zero]

theorem child_lt {N : ℕ} (hpos : pos < N) (ha : a < W) : pos * W + a < N * W :=
  Nat.mul_comm W pos ▸ Nat.mul_add_lt_mul_of_lt_of_lt hpos ha

theorem child_mod_sq (hb : b < W) : (pos * W + b) % (W * W) = pos % W * W + b := by
  rw [Nat.mod_mul, Nat.mul_add_mod_of_lt hb, child_div hb, Nat.add_comm, Nat.mul_comm]

theorem childLabel_zero : E.childLabel 0 pos f = f := ite_eq_right (by omega)

theorem childLabel_odd : E.childLabel (2 * j + 1) pos f = f := ite_eq_right (by omega)

theorem childLabel_top (h : 2 * E.h ≤ i) : E.childLabel i pos f = f := ite_eq_right (by omega)

theorem childLabel_even (low : 0 < j) (high : j < E.h) :
    E.childLabel (2 * j) pos f = E.symbol j f (pos % (E.W * E.W)) := by
  rw [childLabel, ite_eq_left (by omega), Nat.mul_div_cancel_left j Nat.two_pos]

theorem label_top (h : 2 * E.h ≤ i) : E.label y i pos = y := by rw [label, ite_eq_right (by omega)]

theorem label_eq (y : Label) (i pos : ℕ) : E.label y i pos = E.childLabel i pos (E.label y (i + 1) (pos / E.W)) := by
  by_cases h : i < 2 * E.h
  · rw [label, ite_eq_left h]
  · rw [label_top (by omega), label_top (by omega), childLabel_top (by omega)]

theorem label_child (ha : a < E.W) :
    E.label y i (pos * E.W + a) = E.childLabel i (pos * E.W + a) (E.label y (i + 1) pos) := by
  rw [label_eq, child_div ha]

theorem label_odd : E.label y (2 * j + 1) pos = E.label y (2 * j + 2) (pos / E.W) := by
  rw [label_eq, childLabel_odd]

theorem label_zero : E.label y 0 pos = E.label y 2 (pos / E.W / E.W) := by
  rw [label_eq, childLabel_zero]
  exact label_odd (j := 0)

theorem result_eq_iff {m : ℕ} {x : α} {σ : BitString m} :
    E.result m x y = σ ↔ ∀ r : Fin m, (E.value x (2 * E.h + 1) r y ↔ σ r = 1) := by
  have bit : ∀ b : ZMod 2, 0 = b ↔ ¬b = 1 := by decide
  refine funext_iff.trans (forall_congr' fun r => ?_)
  by_cases h : E.value x (2 * E.h + 1) r y
  · simp only [result, h, ite_true, true_iff, eq_comm]
  · simp only [result, h, ite_false, false_iff, bit]

end Elections

end TwoSource
