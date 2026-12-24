import Mathlib

/-!
# Expansions

Congruences modulo 1 cannot be multiplied, so we keep exact identities for as long as we can, and discard the integers
and the small terms only at the very end (`Expands.truncate`).

One *round* writes an integer in binary, as `∑ 2 ^ j * Z j` with integer digits `Z j`, and splits each digit into terms.
A term has three counters: the *place* `j` of its digit, the *exponent* of the power of 2 in front of it, and a
*weight*. Terms of large weight are tiny. In the next round each term is expanded again. The counters of a product are
the sums of the counters, so any number of bundles of wires can be expanded at once. This is our form of the paper's
schemes.
-/

noncomputable section

namespace ThresholdCircuits

open Finset

/-- The three counters of a round. -/
inductive Counter | place | exponent | weight
  deriving DecidableEq

instance : Fintype Counter := ⟨{.place, .exponent, .weight}, by rintro ⟨⟩ <;> simp⟩

/-- The counters of a term, round by round. -/
abbrev Counters : Type := ℕ → Counter → ℤ

namespace Counters

/-- The total exponent of the rounds from `r` up to `n`. -/
def exponent (r n : ℕ) (κ : Counters) : ℤ := ∑ i ∈ range n, if r ≤ i then κ i .exponent else 0

/-- `n` rounds with the counters `κ`, and then rounds with the counters `κ'`. -/
def append (n : ℕ) (κ κ' : Counters) : Counters := fun r => if r < n then κ r else κ' (r - n)

/-- The counter `k` is `x` in every round, and the others are zero. -/
def only (k : Counter) (x : ℤ) : Counters := fun _ k' => if k' = k then x else 0

/-- No counter exceeds `B` in absolute value. -/
def Bounded (κ : Counters) (B : ℕ) : Prop := ∀ r k, |κ r k| ≤ B

/-- `φ` depends only on the rounds before `r`, and on the counters `ks` of round `r`. -/
def KnownAt {α : Type} (r : ℕ) (ks : List Counter) (φ : Counters → α) : Prop :=
  ∀ κ κ' : Counters, (∀ i < r, κ i = κ' i) → (∀ k ∈ ks, κ r k = κ' r k) → φ κ = φ κ'

/-- The terms that matter for `a / 2 ^ X` modulo 1, at precision `P`. In each round, the digit is behind the binary
point, and the weight is at most `P`. -/
def Accepted (n : ℕ) (X P : ℤ) (κ : Counters) : Prop :=
  ∀ r < n, κ r .place + exponent 0 r κ < X ∧ κ r .weight ≤ P

end Counters

open Counters

variable {O : Type} [Fintype O]

/-- The terms, as parts of their digits in round `r`, added up with the coefficients `φ`. -/
def digitSum (n r : ℕ) (κ : O → Counters) (val : O → ℤ) (φ : Counters → ℝ) : ℝ :=
  ∑ o, φ (κ o) * 2 ^ (exponent r n (κ o) - κ o r .place) * val o

/-- In `n` rounds, the integer `a` expands into the integers `val o`, with the counters `κ o`. -/
structure Expands (n : ℕ) (a : ℤ) (κ : O → Counters) (val : O → ℤ) (mass : ℝ) : Prop where
  nonneg : 0 ≤ mass
  /-- The identity is exact. -/
  sum_eq : ∑ o, (2 : ℝ) ^ exponent 0 n (κ o) * val o = a
  /-- The digits are integers. -/
  integral : ∀ r < n, ∀ φ : Counters → ℤ, KnownAt r [.place] φ → ∃ z : ℤ, digitSum n r κ val (φ ·) = z
  /-- The parts of the digits, each multiplied by `2 ^ weight`, have `ℓ₁`-norm at most `mass`. -/
  small : ∀ r < n, ∀ φ : Counters → ℝ, KnownAt r [.place, .weight] φ → ∀ c : ℝ, (∀ k, |φ k| ≤ c * 2 ^ k r .weight) →
    |digitSum n r κ val φ| ≤ c * mass

/-- The function `T` expands, entry by entry, into at most `count` functions. Each of them, with its counters,
satisfies `Q`. -/
def ExpandsInto {Ω : Type} (n : ℕ) (T : Ω → ℤ) (mass : ℝ) (count : ℕ) (Q : Counters → (Ω → ℤ) → Prop) : Prop :=
  ∃ (O : Type) (_ : Fintype O) (κ : O → Counters) (G : O → Ω → ℤ),
    Fintype.card O ≤ count ∧ (∀ ω, Expands n (T ω) κ (G · ω) mass) ∧ ∀ o, Q (κ o) (G o)

/-- A number of rounds, each with a price for its weight. Our guarantees say that the cost of a term is at most what we
want plus its `excess`. Such inequalities add up over the factors of a product, and an accepted term has a small
excess. -/
structure Rounds where
  count : ℕ
  price : ℕ → ℝ
  price_nonneg : ∀ r, 0 ≤ price r

namespace Rounds

/-- The total price of the weights of a term. -/
def excess (R : Rounds) (κ : Counters) : ℝ := ∑ r ∈ range R.count, R.price r * κ r .weight

/-- The price of a unit of weight in every round. -/
def total (R : Rounds) : ℝ := ∑ r ∈ range R.count, R.price r

/-- `n` rounds whose weights do not matter. -/
def free (n : ℕ) : Rounds := ⟨n, fun _ => 0, fun _ => le_rfl⟩

/-- First `R`, then `R'`. -/
def append (R R' : Rounds) : Rounds where
  count := R.count + R'.count
  price r := if r < R.count then R.price r else R'.price (r - R.count)
  price_nonneg r := by split_ifs <;> apply price_nonneg

/-- Multiply all prices by `c`. -/
def scale (R : Rounds) (c : ℝ) (hc : 0 ≤ c) : Rounds :=
  ⟨R.count, fun r => c * R.price r, fun r => mul_nonneg hc (R.price_nonneg r)⟩

end Rounds

end ThresholdCircuits
