import Mathlib

/-!
# The numerical criterion

These inequalities say that `K` intervals suffice to cover a circuit of `S` gates. All lengths and numbers of gates are
divided by the length `q` of the string, so that one check serves for all larger `q`.

Without error terms, each half has `(1 - 2c(S - 1)) / 2` hidden bits at the output, and `2cy/3` more at a point with `y`
gates to come. An interval may have three gates for each hidden bit that its stage does not need. So the number of gates
covered grows geometrically as we go back from the output.

Most fluctuations of the coloring help one half and hurt the other. So we take the stages in pairs, counted from the end.
The later stage of a pair keeps a cushion against its own fluctuations. Once the coloring is known, it spends all that it has
left on taking over gates from the earlier stage, which gets the benefit at the rate `15/16`.

The constant `0.667` is the paper's `2/3`, rounded up (`Subfunctions`). The other odd constants occur only in error terms.
They come from the variance of a single box (`BoxShapes`, `Variances`) and from the tail bounds (`Deviations`, `Fluctuations`).
-/

namespace ConcreteGap
open Finset

/-- The two parameters of a tail bound. A variable with the variance parameter `Λ B` exceeds its mean by more than
`α B + offset Λ`, on average, by at most `excess Λ`. -/
structure Tail where
  α : ℚ
  b : ℕ

/-- The constant part of the threshold. -/
def Tail.offset (t : Tail) (Λ : ℚ) : ℚ := Λ * t.b / (8 * t.α)

/-- The mean excess over the threshold. The last two factors bound `exp (-1 - b/4)`. -/
def Tail.excess (t : Tail) (Λ : ℚ) : ℚ := Λ / (2 * t.α) * 0.368 * 0.779 ^ t.b

/-- Numbers that are used only in the analysis. -/
structure Criterion.Hints where
  /-- A bound on the fractions `δ j`. -/
  δmax : ℚ
  /-- A circuit that forgets this share of its inputs outright needs no cut. -/
  redundancy : ℚ
  /-- The tail bound for the difference between the hidden bits of the two halves. -/
  balance : Tail
  /-- The one for the mean absolute value of this difference, and of that between their numbers of inputs. -/
  absolute : Tail
  /-- The one for a stage whose interval is empty. -/
  idle : Tail
  /-- The parameter `b` of the one for the gates that are taken over. -/
  takeover : ℕ
  /-- From the end: the tail bound for the later stage of each pair, and then that for the pair. -/
  stages : List Tail

/-- The data of the criterion. -/
structure Criterion where
  /-- The constants of the random cut, with `Λ` divided by `q`. -/
  (c Λ : ℚ)
  /-- The number of gates of the adversary. -/
  S : ℚ
  /-- A bound on the length of the seed plus 100. -/
  ε : ℚ
  /-- The number of stages. -/
  K : ℕ
  /-- Stage `j` needs `E j` hidden bits, after a fraction `δ j` of the inputs is given away. -/
  (δ E : ℕ → ℚ)
  hints : Criterion.Hints

namespace Criterion
variable (C : Criterion)

/-! Here `i` counts the stages from the end. The later stage of a pair has an even `i`. -/

/-- The tail bound of the stage if `i` is even, and of its pair if `i` is odd. -/
def tail (i : ℕ) : Tail := C.hints.stages.getD i ⟨0, 0⟩

/-- The tail bound for the earlier stage of a pair, should its interval be empty. -/
def idle (i : ℕ) : Tail := ⟨C.hints.idle.α, C.hints.idle.b + (C.tail i).b⟩

/-- The tail bound for the gates that are taken over from that stage. -/
def takeover (i : ℕ) : Tail := ⟨1 / 50, C.hints.takeover + (C.tail i).b⟩

/-- The variance parameter of the two differences between the halves, divided by `Λ`. -/
def spread : ℚ := C.S / 2 + 5 / 2 + 31 * C.hints.redundancy + 4 * C.ε

/-- The mean excess over all thresholds that belong to a stage. -/
def excess (i : ℕ) : ℚ :=
  if i % 2 = 0 then (C.tail i).excess C.Λ
  else (C.idle i).excess C.Λ + 16 / 31 * ((C.tail i).excess C.Λ + 181 * (C.takeover i).excess C.Λ)

/-- What all stages lose because one coloring must meet all tail bounds at once. -/
def commonLoss : ℚ :=
  (C.hints.δmax / 2 + 1 / 31) *
      (C.hints.absolute.α * C.spread + C.hints.absolute.offset C.Λ + 2 * C.hints.absolute.excess C.Λ) +
    2 * (C.hints.balance.excess C.Λ + ∑ i ∈ range C.K, C.excess i)

/-- Twice the number of hidden bits that the stage could spare at the output, before its own fluctuations. -/
def surplus (i : ℕ) : ℚ :=
  1 - 2 * C.c * (C.S - 1) - C.c * C.hints.redundancy / 3 - 4 * C.ε - C.commonLoss -
    (C.δ (C.K - 1 - i) + 2 * C.E (C.K - 1 - i))

/-- The part of a threshold that does not depend on the interval. -/
def cushion (t : Tail) : ℚ := t.offset C.Λ + 3 * t.α * C.hints.redundancy

/-- The margin of the stage, if its partner has `y` gates after its interval. The earlier stage of a pair recovers the
cushion of the later one. -/
def margin (i : ℕ) (y : ℚ) : ℚ :=
  C.surplus i - C.cushion (C.tail i) + if i % 2 = 0 then 0 else
    15 / 16 * C.cushion (C.tail (i - 1)) + (225 / 64 * (C.tail (i - 1)).α - 4 * (C.tail i).α) * min y C.S -
      ((C.takeover i).offset C.Λ + 27 * C.Λ)

/-- The margin grows by this much for each gate still to come. -/
def gain (i : ℕ) : ℚ := 4 * C.c / 3 - (if i % 2 = 0 then 3.75 else 3.15) * (C.tail i).α

/-- Each gate of the interval uses up this much of the margin. -/
def price (i : ℕ) : ℚ := 0.667 + 0.445 * (C.tail i).α

/-- Roughly, the numbers of gates in the last `i - 1` and in the last `i` intervals. -/
def covered : ℕ → ℚ × ℚ
  | 0 => (0, 0)
  | i + 1 => ((covered i).2, (C.margin i (covered i).1 + (C.price i + C.gain i) * (covered i).2) / C.price i)

/-- The numbers lie in the ranges for which the constants of the proof were chosen. -/
def InRange : Prop :=
  2 ≤ C.K ∧ (0.09 ≤ C.c ∧ C.c ≤ 0.135) ∧ 0 < C.Λ ∧ 3 ≤ C.S ∧ C.hints.δmax ≤ 1 / 20 ∧
    (C.ε ≤ C.hints.redundancy ∧ C.hints.redundancy ≤ 1 / 20) ∧
    (0 < C.hints.balance.α ∧ 0 < C.hints.absolute.α ∧ 0 < C.hints.idle.α ∧ C.hints.idle.α ≤ 0.03) ∧
    (∀ j < C.K, 0 ≤ C.δ j ∧ C.δ j ≤ C.hints.δmax ∧ C.E j ≤ 2 / 5) ∧ ∀ i < C.K, 0 < (C.tail i).α ∧ (C.tail i).α ≤ 1 / 80

/-- The earlier stage of a pair can have an empty interval even if its half is the poorer by the largest likely amount. -/
def CanIdle (i : ℕ) : Prop :=
  4 * (C.tail i).α ≤ 225 / 64 * (C.tail (i - 1)).α ∧
    C.hints.balance.α * C.spread + C.hints.balance.offset C.Λ + C.cushion (C.idle i) ≤
      C.surplus i + (4 * C.c / 3 - 3.75 * C.hints.idle.α) * min (C.covered i).1 C.S

/-- The criterion. The forgotten inputs would suffice for the last stage; every stage can have at least an empty interval;
and the intervals cover the circuit. -/
def Holds : Prop :=
  C.InRange ∧ C.E (C.K - 1) + C.ε ≤ (1 - 5 * C.δ (C.K - 1)) * C.hints.redundancy ∧
    (∀ i < C.K, 0 ≤ C.margin i (C.covered i).1 + C.gain i * min (C.covered i).1 C.S) ∧
    (∀ i < C.K, i % 2 = 1 → C.CanIdle i) ∧ C.S + 0.54 + 2 * (C.hints.redundancy + C.ε) ≤ (C.covered C.K).2

instance : Decidable C.InRange := by unfold InRange; infer_instance

instance (i : ℕ) : Decidable (C.CanIdle i) := by unfold CanIdle; infer_instance

instance : Decidable C.Holds := by unfold Holds; infer_instance

theorem covered_fst (i : ℕ) : (C.covered i).1 = (C.covered (i - 1)).2 := by cases i <;> rfl

end Criterion
end ConcreteGap
