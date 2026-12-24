import ShannonKEM.Quantum.Solver.Walk
/-!
# What the solver does

The solver draws a selection of columns, orders batches of runs for it, and follows a walk with their
outcomes. When the walk gives up, it mostly starts another on the same selection, since the batch is paid
for. Now and then it drops the selection instead, and waits for the next batch with a new one. When a walk
has survived for long enough, it keeps the selection for good.

Then it resamples each column in turn, and calls it an error if few of the runs accept.

This file gives the probability of each output, in terms of the rates at which the runs accept.
-/
noncomputable section
namespace ShannonKEM.KEM.Solver
variable {Sel ν : Type}

instance (w : Walk) : Nonempty (Fin w.up) := ⟨⟨0, w.up_pos⟩⟩

/-- Where the search stands. A walk with no steps left has survived. -/
inductive Phase
  | waiting
  | walking (level left : ℕ)

/-- The effect of one run. A walk that gives up is followed by the phase `anew`. -/
def Walk.move (w : Walk) (anew : Phase) (accepted : Bool) : Phase → Phase
  | .walking x (left + 1) =>
    if accepted then .walking (x + w.up) left
    else if w.up + w.down ≤ x then .walking (x - w.down) left else anew
  | φ => φ

/-- The probability that fewer than `m` of `n` runs accept. -/
def fewer (p : ℝ) : ℕ → ℕ → ℝ
  | 0, m => if m = 0 then 0 else 1
  | n + 1, m => p * fewer p n (m - 1) + (1 - p) * fewer p n m

/-- The numbers that are built into the solver. -/
structure Plan where
  walk : Walk
  /-- A walk has to survive this many steps. -/
  length : ℕ
  /-- The probability of dropping the selection when a walk gives up. -/
  quit : ℝ
  /-- The number of runs in a batch. -/
  batch : ℕ
  /-- The number of batches for the search. -/
  batches : ℕ
  /-- The number of batches that decide whether one column is an error. -/
  counts : ℕ
  /-- It counts as one if fewer of their runs than this accept. -/
  threshold : ℕ

namespace Plan
variable (T : Plan)

/-- A new walk starts at a random level. -/
def start : Law Phase := (unif (Fin T.walk.up)).map fun u : Fin T.walk.up => .walking u T.length

/-- What follows when a walk gives up. -/
def anew : Law Phase := (coin T.quit).bind fun drop => if drop then .pure .waiting else T.start

/-- The mean of `f` after `k` runs that accept with probability `p`. -/
def after (p : ℝ) (f : Phase → ℝ) : ℕ → Phase → ℝ
  | 0, φ => f φ
  | k + 1, φ => T.anew.ex fun anew =>
    p * after p f k (T.walk.move anew true φ) + (1 - p) * after p f k (T.walk.move anew false φ)

/-- The mean payoff of the selection that the solver holds after `n` more batches. -/
def search (μ : Law Sel) (rate payoff : Sel → ℝ) : ℕ → Sel → Phase → ℝ
  | 0, σ, _ => payoff σ
  | n + 1, _, .waiting => μ.ex fun σ => T.start.ex (T.after (rate σ) (search μ rate payoff n σ) T.batch)
  | n + 1, σ, .walking x left => T.after (rate σ) (search μ rate payoff n σ) T.batch (.walking x left)

open Classical in
/-- The probability that exactly the columns `error` are marked, if the runs accept with probability
`rate j` when column `j` is resampled. -/
def marks [Fintype ν] (rate : ν → ℝ) (error : ν → Prop) : ℝ :=
  ∏ j, if error j then fewer (rate j) (T.counts * T.batch) T.threshold
    else 1 - fewer (rate j) (T.counts * T.batch) T.threshold

/-- **The probability that the solver outputs the columns `error`.** It starts by waiting, with any
selection `σ`. -/
def outputs [Fintype ν] (μ : Law Sel) (σ : Sel) (rate : Sel → ℝ) (resampled : Sel → ν → ℝ)
    (error : ν → Prop) : ℝ :=
  T.search μ rate (fun σ => T.marks (resampled σ) error) T.batches σ .waiting

/-- The runs that the solver makes for `n` columns, with a few batches to spare. -/
def runs (n : ℕ) : ℕ := (T.batches + n * (T.counts + 2) + 2) * T.batch

/-- The solver's counters need not be long. -/
def Below (bound : ℕ) : Prop :=
  T.walk.up + T.walk.down ≤ bound ∧ T.length ≤ bound ∧ T.threshold ≤ bound

end Plan
end ShannonKEM.KEM.Solver
