import NumberPartitioning.Background.BinarySpaces
import NumberPartitioning.WorstCase.Coordinates
import NumberPartitioning.WorstCase.OneRun
import NumberPartitioning.WorstCase.Repetition
import NumberPartitioning.WorstCase.Sizes

/-!
# The algorithm

It makes many runs for each guess of the four numbers that it does not know, and returns the first result that is a relation.
No call to the solver depends on the answer to another, so all the calls can be made at once.
-/

noncomputable section
namespace NumberPartitioning.WorstCase.Sizes

variable {ι : Type} {m N₀ q : ℕ} (Z : Sizes m N₀)

/-- Lattice reduction: it is given `r` residues, and returns coefficients up to `D³`. -/
abbrev Finder (q : ℕ) : Type := (Fin Z.r → ZMod q) → Fin Z.r → Coeff (Z.D ^ 3)

/-- The scale `u` of Step 1, the width `ω` of Step 2, and the place `j` and the coefficient `h` of Step 4. -/
abbrev Guess : Type := Fin Z.n × Fin Z.D × Fin Z.r × Coeff (Z.D ^ 3)

/-- Each guess is tried `m D⁴` times. -/
abbrev Runs : Type := Z.Guess × Fin (m * Z.D ^ 4)

/-- The coins of all the runs. -/
abbrev AllCoins (ι : Type) : Type := ∀ k : Z.Runs, Coins ι (Fin Z.r × Fin N₀) m Z.r Z.n k.1.1 k.1.2.1

/-- The solver is called `r` times for each combined element of each run. -/
abbrev Calls : Type := Z.Runs × (Fin Z.r ⊕ Fin Z.n) × Fin Z.r

/-- The lists on which the solver is called. -/
def ask (A : ι → ZMod q) (c : Z.AllCoins ι) (k : Z.Calls) (i : Fin N₀) : ZMod q := questions A (c k.1) k.2.1 (k.2.2, i)

variable [Fintype ι] [DecidableEq ι] (find : Z.Finder q)

/-- From combined elements to signs: find coordinates, and run differencing on those of the usable elements. -/
def signs (j : Fin Z.r) (h : Coeff (Z.D ^ 3)) (y : Fin Z.r ⊕ Fin Z.n → ZMod q) : Fin Z.n → Coeff 1 :=
  differencing Z.L Z.b (usable find j h y) (coordinates find j y)

/-- The output, if the solver answers `x`. -/
def finish (A : ι → ZMod q) (c : Z.AllCoins ι) (x : Z.Calls → Fin N₀ → Coeff 1) : ι → Coeff 1 :=
  firstRelation A fun k : Z.Runs =>
    result A (Z.signs find k.1.2.2.1 k.1.2.2.2) (c k) fun o => keepRelation (questions A (c k) o) fun t => x (k, o, t)

variable [Nonempty ι]

/-- One run for a guess. -/
def run (S : Solver q (Fin N₀) 1) (A : ι → ZMod q) : Z.Guess → Law (ι → Coeff 1)
  | (u, ω, j, h) => oneRun (repeated Z.r S) A m u ω (Z.signs find j h)

/-- **The algorithm** that finds a relation in any list `A`, given a solver `S` for uniform lists. -/
def algorithm (S : Solver q (Fin N₀) 1) (A : ι → ZMod q) : Law (ι → Coeff 1) :=
  (Law.pi fun k : Z.Runs => Z.run find S A k.1).map (firstRelation A)

set_option synthInstance.maxSize 1000 in
/-- The algorithm tosses all its coins, makes one round of calls, and computes its output. -/
theorem algorithm_eq (S : Solver q (Fin N₀) 1) (A : ι → ZMod q) :
    Z.algorithm find S A = (unif (Z.AllCoins ι)).bind (withCalls S (Z.ask A) (Z.finish find A)) := by
  simp only [algorithm, run, oneRun]
  rw [Law.pi_bind, ← unif_pi, Law.bind_map]
  refine Law.bind_congr _ fun c => ?_
  simp only [repeated, withCalls, Law.pi_uncurry (ι := Z.Runs), Law.pi_uncurry (ι := Fin Z.r ⊕ Fin Z.n),
    Law.pi_map, Law.map_map]
  rfl

end NumberPartitioning.WorstCase.Sizes
