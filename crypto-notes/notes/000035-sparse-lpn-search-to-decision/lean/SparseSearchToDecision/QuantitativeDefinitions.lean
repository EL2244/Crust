import SparseSearchToDecision.Definitions
import Shared.Probability.Fourier.Definitions

/-!
# The notions of Theorems 6.1 and 7.1

These are needed only to read `QuantitativeStatements`.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Finset

variable {n m k : ℕ}

/-! ## Randomized predicates and distinguishers (Section 4) -/

/-- The samples for the key `x`, on a hypergraph drawn from `A`. -/
def withKey (A : Law (Tuples n m k)) (P : Predicate k) (x : Str n) : Law (Samples n m k) :=
  A.bind fun G => (Law.pi fun i => P (x ∘ G i)).map fun y => (G, y)

/-- The probability that `inverter` finds a preimage under Goldreich's function, for a uniform key. The shared
notion `OneWayFamily` is a bound on this for all small circuits. -/
def inversionProb (A : Law (Tuples n m k)) (P : Str k → F2) (inverter : Samples n m k → Str n) : ℝ :=
  A.ex fun G => (unif (Str n)).pr fun x => localFunction P G (inverter (G, localFunction P G x)) = localFunction P G x

/-- A label of the null distribution has the mean of the predicate. It is uniform if the predicate is balanced. -/
def nullLabel (P : Predicate k) : Law F2 := (unif (Str k)).bind P

/-- Definition 4.1. The advantage of `D` in telling the labels from independent null labels. -/
def nullAdvantage (A : Law (Tuples n m k)) (P : Predicate k) (D : Samples n m k → Law F2) : ℝ :=
  advantage D (planted A P) (A.prod ((nullLabel P).iid (Fin m)))

/-- The predicate is correlation immune of order `r`: its Fourier coefficients of degrees `1, …, r` vanish. -/
def CorrelationImmune (r : ℕ) (P : Predicate k) : Prop :=
  ∀ I : Finset (Fin k), I.Nonempty → #I ≤ r → Cube.coeff (fun z => (P z).pr (· = 1)) I = 0

open Classical in
/-- Definition 4.5. The distinguisher `D_L` outputs 0 if the hypergraph has a `t`-cover of at most `L + 1` tuples, and
runs `D` otherwise. -/
def rejectCovers (t L : ℕ) (D : Samples n m k → Law F2) (seen : Samples n m k) : Law F2 :=
  if GirthAbove t (L + 1) seen.1 then D seen else .pure 0

/-! ## The parameters -/

/-- The range (5.1) of the parameters. The distinguisher reads `m` samples. The reduction takes time `n ^ O(L)`, and
needs about `b` times as many samples. -/
structure InRange (C t n m b L : ℕ) : Prop where
  large : C ≤ n
  m_pos : 0 < m
  L_pos : 0 < L
  two_le_b : 2 ≤ b
  b_le : b ≤ n
  sparse : C * L ^ (t + 2) * m ^ 2 ≤ n ^ t

/-- The reduction for general predicates recovers keys of `6 n` to `8 n` bits. If positions may repeat, then it also
recovers keys of `n` bits. -/
def LongerKey (model : Positions) (n N : ℕ) : Prop := 6 * n ≤ N ∧ N ≤ 8 * n ∨ model = .repetitions ∧ N = n

/-! ## Randomized oracle algorithms -/

/-- A randomized oracle algorithm with inputs in `X`, questions in `Q` and outputs in `Y`. It tosses fair coins, asks
all its questions at once, and computes its output from the answers. -/
structure Reduction (X Q Y : Type) where
  (coins calls : ℕ)
  questions : X × Str coins → Fin calls → Q
  output : X × Str coins × Str calls → Y

/-- The law of the output when `D` answers each question, with fresh coins of its own. -/
def Reduction.run {X Q Y : Type} (R : Reduction X Q Y) (D : Q → Law F2) (x : X) : Law Y := do
  let coins ← unif (Str R.coins)
  let answers ← Law.pi fun i => D (R.questions (x, coins) i)
  return R.output (x, coins, answers)

/-- The family `R` is a single algorithm. Turing machines that are given `a` compute every part of `R a`, in time
polynomial in `T a` and in the length of their input. The numbers of coins and calls are written in unary, so the time
bounds them too. -/
structure RunsIn {α : Type} [Coded α] {X Q Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Q a)] [∀ a, Coded (Y a)]
    (T : α → ℕ) (R : ∀ a, Reduction (X a) (Q a) (Y a)) : Prop where
  coins : PolyTimeIn T fun a => (R a).coins
  calls : PolyTimeIn T fun a => (R a).calls
  questions : PolyTimeIn (T ·.1) fun p : Σ a, X a × Str (R a).coins => (R p.1).questions p.2
  output : PolyTimeIn (T ·.1) fun p : Σ a, X a × Str (R a).coins × Str (R a).calls => (R p.1).output p.2

/-- What the reduction for sparse LPN is told: the parameters, and the number `m'` of its own samples. -/
structure Parameters where
  (n m b L m' : ℕ)

/-- The five numbers are written in unary. -/
instance : Coded Parameters :=
  .comap (fun p : Parameters => (p.n, p.m, p.b, p.L, p.m')) fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h => by cases h; rfl

/-- A solver with an oracle reads `m'` samples, asks about sets of `m` samples, and outputs a string of `n` bits. -/
abbrev OracleSolver (k : ℕ) : Type := ∀ p : Parameters, Reduction (Samples p.n p.m' k) (Samples p.n p.m k) (Str p.n)

end SparseSearchToDecision
