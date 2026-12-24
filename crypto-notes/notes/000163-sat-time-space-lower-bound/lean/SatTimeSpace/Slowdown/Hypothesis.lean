import SatTimeSpace.LocalReduction.Constraints
/-!
# The hypothesis to be refuted, and the classes

All lengths and times are powers of two and are given by their logarithms. Where the paper has t^x,
there is 2^(x p) here, for a function `x` of a short parameter `p`. Bounds hold up to a polynomial
in the size of `p`, which is the paper's q^O(1). A formula is a function from numbers to clauses,
and `la` is the paper's λ.
-/
namespace SatTimeSpace

/-- A candidate for the hypothesis Algorithm(c, ε): a machine with short configurations that runs
for about 2^(c λ) steps and reads one clause of one of two formulas at each step. Its parameter
consists of λ and a description `g`. The description will hold a program, padded so that its size is
the space that the program may use. -/
structure Algorithm (c : ℚ) where
  start : Tree × Unary → Tree
  /-- The formula and the clause that a configuration reads. -/
  ask : Tree × Unary → Tree → Bool × ℕ
  step : Tree × Unary → Tree → Clause → Tree
  ans : Tree × Unary → Tree → Bool
  /-- The logarithm of the number of steps. -/
  clock : Tree × Unary → ℕ
  /-- A bound on the size of the configurations. -/
  size : Tree × Unary → ℕ
  start_pt : PolyTime start
  ask_pt : PolyTime2 ask
  step_pt : PolyTime3 step
  ans_pt : PolyTime2 ans
  clock_small : Small clock
  size_small : Small size
  clock_le : (fun p => (clock p : ℚ)) ≼ fun p => c * (p.2.val : ℚ)
  start_le : ∀ p, sz (start p) ≤ size p
  step_le : ∀ p C l, sz (step p C l) ≤ size p

variable {c : ℚ}

def Algorithm.run (W : Algorithm c) (p : Tree × Unary) (F : Bool → ℕ → Clause) (t : ℕ) : Tree :=
  (fun C => W.step p C (F (W.ask p C).1 (W.ask p C).2))^[t] (W.start p)

theorem Algorithm.run_short (W : Algorithm c) (p : Tree × Unary) (F : Bool → ℕ → Clause) (t : ℕ) :
    sz (W.run p F t) ≤ W.size p :=
  Function.Iterate.rec (sz · ≤ W.size p) (W.start_le p) (fun _ _ => W.step_le ..) t

/-- The answer on two formulas with 2^la clauses. -/
def Algorithm.answer (W : Algorithm c) (g : Tree) (la : ℕ) (F : Bool → ℕ → Clause) : Bool :=
  W.ans (g, ⟨la⟩) (W.run (g, ⟨la⟩) F (2 ^ W.clock (g, ⟨la⟩)))

/-- If exactly one of two formulas with 2^la clauses is satisfiable, the algorithm names it. Nothing
is required if `la` is less than the logarithm of the size of the description. -/
def Algorithm.Correct (W : Algorithm c) (g : Tree) (la : ℕ) : Prop :=
  lg g ≤ la → ∀ F : Bool → ℕ → Clause, (∀ b i, (F b i).Below la) →
    ∀ b, Satisfiable (F b) la → ¬ Satisfiable (F (!b)) la → W.answer g la F = b

/-- "There is ε > 0 such that Algorithm(c, ε) is false." With every long description, the algorithm
errs on some formulas whose size is at most about the K-th power of the size of the description. So
1/K plays the role of ε. -/
def Refuted (W : Algorithm c) : Prop :=
  ∃ K L : ℕ, ∀ g : Tree, L ≤ lg g → ¬ ∀ la ≤ K * lg g, W.Correct g la

/-- Every algorithm with the exponent `c` is refuted. Sections 7 to 10 prove this for c < c*. -/
def NoAlgorithm (c : ℚ) : Prop := ∀ W : Algorithm c, Refuted W

/-- A deterministic machine with short configurations. One step reads one input bit, whose position
is determined by the configuration. -/
structure Machine (α : Type) [Enc α] where
  start : α → Tree
  /-- The position that a configuration reads. -/
  addr : α → Tree → ℕ
  step : α → Tree → Bool → Tree
  ans : α → Tree → Bool
  /-- The logarithm of the number of steps. -/
  clock : α → ℕ
  /-- A bound on the size of the configurations. -/
  size : α → ℕ
  start_pt : PolyTime start
  addr_pt : PolyTime2 addr
  step_pt : PolyTime3 step
  ans_pt : PolyTime2 ans
  clock_small : Small clock
  size_small : Small size
  start_le : ∀ p, sz (start p) ≤ size p
  step_le : ∀ p C b, sz (step p C b) ≤ size p

def Machine.run {α : Type} [Enc α] (M : Machine α) (p : α) (X : ℕ → Bool) (t : ℕ) : Tree :=
  (fun C => M.step p C (X (M.addr p C)))^[t] (M.start p)

theorem Machine.run_short {α : Type} [Enc α] (M : Machine α) (p : α) (X : ℕ → Bool) (t : ℕ) :
    sz (M.run p X t) ≤ M.size p :=
  Function.Iterate.rec (sz · ≤ M.size p) (M.start_le p) (fun _ _ => M.step_le ..) t

/-- The truth value of `Q p X i` is computed in nondeterministic time 2^n: both it and its negation
are accepted in that time. The predicates `∀ i < I, Q p X i` of this kind form the paper's class
U. -/
def SingleValued {α : Type} [Enc α] (W : Algorithm c) (g : α → Tree)
    (Q : α → BitArray → ℕ → Prop) (n : α → ℚ) : Prop :=
  NTime (fun z : α × BitArray × ℕ => W.Correct (g z.1)) (fun z => Q z.1 z.2.1 z.2.2)
    (fun z => n z.1) ∧
  NTime (fun z : α × BitArray × ℕ => W.Correct (g z.1)) (fun z => ¬ Q z.1 z.2.1 z.2.2)
    (fun z => n z.1)

end SatTimeSpace
