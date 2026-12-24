import Shared.Complexity.Bits.Binary
import Shared.Complexity.Definitions.Netlist
import Shared.Cryptography.Definitions.LocalFunctions
import Shared.Cryptography.Definitions.NoisyEquations
import Shared.Cryptography.Definitions.Pseudorandomness

/-!
# Games, the assumptions, and lines

Circuits, polynomial time and LPN are those of the shared library. The main theorem needs this file only as far as `LpnIsHard`.

A claim about circuits of size `S` and a probability `ε` holds `Polynomially` if, for every `c` and all large `n`, it holds with
`S = n ^ c` and `ε = 1 / S`. It holds `Subexponentially` if we may take `S = 2 ^ n ^ γ` for some `γ > 0`. These two are called
levels.
-/

noncomputable section
namespace NashFromLpn
open Complexity Cryptography Matrix

/-! ## Search problems

A search problem is a relation `Solves x y` between instances `x` and answers `y`. Both are written as strings of bits by
`encode`. No code is a prefix of another. -/

variable {X X' : Type} [Coded X] [Coded X'] {Y : X → Type} {Y' : X' → Type} [∀ x, Coded (Y x)] [∀ x, Coded (Y' x)]

/-- The code of `x`, padded with zeros or cut off at the length `N`. -/
def padded (N : ℕ) (x : X) : Fin N → Bool := fun i => (encode x).getD i false

/-- No circuit with `S` gates solves an instance drawn from `μ` with probability above `ε`. The circuit reads as much of the
instance as it likes. It succeeds if its `S` bits of output begin with the code of any solution. -/
def HardToSolve (Solves : ∀ x, Y x → Prop) (μ : Law X) (S : ℕ) (ε : ℝ) : Prop :=
  ∀ N (A : (Fin N → Bool) → Fin S → Bool), HasCirc A S →
    (μ.pr fun x => ∃ y, Solves x y ∧ encode y <+: List.ofFn (A (padded N x))) ≤ ε

/-! ## Games -/

/-- A two-player game. If the players choose `i` and `j`, then they are paid `A i j` and `B i j`. -/
structure Game where
  (m n : ℕ)
  (A B : Matrix (Fin m) (Fin n) ℚ)
  nonempty : 0 < m ∧ 0 < n
  payoffs : ∀ i j, A i j ∈ Set.Icc 0 1 ∧ B i j ∈ Set.Icc 0 1

/-- A list of probabilities for each player. -/
structure Game.Profile (G : Game) where
  x : Fin G.m → ℚ
  y : Fin G.n → ℚ

/-- Payoffs are written as fractions, in binary. -/
instance : Coded Game :=
  .comap (β := Σ m n : ℕ, (Fin m → Fin n → Binary ℚ) × (Fin m → Fin n → Binary ℚ))
    (fun G => ⟨G.m, G.n, fun i j => ⟨G.A i j⟩, fun i j => ⟨G.B i j⟩⟩) <| by
      rintro ⟨m, n, A, B⟩ ⟨m', n', A', B'⟩ h
      obtain rfl : m = m' := congrArg (·.1) h
      obtain rfl : n = n' := congrArg (·.2.1) h
      simpa [← Matrix.ext_iff, funext_iff] using h

/-- So are probabilities. -/
instance {G : Game} : Coded G.Profile :=
  .comap (β := (Fin G.m → Binary ℚ) × (Fin G.n → Binary ℚ)) (fun σ => (fun i => ⟨σ.x i⟩, fun j => ⟨σ.y j⟩))
    fun ⟨_, _⟩ ⟨_, _⟩ h => by simpa [funext_iff] using h

/-- An `ε`-approximate Nash equilibrium: neither player can gain more than `ε` by deviating. The mixed strategies are the points
of the standard simplex. -/
structure Game.IsEquilibrium (ε : ℚ) (G : Game) (σ : G.Profile) : Prop where
  mixed : σ.x ∈ stdSimplex ℚ (Fin G.m) ∧ σ.y ∈ stdSimplex ℚ (Fin G.n)
  row : ∀ x ∈ stdSimplex ℚ (Fin G.m), x ⬝ᵥ G.A *ᵥ σ.y ≤ σ.x ⬝ᵥ G.A *ᵥ σ.y + ε
  column : ∀ y ∈ stdSimplex ℚ (Fin G.n), σ.x ⬝ᵥ G.B *ᵥ y ≤ σ.x ⬝ᵥ G.B *ᵥ σ.y + ε

/-- **Finding an equilibrium is hard on average.** A probabilistic polynomial-time algorithm is given the security parameter `n`,
the paper's `λ`, in unary. It outputs a game in which it is hard to find an `n ^ (-h)`-approximate equilibrium. -/
def HardGamesExist (L : Level) : Prop :=
  ∃ (h : ℕ) (games : ℕ → Law Game), Samplable games ∧ L fun n => HardToSolve (Game.IsEquilibrium (1 / n ^ h)) (games n)

/-! ## The assumptions (Section 10) -/

/-- Any polynomial number of LPN samples, in dimension `n` and with the noise rate `n ^ (-δ)`, look uniform (Definition 10.1). -/
def LpnIsHard (L : Level) (δ : ℝ) : Prop := ∀ i : ℕ, L fun n => (lpn n (n ^ i) (n ^ (-δ))).DecisionHard

/-- No circuit inverts Goldreich's function with probability above 1/2. It has `⌈n ^ σ⌉` uniform tuples of positions, and a
position may repeat within a tuple. -/
def GoldreichIsHard (L : Level) {k : ℕ} (P : Str k → F2) (σ : ℝ) : Prop :=
  L fun n S _ => ∀ [NeZero n], OneWayFamily (unif (Tuples n ⌈(n : ℝ) ^ σ⌉₊ k)) (localFunction P) S (1 / 2)

/-- From the parities of such tuples, with the noise rate `μ`, no circuit finds the secret or its complement with probability
above 1/2. -/
def SparseLpnIsHard (L : Level) (k : ℕ) (σ μ : ℝ) : Prop :=
  L fun n S _ => ∀ [NeZero n] (A : Tuples n ⌈(n : ℝ) ^ σ⌉₊ k × Str ⌈(n : ℝ) ^ σ⌉₊ → Str n), HasCirc A S →
    ((plantedLocal (unif _) (noisyXor μ)).pr fun (seen, x) => A seen = x ∨ A seen = x + 1) ≤ 1 / 2

/-! ## Lines (Section 5.1)

A `Netlist` is a circuit written as a list of gates, and `num x` is the number whose binary digits are `x`. -/

/-- An instance of End-of-Line. Two circuits step forward and backward, and a line starts at the vertex 0. -/
structure Line where
  n : ℕ
  (succ pred : Netlist (Fin n) (Fin n))
  source : pred.run 0 = 0 ∧ succ.run 0 ≠ 0

/-- Any other loose end is a solution. -/
def Line.IsEnd (I : Line) (x : Str I.n) : Prop :=
  I.pred.run (I.succ.run x) ≠ x ∨ (I.succ.run (I.pred.run x) ≠ x ∧ x ≠ 0)

instance : Coded Line :=
  .comap (β := Σ n : ℕ, Netlist (Fin n) (Fin n) × Netlist (Fin n) (Fin n)) (fun I => ⟨I.n, I.succ, I.pred⟩)
    fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl

/-- An instance of End-of-Metered-Line (Definition 5.1). A third circuit counts the steps. -/
structure MeteredLine extends Line where
  meterCircuit : Netlist (Fin n) (Fin (n + 1))
  start : num (meterCircuit.run 0) = 1

instance : Coded MeteredLine :=
  .comap (β := Σ I : Line, Netlist (Fin I.n) (Fin (I.n + 1))) (fun I => ⟨I.toLine, I.meterCircuit⟩)
    fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by cases h; rfl

namespace MeteredLine
variable (I : MeteredLine)

/-- The meter shows a number from `0` to `2 ^ n`. -/
def meter (x : Str I.n) : ℕ := min (num (I.meterCircuit.run x)) (2 ^ I.n)

/-- A solution is a loose end, or a vertex at which the meter miscounts. -/
def IsSolution (x : Str I.n) : Prop :=
  I.IsEnd x ∨ (x ≠ 0 ∧ I.meter x = 1) ∨
    (0 < I.meter x ∧ I.meter (I.succ.run x) ≠ I.meter x + 1) ∨ (1 < I.meter x ∧ I.meter (I.pred.run x) ≠ I.meter x - 1)

/-- The instance is the single line `x 0, …, x t`, and all other vertices are isolated (Definition 5.2). -/
structure IsLineThrough (x : ℕ → Str I.n) (t : ℕ) : Prop where
  first : x 0 = 0
  meter : ∀ u ≤ t, I.meter (x u) = u + 1
  edge : ∀ u < t, I.succ.run (x u) = x (u + 1) ∧ I.pred.run (x (u + 1)) = x u
  last : I.succ.run (x t) = x t
  isolated : ∀ y, (∀ u ≤ t, y ≠ x u) → I.succ.run y = y ∧ I.pred.run y = y ∧ I.meter y = 0

def IsSingleLine : Prop := ∃ x t, I.IsLineThrough x t

end MeteredLine

/-- **End-of-Metered-Line is hard on average** (Definition 5.3). A probabilistic polynomial-time algorithm outputs an instance
that is hard to solve. It is almost always a single line, which has exactly one solution (`SinkIsOnlySolution`). -/
def HardLinesExist (L : Level) : Prop :=
  ∃ lines : ℕ → Law MeteredLine, Samplable lines ∧
    L fun n S ε => ((lines n).pr fun I => ¬I.IsSingleLine) ≤ ε ∧ HardToSolve MeteredLine.IsSolution (lines n) S ε

/-! ## The classes PPAD and PLS -/

/-- An instance of local search. One circuit proposes a neighbor, and the other says how good a string is. -/
structure LocalSearch where
  (n m : ℕ)
  neighbor : Netlist (Fin n) (Fin n)
  value : Netlist (Fin n) (Fin m)

def LocalSearch.IsOptimum (I : LocalSearch) (x : Str I.n) : Prop := num (I.value.run (I.neighbor.run x)) ≤ num (I.value.run x)

instance : Coded LocalSearch :=
  .comap (β := Σ n m : ℕ, Netlist (Fin n) (Fin n) × Netlist (Fin n) (Fin m)) (fun I => ⟨I.n, I.m, I.neighbor, I.value⟩)
    fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl

/-- An answer can be checked in polynomial time. -/
def Checkable (Solves : ∀ x, Y x → Prop) : Prop := PolyDecidable {p : Σ x, Y x | Solves p.1 p.2}

/-- A reduction turns each instance into one of the second problem, and turns every solution of that back, both in
polynomial time. -/
def ReducesTo (Solves : ∀ x, Y x → Prop) (Solves' : ∀ x, Y' x → Prop) : Prop :=
  ∃ (f : X → X') (g : ∀ x, Y' (f x) → Y x), PolyTime f ∧ Efficient g ∧ ∀ x y, Solves' (f x) y → Solves x (g x y)

def InPPAD (Solves : ∀ x, Y x → Prop) : Prop := Checkable Solves ∧ ReducesTo Solves Line.IsEnd

def InPLS (Solves : ∀ x, Y x → Prop) : Prop := Checkable Solves ∧ ReducesTo Solves LocalSearch.IsOptimum

end NashFromLpn
