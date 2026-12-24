import Shared.Quantum.Definitions.Queries
import Shared.Probability.Definitions

/-!
# Quantum algorithms with bounded memory, and the problems that they solve

This is Section 3 of the paper. The input is a function `f : X → Y` from positions to values. We count the queries and
the memory that is held while a query is made. Everything else is free: computation between queries, coins, and a
record of any size, which is written during the run and can be read after the last query.
-/

noncomputable section
namespace CollisionMemory
open Matrix Shared.Quantum

/-! ## The model -/

/-- A query on the register `L`. The projector `P j` selects the part of the state that asks for position `j`, and the
unitary `O j y` acts on that part if the value there is `y`. This covers the standard query, phase queries, controlled
and inverse queries, and a dummy query that does nothing. -/
structure Query (X Y L : Type) [Fintype X] [Fintype L] [DecidableEq L] where
  P : X → Op L
  isProjection : ∀ j, IsStarProjection (P j)
  sum_eq_one : ∑ j, P j = 1
  O : X → Y → Op L
  isUnitary : ∀ j y, IsUnitary (O j y)
  commute : ∀ j y, O j y * P j = P j * O j y

variable {X Y Out : Type} [Fintype X] [Fintype Out]

/-- The operator that a query applies when the input is `f`. -/
def Query.op {L : Type} [Fintype L] [DecidableEq L] (Q : Query X Y L) (f : X → Y) : Op L :=
  ∑ j, Q.O j (f j) * Q.P j

/-- A computation alternates between queries and steps of its own. A step is any isometry from the memory to the memory
and a new entry of the record, so it can apply any channel to the memory: measuring or resetting a register amounts to
copying or moving it to the record. No later step can touch that entry. -/
structure Computation (X Y : Type) [Fintype X] where
  Memory : Type
  Entry : Type
  [memoryFintype : Fintype Memory] [memoryDecEq : DecidableEq Memory]
  [entryFintype : Fintype Entry] [entryDecEq : DecidableEq Entry]
  start : Ket (Memory × Entry)
  start_isState : IsState start
  query : ℕ → Query X Y Memory
  step : ℕ → Matrix (Memory × Entry) Memory ℂ
  step_isIsometry : ∀ t, IsIsometry (step t)

attribute [instance] Computation.memoryFintype Computation.memoryDecEq Computation.entryFintype Computation.entryDecEq

/-- The state G(f) of the memory and the record, after `t` queries and the steps that follow them. -/
def Computation.state (A : Computation X Y) : (t : ℕ) → (X → Y) → Ket (A.Memory × (Fin (t + 1) → A.Entry))
  | 0, _ => fun (m, record) => A.start (m, record 0)
  | t + 1, f => fun (m, record) =>
    ((A.step t * (A.query t).op f) *ᵥ fun m' => A.state t f (m', Fin.init record)) (m, record (Fin.last _))

/-- An algorithm with fixed coins. It stops a computation after some number of queries, and gets its output from an
arbitrary measurement of the memory and the whole record. -/
structure Program (X Y Out : Type) [Fintype X] [Fintype Out] extends Computation X Y where
  queries : ℕ
  measurement : Out → Op (Memory × (Fin (queries + 1) → Entry))
  isPOVM : IsPOVM measurement

open Classical in
/-- Born's rule: the probability, on the input `f`, that the output lies in `E`. -/
def Program.prob (A : Program X Y Out) (f : X → Y) (E : Out → Prop) : ℝ :=
  ∑ o, if E o then (braket (A.state A.queries f) (A.measurement o *ᵥ A.state A.queries f)).re else 0

/-- An algorithm tosses coins to choose a program. -/
def Algorithm (X Y Out : Type) [Fintype X] [Fintype Out] := Law (Program X Y Out)

/-- The probability, on the input `f`, that the output lies in `E`. -/
def Algorithm.prob (A : Algorithm X Y Out) (f : X → Y) (E : Out → Prop) : ℝ := Law.ex A fun P => P.prob f E

/-- The algorithm makes at most `T` queries. -/
def Algorithm.HasQueries (A : Algorithm X Y Out) (T : ℕ) : Prop := ∀ P ∈ Law.support A, P.queries ≤ T

/-- The memory fits in `S` qubits. Classical bits, and the registers of the query, are part of the memory. -/
def Algorithm.HasSpace (A : Algorithm X Y Out) (S : ℕ) : Prop := ∀ P ∈ Law.support A, Fintype.card P.Memory ≤ 2 ^ S

/-- The algorithm has `T` queries and space `S`. -/
def Algorithm.Within (A : Algorithm X Y Out) (T S : ℕ) : Prop := A.HasQueries T ∧ A.HasSpace S

/-- The output is written as it is found: each entry of the record holds some pairs of positions, in the standard basis,
and the output consists of all of them. -/
def Algorithm.WriteOnly [DecidableEq X] (A : Algorithm X Y (Finset (X × X))) : Prop :=
  ∀ P ∈ Law.support A, ∃ pairs : Fin (P.queries + 1) → P.Entry → Finset (X × X),
    ∀ o, P.measurement o = proj fun z => Finset.univ.biUnion (fun t => pairs t (z.2 t)) = o

/-! ## Finding collisions -/

/-- A collision is a pair of different positions with the same value. -/
def IsCollision (f : X → Y) (p : X × X) : Prop := p.1 ≠ p.2 ∧ f p.1 = f p.2

/-- An algorithm that queries a function `[M] → [N]` and outputs a pair of positions. -/
abbrev CollisionFinder (M N : ℕ) := Algorithm (Fin M) (Fin N) (Fin M × Fin M)

/-- The probability of outputting a collision of a uniformly random function. -/
def collisionProb [Fintype Y] [Nonempty Y] (A : Algorithm X Y (X × X)) : ℝ :=
  (unif (X → Y)).ex fun f => A.prob f (IsCollision f)

/-- All the pairs are collisions, and some `k` of them are disjoint: they use `2k` different positions. -/
def AreCollisions (k : ℕ) (f : X → Y) (pairs : Finset (X × X)) : Prop :=
  (∀ p ∈ pairs, IsCollision f p) ∧
    ∃ position : Fin k × Bool → X, position.Injective ∧ ∀ a, (position (a, false), position (a, true)) ∈ pairs

/-- The probability of outputting `k` disjoint collisions of a uniformly random function. -/
def manyCollisionsProb [Fintype Y] [Nonempty Y] (k : ℕ) (A : Algorithm X Y (Finset (X × X))) : ℝ :=
  (unif (X → Y)).ex fun f => A.prob f (AreCollisions k f)

/-! ## Noticing collisions -/

/-- The probability of outputting `true`. -/
def Algorithm.acceptance (A : Algorithm X Y Bool) (f : X → Y) : ℝ := A.prob f (· = true)

/-- The advantage in telling two distributions of the input apart. -/
def advantage (A : Algorithm X Y Bool) (μ ν : Law (X → Y)) : ℝ := |μ.ex A.acceptance - ν.ex A.acceptance|

/-- A random function with a planted collision: its value at `j` is replaced by its value at `i`, for a uniform pair
`i ≠ j`. There must be at least two positions. -/
def plantedCollision (X Y : Type) [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [Nonempty Y] : Law (X → Y) :=
  ((unif (X × X)).cond fun (i, j) => i ≠ j).bind fun (i, j) =>
    (unif (X → Y)).map fun f => Function.update f j (f i)

/-- The same with a planted claw: a collision between a uniform position in `X₁` and one in `X₂`. -/
def plantedClaw (X₁ X₂ Y : Type) [Fintype X₁] [DecidableEq X₁] [Nonempty X₁] [Fintype X₂] [DecidableEq X₂] [Nonempty X₂]
    [Fintype Y] [Nonempty Y] : Law (X₁ ⊕ X₂ → Y) :=
  (unif (X₁ × X₂)).bind fun (i, j) => (unif (X₁ ⊕ X₂ → Y)).map fun f => Function.update f (.inr j) (f (.inl i))

/-- Every value is taken twice or not at all. -/
def IsTwoToOne (f : X → Y) : Prop := ∀ i, ∃! j, IsCollision f (i, j)

/-- A uniformly random permutation, as a function. -/
def randomPermutation (X : Type) [Fintype X] [DecidableEq X] : Law (X → X) := (unif (Equiv.Perm X)).map fun π => ⇑π

/-- A uniformly random two-to-one function. The number of positions must be even. -/
def randomTwoToOne (X : Type) [Fintype X] [Nonempty X] : Law (X → X) := (unif (X → X)).cond IsTwoToOne

/-- With error at most 1/3, the algorithm accepts every input in `yes` and rejects every input in `no`. -/
def Algorithm.Separates (A : Algorithm X Y Bool) (yes no : (X → Y) → Prop) : Prop :=
  (∀ f, yes f → 2 / 3 ≤ A.acceptance f) ∧ ∀ f, no f → A.acceptance f ≤ 1 / 3

/-- The advantage against double encryption. The input is an ideal cipher `E`, whose value at a key is a whole
permutation, so a query may be forward or backward. The attacker `A ϖ` is given the full codebook of `ϖ` for free. It
must tell whether `ϖ` is encryption under two random keys or an independent random permutation. -/
def doubleEncryptionAdvantage {Key Block : Type} [Fintype Key] [Nonempty Key] [Fintype Block] [DecidableEq Block]
    (A : Equiv.Perm Block → Algorithm Key (Equiv.Perm Block) Bool) : ℝ :=
  |(unif (Key → Equiv.Perm Block)).ex fun E =>
    ((unif (Key × Key)).ex fun (k₁, k₂) => (A (E k₂ * E k₁)).acceptance E) -
      (unif (Equiv.Perm Block)).ex fun ϖ => (A ϖ).acceptance E|

end CollisionMemory
