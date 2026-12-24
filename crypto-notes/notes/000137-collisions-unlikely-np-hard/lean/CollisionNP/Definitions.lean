import Shared.Complexity.Definitions.Promise
import Shared.Complexity.Definitions.Satisfiability
import Shared.Probability.Definitions

/-!
# The oracle Sam, attackers on hash functions, and black-box reductions

Turing machines, circuits, promise problems, AM, the polynomial hierarchy and finite probability are those of the shared
library. Natural numbers are written in unary.
-/

noncomputable section

namespace CollisionNP

open Complexity

/-- The strings of `n` bits. -/
abbrev Str (n : ℕ) : Type := Fin n → F2

/-- An oracle answers with a list of bit strings. The empty list serves as the error symbol. -/
abbrev Answer : Type := List (List F2)

/-- Some strings of `n` bits, as an answer. -/
def answer {n : ℕ} (xs : List (Str n)) : Answer := xs.map List.ofFn

/-! ## The oracle Sam (Definition 1.1) -/

/-- A uniform member of the fiber of `x`, that is, of the inputs with the same value as `x`. -/
def sibling {n m : ℕ} (f : Str n → Str m) (x : Str n) : Law (Str n) :=
  unifOn {x' | f x' = f x} ⟨x, by simp⟩

/-- A query to Sam: `w` circuits, each with `n` inputs and `m` outputs. -/
abbrev Query : Type := Σ n m w : ℕ, Fin w → Netlist (Fin n) (Fin m)

/-- Sam draws a uniform `x`, and then for each circuit, independently, a uniform member of the fiber of `x`. -/
def Sam : Query → Law Answer
  | ⟨n, _, _, C⟩ => do
    let x ← unif (Str n)
    let xs ← Law.pi fun i => sibling (C i).run x
    return answer (x :: List.ofFn xs)

/-! ## Randomized oracle algorithms -/

/-- The first `k` outcomes of a random process in which the law of each outcome depends on the earlier ones. -/
def process {A : Type} (next : List A → Law A) : ℕ → Law (List A)
  | 0 => pure []
  | k + 1 => do
    let history ← process next k
    let b ← next history
    return history ++ [b]

/-- A randomized polynomial-time oracle algorithm that gives a verdict. It is a deterministic one that is also given a
string of coins. It is fully adaptive: each query is computed from the input, the coins and all the answers so far. -/
structure Reduction (α Q A : Type) [Coded α] [Coded Q] [Coded A] where
  /-- The number of coins. -/
  coins : α → ℕ
  algorithm : OracleAlgorithm (α × List Bool) Q A Bool
  coins_polyTime : PolyTime coins
  algorithm_polyTime : algorithm.IsPolyTime

variable {α Q A : Type} [Coded α] [Coded Q] [Coded A]

/-- The verdict on the input `x` when the oracle is the fixed function `O`. -/
def Reduction.verdict (R : Reduction α Q A) (O : Q → A) (x : α) : Law Bool := do
  let ρ ← unif (Fin (R.coins x) → Bool)
  return R.algorithm.run O (x, List.ofFn ρ)

/-- The verdict on the input `x` when each query `q` is answered with a fresh sample from `O q`. -/
def Reduction.verdictFresh (R : Reduction α Q A) (O : Q → Law A) (x : α) : Law Bool := do
  let ρ ← unif (Fin (R.coins x) → Bool)
  let input := (x, List.ofFn ρ)
  let answers ← process (fun history => O (R.algorithm.query input history)) (R.algorithm.rounds input)
  return R.algorithm.output input answers

/-- On every input that satisfies the promise, the verdict is wrong with probability at most `δ`. -/
def Decides (verdict : α → Law Bool) (L : PromiseProblem α) (δ : ℝ) : Prop :=
  (∀ x ∈ L.yes, (verdict x).pr (· = false) ≤ δ) ∧ ∀ x ∈ L.no, (verdict x).pr (· = true) ≤ δ

/-- A black-box reduction: one algorithm decides `L`, with error at most `1 / 3`, whichever attacker is its oracle. -/
def BlackBoxReduces (L : PromiseProblem α) (IsAttacker : (Q → A) → Prop) : Prop :=
  ∃ R : Reduction α Q A, ∀ O, IsAttacker O → Decides (R.verdict O) L (1 / 3)

/-- Membership in AM ∩ coAM, as classes of promise problems. -/
def InAMAndCoAM (L : PromiseProblem α) : Prop := L.InAM ∧ L.compl.InAM

/-! ## Attackers (Section 1 and Definition 11.1) -/

/-- The answer `a` consists of `c` distinct inputs on which `f` has the same value. -/
def IsCollision {n m : ℕ} (f : Str n → Str m) (c : ℕ) (a : Answer) : Prop :=
  ∃ xs : List (Str n), a = answer xs ∧ xs.length = c ∧ xs.Nodup ∧ ∃ y, ∀ x ∈ xs, f x = y

/-- A uniform input and a uniform member of its fiber. This is Sam's answer for one circuit. -/
def randomCollision {n m : ℕ} (f : Str n → Str m) : Law Answer := do
  let x ← unif (Str n)
  let x' ← sibling f x
  return answer [x, x']

/-- `sample` maps `r` bits to a pair of inputs, and uniform bits to within statistical distance `ε` of a random collision. -/
def SamplesCollisions {n m r : ℕ} (f : Str n → Str m) (ε : ℝ) (sample : Str r → Answer) : Prop :=
  (∀ ξ, ∃ x x' : Str n, sample ξ = answer [x, x']) ∧ statDist (law sample) (randomCollision f) ≤ ε

/-- A circuit, with its numbers of inputs and outputs. Its size is `codeLength`, the length of its description. -/
abbrev Circ : Type := Σ n m : ℕ, Netlist (Fin n) (Fin m)

/-- A collision finder maps every compressing circuit to a collision. -/
def IsCollisionFinder (O : Circ → Answer) : Prop :=
  ∀ n m (C : Netlist (Fin n) (Fin m)), if m < n then IsCollision C.run 2 (O ⟨n, m, C⟩) else O ⟨n, m, C⟩ = []

/-- A multicollision finder maps every circuit that compresses by a factor `c` to `c` points of one fiber. -/
def IsMulticollisionFinder (O : Circ × ℕ → Answer) : Prop :=
  ∀ n m (C : Netlist (Fin n) (Fin m)) c,
    if 2 ≤ c ∧ c * 2 ^ m ≤ 2 ^ n then IsCollision C.run c (O (⟨n, m, C⟩, c)) else O (⟨n, m, C⟩, c) = []

/-- A collision sampler takes a circuit of size `s` and `8 s + 8` bits, and samples its collisions to within `2 ^ -s`. -/
def IsCollisionSampler (O : (Σ C : Circ, Str (8 * codeLength C + 8)) → Answer) : Prop :=
  ∀ C : Circ, SamplesCollisions C.2.2.run (1 / 2 ^ codeLength C) fun ξ => O ⟨C, ξ⟩

/-! ## Hash families and PWPP -/

/-- A family of functions with keys in `K`, all computed by one polynomial-time algorithm. A key includes the security
parameter. Every element of `K` counts as a key, so a family whose valid keys are hard to recognize should be extended in any
way to all strings. No distribution on keys is needed, since our attackers succeed on every key. -/
structure Family (K : Type) [Coded K] where
  (inputs outputs : K → ℕ)
  hash : ∀ k, Str (inputs k) → Str (outputs k)
  inputs_polyTime : PolyTime inputs
  hash_polyTime : PolyTime fun p : Σ k, Str (inputs k) => hash p.1 p.2

/-- A hash function shortens its input. -/
structure HashFamily (K : Type) [Coded K] extends Family K where
  compresses : ∀ k, outputs k < inputs k

/-- The attacker `O` finds a collision under every key. -/
def HashFamily.BrokenBy {K : Type} [Coded K] (H : HashFamily K) (O : K → Answer) : Prop :=
  ∀ k, IsCollision (H.hash k) 2 (O k)

/-- The search problem "given `x`, find `y` with `Solution x y`" is in PWPP: it reduces to finding a collision in a
compressing circuit. -/
def InPWPP (Solution : List Bool → List Bool → Prop) : Prop :=
  ∃ (circuit : List Bool → Circ) (extract : List Bool × Answer → List Bool), PolyTime circuit ∧ PolyTime extract ∧
    ∀ x n m C, circuit x = ⟨n, m, C⟩ → m < n ∧ ∀ a, IsCollision C.run 2 a → Solution x (extract (x, a))

end CollisionNP
