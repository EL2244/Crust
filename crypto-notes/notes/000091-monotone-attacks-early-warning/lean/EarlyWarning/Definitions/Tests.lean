import EarlyWarning.Definitions.Procedures

/-!
# Monotone attacks, and the tests for them (Sections 5.2, 5.3 and 6)

The paper defines these notions for decoders, and uses them again in Section 9.4 for attacks on the key exchange. So they
are defined here for any problem whose instances are made from independent errors.

As in the paper, a test treats an attack as an arbitrary function, and is charged `2 ^ g` steps for each call.
-/

noncomputable section
namespace EarlyWarning

/-- The number of errors in the full problem. -/
irreducible_def t : ℕ := 384

variable {Ω Setup Input Output : Type} [Finite Ω] [Nonempty Ω]

/-! ## Lists of errors -/

variable (Ω) in
/-- A list of `v` independent uniform errors. -/
def randomList (v : ℕ) : Law (List Ω) := law fun x : Fin v → Ω => List.ofFn x

/-- The fraction of the lists of `v` errors that lie in `S`. -/
def density (S : Set (List Ω)) (v : ℕ) : ℝ := (randomList Ω v).pr (· ∈ S)

/-- The set is closed under reordering a list and under deleting errors from it. For a set of lists that an attack solves, this
says that *removing an error never hurts*. -/
def DownwardClosed (S : Set (List Ω)) : Prop := ∀ x ∈ S, ∀ y : List Ω, y.Perm x ∨ y.Sublist x → y ∈ S

/-! ## Attacks -/

/-- A problem with errors from `Ω`. An attack on it is a function from `Input` to `Output`. The attack's coins are part of
its input. -/
structure Problem (Ω Setup Input Output : Type) where
  /-- The distribution of `ρ`, which is all the randomness apart from the errors. For decoding, `ρ` consists of the matrix and
  the decoder's coins. -/
  setup : Law Setup
  /-- What the attack is given. -/
  input : Setup → List Ω → Input
  /-- What it has to output. -/
  solution : Setup → List Ω → Output

namespace Problem

variable (P : Problem Ω Setup Input Output) (A : Input → Output)

/-- Given `ρ`, the attack succeeds on the errors `x`. -/
def Solves (ρ : Setup) (x : List Ω) : Prop := A (P.input ρ x) = P.solution ρ x

/-- The probability `p_v(A)` that the attack succeeds on `v` errors. -/
def success (v : ℕ) : ℝ := P.setup.ex fun ρ => (randomList Ω v).pr (P.Solves A ρ)

/-- **Definition 5.5.** The attack does no better than if each of its `2 ^ g` steps were one of Prange's guesses. -/
def WithinBaseline (g : ℝ) : Prop := ∀ v ≤ t, P.success A v ≤ 2 ^ (g - v)

/-- **Definition 5.8.** For each `ρ` the attack succeeds on a downward closed set. At full size these sets have mean density
at least `2 ^ (-s)`. And *its luck lies in the errors*: their density `μ ρ` is about the same for all `ρ`. The last formula measures this
by a Kullback–Leibler divergence, which is 0 if `μ` is constant. The attack may have further successes, as Prange's does when two
errors cancel. -/
def IsMonotone (s a : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ s ∧ ∃ S : Setup → Set (List Ω),
    let μ ρ := density (S ρ) t
    let mean := P.setup.ex μ
    (∀ ρ, DownwardClosed (S ρ)) ∧ (∀ ρ, ∀ x ∈ S ρ, P.Solves A ρ x) ∧ 2 ^ (-s) ≤ mean ∧
      (P.setup.ex fun ρ => μ ρ / mean * Real.logb 2 (μ ρ / mean)) ≤ a

/-- With running time `2 ^ g`, the attack has monotone work factor at most `2 ^ c`. The value 0.001 lets `μ` vary by a few percent. -/
def MonotoneWorkFactorLE (g c : ℝ) : Prop := P.IsMonotone A (c - g) 0.001

end Problem

/-! ## Black-box tests -/

/-- A test calls an attack on inputs and coins of its choice, and returns `true` for a warning. -/
abbrev Test (Input Output : Type) := Procedure Input Output Bool

/-- The probability that the test warns about the attack. -/
def warns (test : Test Input Output) (A : Input → Output) : ℝ := (test.run A).pr (· = true)

/-- The test very probably warns about the attack. -/
def Detects (test : Test Input Output) (A : Input → Output) : Prop := 0.97 ≤ warns test A

/-- The test almost never warns about the attack. -/
def IsQuietOn (test : Test Input Output) (A : Input → Output) : Prop := warns test A ≤ 1 / 2 ^ 20

/-- The number of calls of `2 ^ g` steps that fit into `2 ^ budget` steps. -/
def affordableCalls (budget g : ℝ) : ℕ := ⌊(2 : ℝ) ^ (budget - g)⌋₊

namespace Problem

variable (P : Problem Ω Setup Input Output)

/-- **Definition 5.6.** For attacks with running time `2 ^ g`, the test keeps to `2 ^ budget` steps and is sound. -/
def IsSound (test : Test Input Output) (budget g : ℝ) : Prop :=
  test.CallsAtMost (affordableCalls budget g) ∧ ∀ A, P.WithinBaseline A g → IsQuietOn test A

/-- **Definition 5.7.** The test is sound, and detects every attack whose monotone work factor is at most `2 ^ level`. -/
def Attains (test : Test Input Output) (budget g level : ℝ) : Prop :=
  P.IsSound test budget g ∧ ∀ A, P.MonotoneWorkFactorLE A g level → Detects test A

open Classical in
/-- Call the attack on one instance, and see whether it succeeds. -/
def tryOn (ρ : Setup) (x : List Ω) : Procedure Input Output Bool :=
  .call (P.input ρ x) fun answer => .ret (answer = P.solution ρ x)

/-- Try the attack on a fresh instance with `v` errors. -/
def challenge (v : ℕ) : Procedure Input Output Bool := .sample P.setup fun ρ => .sample (randomList Ω v) (P.tryOn ρ)

/-- **Definition 6.3.** The challenge test warns if the attack solves at least `N₀` out of `N` instances with `v` errors. -/
def challengeTest (N v N₀ : ℕ) : Test Input Output := (P.challenge v).atLeast N₀ N

end Problem

/-! ## The splitting test -/

/-- The parameters of a splitting test at one depth `ℓ`. -/
structure Generation where
  /-- `v_ℓ`, the number of errors of a node. -/
  errors : ℕ
  /-- `n_ℓ`, the number of children of each parent. -/
  branching : ℕ
  /-- `κ_ℓ`. A tree is marked if more than this many of its nodes are solved. -/
  threshold : ℕ∞

/-- The parameters of a splitting test. -/
structure Plan where
  generations : List Generation
  /-- The number of trees. -/
  N : ℕ
  /-- The number of marked trees that causes a warning. -/
  N₀ : ℕ
  /-- The number of calls that are allowed for nodes other than roots. -/
  B : ℕ

/-- The conditions of Definition 6.4. The paper also asks for the other parameters to be positive, which no theorem needs. -/
structure Plan.IsValid (plan : Plan) : Prop where
  increasing : (0 :: plan.generations.map (·.errors)).Pairwise (· < ·)
  short : ∀ gen ∈ plan.generations, 2 * gen.errors ^ 2 ≤ t ^ 2
  one_root : plan.generations.head?.map (·.branching) = some 1
  last_threshold : plan.generations.getLast?.map (·.threshold) = some 0

/-- Give each parent its children, each of which extends it by independent uniform errors. -/
def Generation.children (gen : Generation) (parents : List (List Ω)) : Law (List (List Ω)) :=
  (parents.flatMap (List.replicate gen.branching)).mapM fun x => (randomList Ω (gen.errors - x.length)).map (x ++ ·)

namespace Problem

variable (P : Problem Ω Setup Input Output)

/-- Grow the remaining generations of a tree from its solved nodes `parents`, and return whether the tree gets marked. -/
def grow (ρ : Setup) : List Generation → List (List Ω) → Procedure Input Output Bool
  | [], _ => return false
  | gen :: later, parents => .sample (gen.children parents) fun nodes => do
    let solved ← nodes.filterM (P.tryOn ρ)
    if gen.threshold < solved.length then return true else grow ρ later solved

/-- Grow one tree, with its own `ρ`. Its root is the child of the empty list. -/
def growTree (generations : List Generation) : Procedure Input Output Bool :=
  .sample P.setup fun ρ => P.grow ρ generations [[]]

/-- **Definition 6.4.** The splitting test warns if at least `N₀` out of `N` trees are marked. It also stops and warns if it needs
more than `B` calls besides the `N` for the roots. -/
def splittingTest (plan : Plan) : Test Input Output :=
  ((P.growTree plan.generations).atLeast plan.N₀ plan.N).stopAfter true (plan.N + plan.B)

end Problem

/-! ## The parameters of Table 2 -/

/-- For iterations of `2 ^ 30` steps. -/
def fastPlan : Plan where
  generations := [⟨36, 1, ⊤⟩, ⟨43, 34, ⊤⟩, ⟨53, 136, ⊤⟩, ⟨66, 490, 198765⟩, ⟨76, 118, 45025⟩, ⟨87, 340, 15591⟩,
    ⟨101, 931, 1676⟩, ⟨122, 8057, 0⟩]
  N := 352000000
  N₀ := 5
  B := affordableCalls 60 30 - 352000000

/-- For iterations of `2 ^ 40.5` steps, like Prange's. -/
def mainPlan : Plan where
  generations := [⟨45, 1, ⊤⟩, ⟨49, 6, ⊤⟩, ⟨54, 7, ⊤⟩, ⟨62, 12, ⊤⟩, ⟨73, 18, 817⟩, ⟨82, 15, 118⟩, ⟨87, 7, 27⟩, ⟨101, 57, 0⟩]
  N := 474000
  N₀ := 2
  B := affordableCalls 60 40.5 - 474000

/-- For iterations of `2 ^ 44` steps. -/
def slowPlan : Plan where
  generations := [⟨49, 1, ⊤⟩, ⟨55, 6, ⊤⟩, ⟨65, 17, ⊤⟩, ⟨83, 25, 342⟩, ⟨91, 12, 96⟩, ⟨101, 17, 22⟩, ⟨111, 30, 7⟩, ⟨118, 4, 0⟩]
  N := 44000
  N₀ := 1
  B := affordableCalls 60 44 - 44000

/-- For attacks on the key exchange, with iterations of `2 ^ 40.5` steps. -/
def exchangePlan : Plan where
  generations := [⟨51, 1, ⊤⟩, ⟨58, 10, ⊤⟩, ⟨69, 35, ⊤⟩, ⟨88, 57, 2781⟩, ⟨97, 15, 521⟩, ⟨103, 12, 79⟩, ⟨113, 18, 5⟩,
    ⟨120, 36, 0⟩]
  N := 504000
  N₀ := 1
  B := affordableCalls 60 40.5 - 504000

end EarlyWarning
