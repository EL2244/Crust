import Mathlib
import Shared.Algebra.Codes.Defs
import Shared.Complexity.Definitions.CircuitClasses
import Shared.Complexity.Definitions.Promise
import Shared.Complexity.Definitions.Satisfiability

/-!
# Definitions

Codes, polynomial time on Turing machines, promise problems, circuit satisfiability and the classes NP, RP, BPP and P/poly
are those of the shared library. In the input or output of an algorithm, a number is written in unary and a vector or matrix
as its table. A probabilistic algorithm is one that is also given polynomially many fair coins.
-/

noncomputable section

namespace DecodingHard

open Complexity PromiseProblem

/-! ## Decoding -/

/-- A binary word of length `N`. -/
abbrev Word (N : ℕ) : Type := Fin N → F2

/-- The relative weight of a word: the fraction of its coordinates that equal 1. -/
def rwt {ι : Type} [Fintype ι] (u : ι → F2) : ℝ := hammingNorm u / Fintype.card ι

/-- What a decoder is given: a generator matrix `G` of a binary linear code of length `N` and dimension `k`, and a received
word `y`. -/
structure Instance where
  (N k : ℕ)
  G : Matrix (Fin k) (Fin N) F2
  independent : LinearIndependent F2 fun i => G i
  y : Word N

/-- The code is the span of the rows of `G`. -/
def Instance.code (I : Instance) : LinearCode F2 (Fin I.N) := .ofGenerator I.G

/-- An instance is written as `(N, k, G, y)`. -/
instance : Coded Instance :=
  .comap (β := Σ N k, {G : Matrix (Fin k) (Fin N) F2 // LinearIndependent F2 fun i => G i} × Word N)
    (fun I => ⟨I.N, I.k, ⟨I.G, I.independent⟩, I.y⟩) fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h => by cases h; rfl

/-- Given a code, a word `y` and a number `w`, is there a codeword within distance `w` of `y`? The minimum distance of the code is
known to be at least `promised w`. -/
def DecodingWithDistance (promised : ℕ → ℝ) : PromiseProblem (Instance × ℕ) where
  yes := {x | x.1.code.DistanceAtLeast (promised x.2) ∧ ∃ c ∈ x.1.code, hammingDist x.1.y c ≤ x.2}
  no := {x | x.1.code.DistanceAtLeast (promised x.2) ∧ ¬∃ c ∈ x.1.code, hammingDist x.1.y c ≤ x.2}
  disjoint _ yes no := no.2 yes.2

/-- **Bounded-distance decoding** (Definition 1.1). The promise is `w ≤ α d(C)`. -/
def BDD (α : ℝ) : PromiseProblem (Instance × ℕ) := DecodingWithDistance fun w => w / α

/-- The problem in Vardy's form, as Courtois, Finiasz and Sendrier record it. An instance has a number `d`, a parity-check matrix
`H`, a syndrome `s` and a number `w`. The promise is that any `d - 1` or fewer columns of `H` are independent and that
`w ≤ (d - 1) / 2`. Is there a word `x` of weight at most `w` with `H x = s`? -/
def SyndromeDecoding : PromiseProblem (Σ r n : ℕ, ℕ × Matrix (Fin r) (Fin n) F2 × Word r × ℕ) :=
  let promise {r n : ℕ} (d : ℕ) (H : Matrix (Fin r) (Fin n) F2) (w : ℕ) :=
    (∀ S : Finset (Fin n), S.card < d → LinearIndependent F2 fun j : S => H.transpose j) ∧ 2 * w + 1 ≤ d
  { yes := {⟨_, _, d, H, s, w⟩ | promise d H w ∧ ∃ x, hammingNorm x ≤ w ∧ H.mulVec x = s}
    no := {⟨_, _, d, H, s, w⟩ | promise d H w ∧ ¬∃ x, hammingNorm x ≤ w ∧ H.mulVec x = s}
    disjoint := fun _ yes no => no.2 yes.2 }

/-- There is an efficient decoder for the numbers of errors that are `allowed`. That is, some probabilistic polynomial-time
algorithm, given a code and a word that differs from the codeword `c` in an allowed number of positions, returns `c` with
probability at least 2/3. -/
def Correctable (allowed : Instance → ℕ → Prop) : Prop :=
  ∃ (decode : ∀ x : Instance × List Bool, Word x.1.N) (t : ℕ), PolyTime decode ∧
    ∀ I : Instance, ∀ c ∈ I.code, allowed I (hammingDist I.y c) →
      2 / 3 ≤ coinProb (poly t (codeLength I)) fun coins => decode (I, coins) = c

/-- There are at most `α d(C)` errors. -/
def WithinFraction (α : ℝ) (I : Instance) (errors : ℕ) : Prop := I.code.DistanceAtLeast (errors / α)

/-- The code has length `N`, dimension `⌈R N⌉` and minimum distance at least `δ N`, and there are at most `η N` errors. -/
def InGoodCode (R : ℚ) (δ η : ℝ) (I : Instance) (errors : ℕ) : Prop :=
  I.k = ⌈R * I.N⌉₊ ∧ I.code.DistanceAtLeast (δ * I.N) ∧ errors ≤ η * I.N

/-- The search form of bounded-distance decoding is easy. That is, some probabilistic polynomial-time algorithm, given a
yes-instance, returns a codeword within distance `w` of `y` with probability at least 2/3. -/
def Findable (α : ℝ) : Prop :=
  ∃ (find : ∀ x : (Instance × ℕ) × List Bool, Word x.1.1.N) (t : ℕ), PolyTime find ∧
    ∀ x ∈ (BDD α).yes, 2 / 3 ≤ coinProb (poly t (codeLength x)) fun coins =>
      find (x, coins) ∈ x.1.code ∧ hammingDist x.1.y (find (x, coins)) ≤ x.2

/-! ## Complexity -/

section
variable {X Y : Type} [Coded X] [Coded Y]

/-- A randomized reduction in the sense of Valiant and Vazirani. It takes polynomial time, maps a yes-instance to a
yes-instance with at least inverse-polynomial probability, and always maps a no-instance to a no-instance. (The library's
`RandomlyReducesTo` is another notion, with probability 2/3 on both sides.) -/
def OneSidedReduces (A : PromiseProblem X) (B : PromiseProblem Y) : Prop :=
  ∃ c : ℕ, RandomlyReducesWith (fun a => 1 / poly c (codeLength a)) (fun _ => 1) A B

/-- Circuit satisfiability has such a reduction to `A`. -/
def NPHardUnderRandomizedReductions (A : PromiseProblem X) : Prop := OneSidedReduces (ofSet CircuitSAT) A

/-- Circuits of polynomial size accept the yes-instances and reject the no-instances. -/
def HasSmallCircuits (A : PromiseProblem X) : Prop :=
  ∃ L ∈ PPoly, (∀ a ∈ A.yes, encode a ∈ L) ∧ ∀ a ∈ A.no, encode a ∉ L

/-- Promise-UP. Among the strings up to some polynomial length, a polynomial-time verifier accepts exactly one for each
yes-instance, and none for each no-instance. -/
def InUP (A : PromiseProblem X) : Prop := ∃ (V : Set (X × List Bool)) (c : ℕ), PolyDecidable V ∧
  let witness (a : X) (w : List Bool) := w.length ≤ poly c (codeLength a) ∧ (a, w) ∈ V
  (∀ a ∈ A.yes, ∃! w, witness a w) ∧ ∀ a ∈ A.no, ∀ w, ¬witness a w

/-- The languages with unique witnesses. -/
def UP : Set Lang := {L | InUP (ofSet L)}

end

/-! ## Quadratic equations -/

/-- The polynomial `∑ᵢⱼ Mᵢⱼ xᵢ xⱼ`, where `x₀ = 1` and the variables are `x₁, …, xₙ`. Every polynomial of degree at most 2 has
this form. -/
def quadratic {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F2) (z : Word n) : F2 :=
  let x : Word (n + 1) := Fin.cons 1 z
  ∑ i, ∑ j, M i j * x i * x j

/-- A system of equations of degree at most 2 in `n` variables. -/
structure QuadraticSystem where
  n : ℕ
  equations : List (Matrix (Fin (n + 1)) (Fin (n + 1)) F2)

/-- The assignments at which all the polynomials are zero. -/
def QuadraticSystem.solutions (Q : QuadraticSystem) : Set (Word Q.n) := {z | ∀ M ∈ Q.equations, quadratic M z = 0}

/-- A system is written as `n` and the list of its matrices. -/
instance : Coded QuadraticSystem :=
  .comap (β := Σ n, List (Matrix (Fin (n + 1)) (Fin (n + 1)) F2)) (fun Q => ⟨Q.n, Q.equations⟩)
    fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl

/-- The weights in the code `C` and in its coset `y + C` reflect whether `Q` has a solution. A word is light if its relative weight
is at most `light`, and heavy if its relative weight is in the set `heavy`. -/
structure Reflects {ι : Type} [Fintype ι] (Q : QuadraticSystem) (C : LinearCode F2 ι) (y : ι → F2) (light : ℝ)
    (heavy : Set ℝ) : Prop where
  /-- If there is a solution, then some word of `y + C` is light. -/
  close : Q.solutions.Nonempty → ∃ c ∈ C, rwt (y + c) ≤ light
  /-- If there is at most one, then every nonzero word of `C` is heavy, -/
  distance : Q.solutions.Subsingleton → ∀ c ∈ C, c ≠ 0 → rwt c ∈ heavy
  /-- and so are all words of `y + C` but at most one. -/
  alone : Q.solutions.Subsingleton → {c | c ∈ C ∧ rwt (y + c) ∉ heavy}.Subsingleton
  /-- If there is none, then every word of `y + C` is heavy. -/
  far : Q.solutions = ∅ → ∀ c ∈ C, rwt (y + c) ∈ heavy

/-- The product `(1/2) (3/4) (7/8) ⋯ (1 - 2⁻ʳ)`. -/
def γ (r : ℕ) : ℝ := ∏ j ∈ Finset.range r, (1 - 1 / 2 ^ (j + 1))

end DecodingHard
