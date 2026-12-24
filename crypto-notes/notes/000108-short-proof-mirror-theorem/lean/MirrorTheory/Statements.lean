import MirrorTheory.Definitions
/-!
# What is proved

The statements follow the paper's order. Its hypotheses `p ≤ N` are left out of the lower bounds, since `(N)ₚ` is zero
beyond that point. All divisions are of real numbers.
-/
noncomputable section
open Finset Cryptography
open Real (exp)
open Fintype (card)
open scoped Pointwise

namespace MirrorTheory

/-! ## The introduction -/

/-- **Gluing can only help.** Throw rigid sets into a group of order `N`, independently and uniformly. If the cubes of their
sizes add up to at most `N / 8`, they are at least as likely to avoid a collision as the same number of loose points. -/
def GluingHelps : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (k : ℕ) (A : Fin k → Finset G), 8 * ∑ j, #(A j) ^ 3 ≤ card G →
    (unif (Fin (∑ j, #(A j)) → G)).pr Function.Injective ≤
      (unif (Fin k → G)).pr fun g => Pairwise fun i j => Disjoint (g i • A i) (g j • A j)

/-- **Theorem 1.2, the mirror theorem.** -/
def MirrorTheorem : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (p e : ℕ) (S : System G (Fin p) (Fin e)), S.IsAcyclic → S.NonDegenerate →
    8 * ∑ A ∈ S.nontrivialComponents, #A ^ 3 ≤ card G → S.MirrorInequality

/-- The mirror theorem in its usual form, with `ξ² p ≤ N / 8`, or with Patarin's `(ξ - 1)² p ≤ N / 67` (Section 5.2). -/
def UsualForm : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (p e : ℕ) (S : System G (Fin p) (Fin e)), S.IsAcyclic → S.NonDegenerate →
    8 * S.maxSize ^ 2 * p ≤ card G ∨ 67 * (S.maxSize - 1) ^ 2 * p ≤ card G → S.MirrorInequality

/-- **Theorem 1.3, the range of the mirror theorem.** Over bit strings, with components of size at most `ξ`, the mirror
inequality holds up to `max (N / ξ², √N)` unknowns and fails from there on, up to a constant factor. -/
def Range : Prop :=
  ∀ (n : ℕ) (ξ : ℝ), 18 ≤ n → 64 ≤ ξ → ξ ≤ 2 ^ n →
    let M : ℝ := max (2 ^ n / ξ ^ 2) √(2 ^ n)
    ∃ p₀ : ℕ, M / 8 < p₀ ∧ p₀ ≤ 81 * M ∧ IsThreshold 1 n ξ p₀

/-- On `q ≤ N / 64` distinct inputs, every list of non-zero outputs is at least as likely for `π(0‖x) ⊕ π(1‖x)` as for a
random function. Here `N = 2 ^ (n + 1)`. -/
def XorOutputsAreLikely : Prop :=
  ∀ (n q : ℕ) (x : Fin q → Fin n → ZMod 2) (y : Fin q → Fin (n + 1) → ZMod 2), 64 * q ≤ 2 ^ (n + 1) → x.Injective →
    (∀ i, y i ≠ 0) → (1 / 2 ^ (n + 1) : ℝ) ^ q ≤ (law xorOfPermutation).pr fun f => ∀ i, f (x i) = y i

/-- So the advantage of `q ≤ N / 64` adaptive queries is at most the probability that `q` uniform strings include a zero,
and hence at most `q / N`. -/
def XorIsPseudorandom : Prop :=
  ∀ n q : ℕ, 64 * q ≤ 2 ^ (n + 1) →
    let N : ℝ := 2 ^ (n + 1)
    let ideal := randomOracle (Fin n → ZMod 2) (Fin (n + 1) → ZMod 2)
    QueryIndist q (1 - (1 - 1 / N) ^ q) (law xorOfPermutation) ideal ∧ QueryIndist q (q / N) (law xorOfPermutation) ideal

/-- Waiting for a zero at distinct inputs attains the first of these bounds, and no strategy with `q ≤ N / 64` queries is better. -/
def WaitingForZeroIsBest : Prop :=
  ∀ (n : ℕ) (xs : List (Fin n → ZMod 2)), xs.Nodup →
    let D : QueryAlg (Fin n → ZMod 2) (Fin (n + 1) → ZMod 2) Bool := waitForZero xs
    let advantage (D : QueryAlg _ _ Bool) := D.advantage (law xorOfPermutation) (randomOracle _ _)
    D.AtMost xs.length ∧ advantage D = 1 - (1 - 1 / 2 ^ (n + 1)) ^ xs.length ∧
      (64 * xs.length ≤ 2 ^ (n + 1) → ∀ D', D'.AtMost xs.length → advantage D' ≤ advantage D)

/-! ## Section 3: random sets -/

/-- **Theorem 3.1,** from which the mirror theorem and Corollaries 3.2, 5.6 and 6.1 follow. -/
def RandomSetsTheorem : Prop :=
  ∀ (H Ω C : Type) [Group H] [Fintype H] [MulAction H Ω] [Fintype Ω] [DecidableEq Ω] [Fintype C] [DecidableEq C]
    (R : RandomSets Ω C), R.Hypotheses H → R.s ≤ 1 / 8 →
    exp (R.γ / 3 - 4 * R.s * R.m) * ∏ i ∈ Icc 1 R.k', R.b i ≤
      (Law.pi fun j : Fin (R.k' + 1) => R.μ j).pr fun B => Pairwise fun i j => Disjoint (B i) (B j)

/-- **Corollary 3.2, forbidden values.** -/
def ForbiddenValues : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (F : Finset G) (p e : ℕ) (S : System G (Fin p) (Fin e)), S.IsAcyclic → S.NonDegenerate →
    8 * (S.maxSize * #F ^ 2 + ∑ A ∈ S.nontrivialComponents, #A ^ 3) ≤ card G →
    (card G - #F).descFactorial p / (card G : ℝ) ^ e ≤ Nat.card {P // S.IsSolution P ∧ P.Injective ∧ ∀ a, P a ∉ F}

/-! ## Section 5: where the inequality fails -/

/-- **Proposition 5.1.** Up to the birthday bound, the components may have any size. -/
def BirthdayRange : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (p e : ℕ) (S : System G (Fin p) (Fin e)), S.IsAcyclic → S.NonDegenerate →
    p ^ 2 ≤ card G → S.MirrorInequality

/-- The same for systems with cycles, provided the equations are consistent (Section 5.2). -/
def BirthdayRangeWithCycles : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (p e : ℕ) (S : System G (Fin p) (Fin e)), (∃ P, S.IsSolution P) → S.NonDegenerate →
    p ^ 2 ≤ card G → S.MirrorInequality

/-- **Example 5.2.** For `N = 2³⁰`, there are 240 components of size 256 that violate the mirror inequality. Here
`ξ p < N / 68`, so the version of the theorem with the linear condition `(ξ - 1) p ≤ N / 67` is false. -/
def ExplicitCounterexample : Prop :=
  ∃ (e : ℕ) (S : System (BitStrings 30) (Fin 61440) (Fin e)), S.IsAcyclic ∧ S.NonDegenerate ∧
    (∀ A ∈ S.components, #A = 256) ∧ S.distinctSolutions < 999 / 1000 * S.average

/-- **Theorem 5.3.** Systems whose components all have size `ξ` can fall exponentially short of the average. -/
def Counterexamples : Prop :=
  ∀ n t p : ℕ, 6 ≤ t → 2 ^ t ∣ p →
    let N : ℝ := 2 ^ n
    let ξ : ℝ := 2 ^ t
    max (20 * N / ξ ^ 2) (4 * √N) ≤ p → p ≤ N / (2 * ξ) →
    ∃ (e : ℕ) (S : System (BitStrings n) (Fin p) (Fin e)), S.IsAcyclic ∧ S.NonDegenerate ∧
      (∀ A ∈ S.components, #A = 2 ^ t) ∧ S.distinctSolutions ≤ exp (-(ξ * p ^ 3 / (50 * N ^ 2))) * S.average

/-- There are counterexamples with arbitrarily large components, whose cubes add up to just `20 N`. Like those of
`CubesAreNecessary` and `NoLinearCondition`, they have less than one percent of the average number of solutions. -/
def CubesAreTight : Prop :=
  ∀ t, 6 ≤ t → ∃ (n p e : ℕ) (S : System (BitStrings n) (Fin p) (Fin e)), S.IsAcyclic ∧ S.NonDegenerate ∧
    (∀ A ∈ S.components, #A = 2 ^ t) ∧ ∑ A ∈ S.components, #A ^ 3 = 20 * 2 ^ n ∧ S.distinctSolutions < S.average / 100

/-- **The cubes are necessary.** With any lower power in their place the mirror theorem is false, however small the constant. -/
def CubesAreNecessary : Prop :=
  ∀ α c : ℝ, α < 3 → 0 < c → ∃ (n p e : ℕ) (S : System (BitStrings n) (Fin p) (Fin e)), S.IsAcyclic ∧ S.NonDegenerate ∧
    ∑ A ∈ S.components, (#A : ℝ) ^ α ≤ c * 2 ^ n ∧ S.distinctSolutions < S.average / 100

/-- **Remark 5.4.** The threshold when an error of one percent is allowed, up to a factor of `81`. -/
def ApproximateRange : Prop :=
  ∀ (n : ℕ) (ξ : ℝ), 18 ≤ n → 64 ≤ ξ → ξ ≤ 2 ^ n →
    let N : ℝ := 2 ^ n
    let M : ℝ := max (max (N / ξ ^ 2) √N) ((N ^ 2 / ξ) ^ (1 / 3 : ℝ))
    ∃ p₀ : ℕ, M / 81 < p₀ ∧ p₀ ≤ 81 * M ∧ IsThreshold (99 / 100) n ξ p₀

/-- **Remark 5.5.** No linear condition `ξ p ≤ c N` implies the mirror inequality. -/
def NoLinearCondition : Prop :=
  ∀ c : ℝ, 0 < c → ∃ (n p e : ℕ) (S : System (BitStrings n) (Fin p) (Fin e)), S.IsAcyclic ∧ S.NonDegenerate ∧
    (S.maxSize * p : ℝ) ≤ c * 2 ^ n ∧ S.distinctSolutions < S.average / 100

/-- **Corollary 5.6, small intersections.** Squares suffice if translates of two rigid sets share at most `w` points, and no set
contains a difference more than `w` times. The rigid set of a component `A` is `A.image P`, for any one solution `P`. -/
def SmallIntersections : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (p e : ℕ) (S : System G (Fin p) (Fin e)) (P : Fin p → G) (w : ℝ),
    S.IsAcyclic → S.NonDegenerate → S.IsSolution P → 2 ≤ w →
    (∀ A ∈ S.nontrivialComponents, ∀ B ∈ S.nontrivialComponents, A ≠ B → ∀ g : G, #(g • A.image P ∩ B.image P) ≤ w) →
    (∀ A ∈ S.nontrivialComponents, ∀ g ≠ 1, #{x ∈ A ×ˢ A | (P x.1)⁻¹ * P x.2 = g} ≤ w) →
    w * ∑ A ∈ S.nontrivialComponents, (#A : ℝ) ^ 2 ≤ card G / 8 → S.MirrorInequality

/-! ## Section 6: using the theorem -/

/-- **Corollary 6.1, several permutations.** The unknown `a` is a value of the permutation `cls a`, and only values of the same
permutation must be distinct. -/
def SeveralPermutations : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (p e r : ℕ) (cls : Fin p → Fin r) (S : System G (Fin p) (Fin e)), S.IsAcyclic →
    (∀ a b, a ≠ b → cls a = cls b → ¬S.Identifies a b) →
    let N : ℝ := card G
    let pairs (A : Finset (Fin p)) : ℝ := #A * (#A - 1)
    let s := (∑ A ∈ S.nontrivialComponents, (#A : ℝ) ^ 3) / N
    let m := (∑ A ∈ S.nontrivialComponents, pairs A) / N
    let m' := (∑ A ∈ S.nontrivialComponents, ∑ c, pairs {a ∈ A | cls a = c}) / N
    s ≤ 1 / 8 →
    exp (m' / 2 - 4 * s * m) * (∏ c, (card G).descFactorial #{a | cls a = c} : ℕ) / N ^ e ≤
      Nat.card {P // S.IsSolution P ∧ ∀ a b, a ≠ b → cls a = cls b → P a ≠ P b}

/-- **Theorem 6.2.** The oracle answers `(i, x)` with the value at `x` of the `i`-th of `u` independent instances of Encrypted
Davies–Meyer. The distinguisher makes at most `q ≤ N / 128` queries to each, adaptively and in any order. -/
def EncryptedDaviesMeyerIsPseudorandom : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (u q : ℕ) (D : QueryAlg (Fin u × G) G Bool), 128 * q ≤ card G →
    (∀ i, D.CostsAtMost (fun x => if x.1 = i then 1 else 0) q) →
    D.advantage (law fun (π : Fin u → Equiv.Perm G × Equiv.Perm G) x => encryptedDaviesMeyer (π x.1) x.2)
      (randomOracle (Fin u × G) G) ≤ 161 * u * q ^ 2 / card G ^ 2

/-- **Theorem 6.3.** The sets are functions `B j (ω j)` of independent random variables. The event `E j` depends only on
`ω 0, …, ω j`, and has probability at most `d j` given the earlier ones. The paper has no event at `j = 0`. -/
def RandomSetsAvoidingEvents : Prop :=
  ∀ (H Ω C : Type) [Group H] [Fintype H] [MulAction H Ω] [Fintype Ω] [DecidableEq Ω] [Fintype C] [DecidableEq C]
    (R : RandomSets Ω C), R.Hypotheses H → R.s ≤ 1 / 8 → 4 * ∑ j ∈ range (R.k' + 1), R.n j ≤ R.N →
  ∀ (X : Type) (ν : Fin (R.k' + 1) → Law X) (B : Fin (R.k' + 1) → X → Finset Ω)
    (E : Fin (R.k' + 1) → (Fin (R.k' + 1) → X) → Prop) (d : Fin (R.k' + 1) → ℝ),
    (∀ j, (ν j).map (B j) = R.μ j) → (∀ j, DependsOn (E j) (Set.Iic j)) →
    (∀ j ω, ((ν j).pr fun x => E j (Function.update ω j x)) ≤ d j) → (∀ j, d j ≤ 1 / 2) →
    let p' : ℝ := ∑ j ∈ Icc 1 R.k, (R.n j : ℝ)
    exp (R.γ / 3 - 4 * R.s * R.m - 3 * ∑ j, d j * (1 + R.n j * p' / R.N)) * ∏ i ∈ Icc 1 R.k', R.b i ≤
      (Law.pi ν).pr fun ω => (Pairwise fun i j => Disjoint (B i (ω i)) (B j (ω j))) ∧ ∀ j, ¬E j ω

/-- **Corollary 6.4, equations and non-equations.** The non-equations are the negations of the equations of `T`. -/
def NonEquations : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (p e v : ℕ) (S : System G (Fin p) (Fin e)) (T : System G (Fin p) (Fin v)),
    S.IsAcyclic → S.NonDegenerate → (∀ i, S.component (T.tail i) ≠ S.component (T.head i)) →
    2 ≤ S.maxSize → 8 * S.maxSize ^ 2 * p ≤ card G → 2 * v ≤ card G →
    exp (-(16 / 5 * v / card G)) * S.average ≤ Nat.card {P // S.IsSolution P ∧ P.Injective ∧ ∀ i, ¬T.Holds P i}

end MirrorTheory
