import Choiceless.Construction
/-!
# What is proved

The three theorems of the introduction and the bound in the abstract, followed by some tests of the definitions. The
paper takes `p` to be a prime. The lower bounds for linear systems hold modulo any `p > 1`, and are stated in that way.
-/
namespace Choiceless
open Filter FirstOrder

/-- **Theorem 1.1.** The class of solvable linear systems is not definable in CPT. -/
def NotDefinable : Prop := ∀ (p : ℕ) [Fact (1 < p)], ¬Definable (solvableSystems p)

/-- The structures that `P` accepts, if a run that exceeds its bounds is regarded as rejecting. -/
def Program.acceptedWithin {τ : Vocabulary} (P : Program τ) (steps objects : ℕ → ℕ) : Set (FinStructure τ) :=
  {𝔄 | P.Accepts 𝔄 ∧ (∃ n ≤ steps 𝔄.size, P.HaltsAt 𝔄 n) ∧ (P.activeInRun 𝔄).ncard ≤ objects 𝔄.size}

/-- Nor is it definable in that sense (Remark 4.3). Only the bound on objects has to be polynomial. -/
def NotDefinableByCutoff : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)] (P : Program (linear p)) (steps objects : ℕ → ℕ),
    (∃ q : Polynomial ℕ, ∀ n, objects n ≤ q.eval n) → solvableSystems p ≠ P.acceptedWithin steps objects

/-- Gaussian elimination decides this class in polynomial time. -/
def SolvabilityInPolyTime : Prop := ∀ (p : ℕ) [Fact p.Prime], PolyTimeProperty (solvableSystems p)

/-- **Theorem 1.1, second sentence.** CPT does not capture polynomial time. -/
def DoesNotCapture : Prop :=
  ¬∀ (τ : Vocabulary) [τ.IsRelational] [Finite τ.Symbols], CapturesOn (Set.univ : Set (FinStructure τ))

/-- The run of `P` on `𝔄` has a state with more than `b` active objects. -/
def Program.NeedsMoreThan {τ : Vocabulary} (P : Program τ) (𝔄 : FinStructure τ) (b : ℝ) : Prop :=
  ∃ i, P.InRun 𝔄 i ∧ b < (active (P.state 𝔄 i)).ncard

/-- **Theorem 1.2.** The two systems over the grid of side `m` cannot be told apart with fewer than `2 ^ Ω(m)` active
objects, in any number of steps. -/
def ExponentialBound : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)],
    -- (a) One system is solvable and the other is not. They have the same coefficients, size Θ(m³), and at most six
    -- unknowns in an equation.
    (∃ C : ℕ, ∀ m ≥ 1,
      (untwisted p m).Solvable ∧ ¬(twisted p m).Solvable ∧ (untwisted p m).coeff = (twisted p m).coeff ∧
      ∀ L ∈ [untwisted p m, twisted p m],
        m ^ 3 ≤ L.toStructure.size ∧ L.toStructure.size ≤ C * m ^ 3 ∧ ∀ q, {u | L.coeff q u ≠ 0}.ncard ≤ 6) ∧
    -- (b) A program that accepts exactly one of them needs exponentially many objects on each.
    ∀ P : Program (linear p), ∃ ε > (0 : ℝ), ∀ m : ℕ, 1 ≤ m →
      ¬(P.Accepts (untwisted p m).toStructure ↔ P.Accepts (twisted p m).toStructure) →
      ∀ L ∈ [untwisted p m, twisted p m], P.NeedsMoreThan L.toStructure (2 ^ (ε * m))

/-- Part (b) still holds if the program is told where in the grid each unknown and equation lies (Sections 2 and 5.4):
the cells may be numbered in any way, and the program can compare their numbers. -/
def ExponentialBoundWithOrder : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)] (P : Program (linearWithOrder p)), ∃ ε > (0 : ℝ), ∀ m : ℕ, 1 ≤ m →
    ∀ number : Edge m ⊕ Vertex m → ℕ,
      ¬(P.Accepts (located number 0) ↔ P.Accepts (located number (point p 0))) →
      ∀ c ∈ [0, point p 0], P.NeedsMoreThan (located number c) (2 ^ (ε * m))

/-- Among linear systems, the program accepts exactly the solvable ones. Nothing else is asked of it. -/
def Program.TestsSolvability {p : ℕ} (P : Program (linear p)) : Prop :=
  ∀ L : LinearSystem p, P.Accepts L.toStructure ↔ L.Solvable

/-- **The bound in the abstract.** A choiceless test of solvability needs `2 ^ Ω(N ^ (1/3))` objects in the worst case
on systems of size at most `N`, however long it runs and however deeply it nests them. -/
def CubeRootBound : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)] (P : Program (linear p)), P.TestsSolvability →
    ∃ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∃ L : LinearSystem p,
      L.toStructure.size ≤ N ∧ P.NeedsMoreThan L.toStructure (2 ^ (ε * (N : ℝ) ^ (1 / 3 : ℝ)))

/-- **Theorem 1.3(a).** CPT does not capture polynomial time on colored graphs with classes of size at most `2 ^ 17`. -/
def ColoredGraphs : Prop := ¬CapturesOn {𝔄 : FinStructure coloredGraph | 𝔄.IsGraph ∧ 𝔄.IsColored (2 ^ 17)}

/-- **Theorem 1.3(b).** Nor does it on the colored structures in which each class has size at most `p ^ 5` and has as
its automorphism group a `p`-group of nilpotency class two. -/
def ClassTwoColors : Prop :=
  ∀ p : ℕ, p.Prime → ∃ (τ : Vocabulary) (_ : τ.IsRelational) (_ : Finite τ.Symbols) (_ : τ.IsOrdered),
    ¬CapturesOn {𝔄 : FinStructure τ | 𝔄.IsColored (p ^ 5) ∧ ∀ x,
      IsPGroup p (𝔄.induce (𝔄.colorClass x)).Aut ∧ Group.nilpotencyClass (𝔄.induce (𝔄.colorClass x)).Aut = 2}

/-- Some polynomial-time property differs on `C` from what any program accepts with polynomially many objects. Nothing
is asked of the program outside `C`. -/
def MissedByCutoffOn {τ : Vocabulary} [τ.IsRelational] [Finite τ.Symbols] (C : Set (FinStructure τ)) : Prop :=
  ∃ K, PolyTimeProperty K ∧ ∀ (P : Program τ) (steps objects : ℕ → ℕ),
    (∃ q : Polynomial ℕ, ∀ n, objects n ≤ q.eval n) → ¬∀ 𝔄 ∈ C, (𝔄 ∈ K ↔ 𝔄 ∈ P.acceptedWithin steps objects)

/-- Both parts of Theorem 1.3 hold if a run that exceeds its bounds is regarded as rejecting (Remark 4.3). -/
def ColorsByCutoff : Prop :=
  MissedByCutoffOn {𝔄 : FinStructure coloredGraph | 𝔄.IsGraph ∧ 𝔄.IsColored (2 ^ 17)} ∧
  ∀ p : ℕ, p.Prime → ∃ (τ : Vocabulary) (_ : τ.IsRelational) (_ : Finite τ.Symbols) (_ : τ.IsOrdered),
    MissedByCutoffOn {𝔄 : FinStructure τ | 𝔄.IsColored (p ^ 5) ∧ ∀ x,
      IsPGroup p (𝔄.induce (𝔄.colorClass x)).Aut ∧ Group.nilpotencyClass (𝔄.induce (𝔄.colorClass x)).Aut = 2}

/-! ## Tests of the definitions

A lower bound would be worthless if the programs defined here were weaker than intended. -/

/-- The objects are exactly the atoms and the finite sets of objects, and membership is well founded. These properties
determine `HF A` up to isomorphism. -/
def ObjectsAreSets : Prop :=
  ∀ A : Type, Function.Bijective (Sum.elim HF.atom HF.set : A ⊕ Finset (HF A) → HF A) ∧
    (∀ a : A, (HF.atom a).elems = ∅) ∧ (∀ s : Finset (HF A), (HF.set s).elems = s) ∧
    WellFounded fun x y : HF A => x ∈ y.elems

/-- A reachable state has finitely many active objects, so `ncard` counts them correctly. -/
def ActiveFinite : Prop :=
  ∀ (τ : Vocabulary) (P : Program τ) (𝔄 : FinStructure τ) (i : ℕ), (active (P.state 𝔄 i)).Finite

/-- Programs cannot choose: they give the same answer on isomorphic inputs. -/
def CannotChoose : Prop := ∀ (τ : Vocabulary) (P : Program τ), ClosedUnderIso {𝔄 | P.Accepts 𝔄}

/-- They can count without an order: whether every vertex of a directed graph has even out-degree is definable. -/
def CanCount : Prop := Definable {𝔄 : FinStructure Language.graph | ∀ x, Even {y | 𝔄.rel Language.adj ![x, y]}.ncard}

/-- Given an order, they can do all that a Turing machine can: CPT captures polynomial time on linearly ordered
structures, whose color classes have size 1. -/
def CapturesOnOrdered : Prop :=
  ∀ (τ : Vocabulary) [τ.IsRelational] [Finite τ.Symbols] [τ.IsOrdered], CapturesOn {𝔄 : FinStructure τ | 𝔄.IsColored 1}

/-- They can use deeply nested sets: as Dawar, Richerby and Rossman showed, a program finds the twist in the systems
without labels over any graph that is ordered, with polynomially many steps and objects. So the bound of
`ExponentialBoundWithOrder` fails without the labels. -/
def FindsTheTwist : Prop :=
  ∃ (P : Program (linearWithOrder 2)) (q : Polynomial ℕ),
    ∀ (V E : Type) [Fintype V] [Fintype E] (ends : E → Finset V), (∀ e, (ends e).card = 2) →
      ∀ number : E ⊕ V → ℕ, number.Injective → ∀ c : V → ZMod 2,
        let 𝔄 := (unlabeled ends c).ordered fun x => number (x.map Prod.fst Sigma.fst)
        P.HaltsWithin 𝔄 (q.eval 𝔄.size) ∧ (P.Accepts 𝔄 ↔ ∑ v, c v = 0)

/-- With enough objects a program can test solvability, so the hypotheses of the lower bounds can be met. -/
def SolvableWithoutBound : Prop := ∀ (p : ℕ) [Fact (1 < p)], ∃ P : Program (linear p), P.TestsSolvability

end Choiceless
