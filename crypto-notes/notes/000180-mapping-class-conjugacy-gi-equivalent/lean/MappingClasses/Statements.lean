import MappingClasses.TwistWords
import GraphIsomorphism.Classification

/-!
# The results

Each algorithm is one deterministic Turing machine for all surfaces, closed or punctured. `PolyTime` bounds its running
time by a polynomial in the bit length of its input, `TimesPoly T` by `T` times such a polynomial, and `PolyTimeIn T` by
a polynomial in `T` and the bit length. These notions come from the shared library. The time bounds hold on all inputs,
and the answers are right on those that are the coordinates of mapping classes.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

/-! ## Theorem 1.1 -/

/-- Conjugacy has a polynomial-time many-one reduction to graph isomorphism. -/
def ReducesToGraphIsomorphism : Prop :=
  ∃ reduce : Input × Input → GraphCode × GraphCode, PolyTime reduce ∧
    ∀ f f' : MappingClass, Conjugate f f' ↔ Isomorphic (reduce (f.input, f'.input)).1 (reduce (f.input, f'.input)).2

/-- Graph isomorphism has a polynomial-time many-one reduction to the conjugacy of two classes of one surface, which is
closed or punctured as we please. -/
def GraphIsomorphismReduces (closed : Bool) : Prop :=
  ∃ reduce : GraphCode × GraphCode → Input × Input, PolyTime reduce ∧
    ∀ G H : GraphCode, ∃ f f' : MappingClass, reduce (G, H) = (f.input, f'.input) ∧
      f.S = f'.S ∧ f.S.closed = closed ∧ (Isomorphic G H ↔ Conjugate f f')

/-- **Theorem 1.1(a).** Conjugacy of mapping classes is equivalent to graph isomorphism. So are its restrictions to
closed surfaces and to punctured surfaces, even with both classes on one surface. -/
def EquivalentToGraphIsomorphism : Prop := ReducesToGraphIsomorphism ∧ ∀ closed, GraphIsomorphismReduces closed

/-- **Theorem 1.1(b).** In genus `g`, conjugacy can be decided in time `(6g)!` times a fixed polynomial in the length of
the input. -/
def BoundedGenus : Prop :=
  ∃ test : Input × Input → Bool, TimesPoly (fun ((T, _), _) => (6 * T.genus).factorial) test ∧
    ∀ f f' : MappingClass, test (f.input, f'.input) ↔ Conjugate f f'

/-- **Theorem 1.1(c).** If the first class is periodic or pseudo-Anosov, conjugacy can be decided in polynomial time. -/
def PeriodicOrPseudoAnosov : Prop :=
  ∃ test : Input × Input → Bool, PolyTime test ∧
    ∀ f f' : MappingClass, f.IsPeriodic ∨ f.IsPseudoAnosov → (test (f.input, f'.input) ↔ Conjugate f f')

/-! ## The remarks that follow it -/

/-- Conjugacy can be decided in time `n ^ O(log n)` on inputs of `n` bits. The two hypotheses are those of note 000178 on
graph isomorphism. They are published consequences of the classification of finite simple groups. -/
def Quasipolynomial : Prop :=
  GraphIsomorphism.Schreier → GraphIsomorphism.Cameron →
    ∃ test : Input × Input → Bool, PolyTimeIn (fun I => codeLength I ^ Nat.log 2 (codeLength I)) test ∧
      ∀ f f' : MappingClass, test (f.input, f'.input) ↔ Conjugate f f'

/-- A word in Dehn twists can be converted to coordinates, so all the algorithms accept words as well. -/
def WordsToCoordinates : Prop :=
  ∃ convert : Triangulation × TwistWord → ClassCode, PolyTime convert ∧
    ∀ (T : Triangulation) w φ, T.Spells w φ → IsLift T T φ ∧ convert (T, w) = classCode T T φ

/-- So can a word in any other generators and their inverses, given the coordinates of the generators. -/
def ProductsToCoordinates : Prop :=
  ∃ multiply : Triangulation × List (ClassCode × Bool) → ClassCode, PolyTime multiply ∧
    ∀ (T : Triangulation) (w : List (Perm Cusp × Bool)), (∀ letter ∈ w, IsLift T T letter.1) →
      multiply (T, w.map fun (φ, inverted) => (classCode T T φ, inverted)) =
        classCode T T (w.map fun (φ, inverted) => if inverted then φ⁻¹ else φ).prod

/-- Conjugacy stays as hard as graph isomorphism when the classes are words in Dehn twists. The exponents are bounded
and the curves are short, so the hardness does not come from writing numbers in binary. -/
def HardForWords : Prop :=
  ∀ closed, ∃ reduce : GraphCode × GraphCode → Triangulation × TwistWord × TwistWord, PolyTime reduce ∧
    ∀ G H : GraphCode, ∃ (f f' : MappingClass) (w w' : TwistWord), reduce (G, H) = (f.S.T, w, w') ∧
      f.S = f'.S ∧ f.S.closed = closed ∧ f.S.T.Spells w f.lift ∧ f.S.T.Spells w' f'.lift ∧
      (∀ letter ∈ w ++ w', letter.2.val.natAbs ≤ 8 ∧ ∀ n ∈ letter.1, n.val ≤ f.S.T.size ^ 4) ∧
      (Isomorphic G H ↔ Conjugate f f')

/-! ## Theorem 4.1 -/

/-- One can find in polynomial time whether a class is periodic, whether it is pseudo-Anosov, and the normal coordinates
of its canonical reduction system. On a closed surface a curve has many representatives that miss the vertex, and the
system `R` contains exactly one for each canonical curve. -/
def Decomposing (closed : Bool) : Prop :=
  ∃ decompose : Input → Bool × Bool × SystemCode, PolyTime decompose ∧
    ∀ f : MappingClass, f.S.closed = closed →
      ((decompose f.input).1 ↔ f.IsPeriodic) ∧ ((decompose f.input).2.1 ↔ f.IsPseudoAnosov) ∧
      ∃ R, f.S.T.IsCurveSystem R ∧ (decompose f.input).2.2 = f.S.T.systemCode R ∧
        R ⊆ f.crs ∧ (∀ γ ∈ f.crs, ∃ γ' ∈ R, f.S.Homotopic γ γ') ∧
        ∀ γ ∈ R, ∀ γ' ∈ R, f.S.Homotopic γ γ' → ∃ δ ∈ f.S.T.deck, δ * γ * δ⁻¹ = γ'

/-- For pseudo-Anosov classes `f` and `f'`, one can find in polynomial time a list `φ₁, …, φₛ` such that the conjugators
from `f` to `f'` are exactly the classes `φⱼ fᵗ`. -/
def ConjugatingPseudoAnosov (closed : Bool) : Prop :=
  ∃ solve : Input × Input → List ClassCode, PolyTime solve ∧
    ∀ f f' : MappingClass, f.S.closed = closed → f'.S.closed = closed → f.IsPseudoAnosov → f'.IsPseudoAnosov →
      ∃ L : List (Perm Cusp), solve (f.input, f'.input) = L.map (classCode f.S.T f'.S.T) ∧
        (∀ φ ∈ L, IsConjugator φ f f') ∧
        ∀ ψ, IsConjugator ψ f f' → ∃ φ ∈ L, ∃ t : ℤ, f'.S.Isotopic ψ (φ * f.lift ^ t)

/-- **Theorem 4.1.** Both can be done on closed surfaces. -/
def ClosedSurfaces : Prop := Decomposing (closed := true) ∧ ConjugatingPseudoAnosov (closed := true)

/-- Both can be done on punctured surfaces. The paper takes this from Theorem 8.10 of note 000179 on braids. -/
def PuncturedSurfaces : Prop := Decomposing (closed := false) ∧ ConjugatingPseudoAnosov (closed := false)

end MappingClasses
