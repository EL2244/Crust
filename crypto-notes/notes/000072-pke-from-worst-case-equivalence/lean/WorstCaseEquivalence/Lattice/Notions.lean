import WorstCaseEquivalence.Background.Actions
import WorstCaseEquivalence.Background.PrimeField

/-!
# Components of the group ring, and the equations that two subspaces impose

Matrices are paired by `tr (X Y)`.
-/

noncomputable section
namespace WorstCaseEquivalence
open Equiv Matrix

variable {n : ℕ} {F : Type} [Field F] (G : Subgroup (Perm (Fin n)))

/-- `z` is in the center of the algebra that `G` spans. -/
structure IsCentral (z : Square F n) : Prop where
  mem : z ∈ groupAlgebra F G
  comm : ∀ g ∈ G, permMatrix F g * z = z * permMatrix F g

/-- `E` is a primitive central idempotent of that algebra: the projection onto one of its components. -/
structure IsComponent (E : Square F n) : Prop extends IsCentral G E where
  idem : E * E = E
  ne_zero : E ≠ 0
  primitive : ∀ E', IsCentral G E' → E' * E' = E' → E * E' = E' → E' = 0 ∨ E' = E

/-- The component itself, which is spanned by the matrices `E g`. The paper calls it `𝓜`. -/
def component (E : Square F n) : Submodule F (Square F n) := (groupAlgebra F G).toSubmodule.map (LinearMap.mulLeft F E)

/-- `D` is the image of a projection that is a combination of elements of `G`. So it meets isomorphic irreducible summands of `Fⁿ`
in corresponding subspaces, and it plays the part of the paper's subspace of an irreducible module. -/
def IsSummand (D : LinearCode F (Fin n)) : Prop :=
  ∃ P ∈ groupAlgebra F G, P * P = P ∧ LinearMap.range P.mulVecLin = D

/-- The linear equations `tr (X Y) = 0` that hold if `X` maps `D₁` into `D₂`. -/
def equations (D₁ D₂ : LinearCode F (Fin n)) : Submodule F (Square F n) where
  carrier := {Y | Y ∈ groupAlgebra F G ∧ (∀ x, Y *ᵥ x ∈ D₁) ∧ ∀ x ∈ D₂, Y *ᵥ x = 0}
  zero_mem' := by simp
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun x => by rw [add_mulVec]; exact add_mem (h.2.1 x) (h'.2.1 x),
    fun x hx => by rw [add_mulVec, h.2.2 x hx, h'.2.2 x hx, add_zero]⟩
  smul_mem' c _ h := ⟨Subalgebra.smul_mem _ h.1 c, fun x => by rw [smul_mulVec]; exact Submodule.smul_mem _ c (h.2.1 x),
    fun x hx => by rw [smul_mulVec, h.2.2 x hx, smul_zero]⟩

variable (q : ℕ) [Fact q.Prime]

/-- A rational matrix modulo `q`. Its denominators are meant to be prime to `q`. -/
def reduce (X : Square ℚ n) : Square (𝔽 q) n := X.map Rat.cast

variable {q}

/-- `D` imposes so many equations on the component `E` that the lattice `L(D, D)` has index above `n¹⁷` per dimension. -/
def Constrains (D : LinearCode (𝔽 q) (Fin n)) (E : Square ℚ n) : Prop :=
  (n ^ 17) ^ Module.finrank ℚ (component G E) <
    q ^ Module.finrank (𝔽 q) ((equations G D D).map (LinearMap.mulLeft (𝔽 q) (reduce q E)))

open Complexity in
theorem ptime_reduce {α : Type} {e : α → Tree} {n q : α → ℕ} [∀ a, Fact (q a).Prime] {X : ∀ a, Square ℚ (n a)} (hn : PTime e n)
    (hq : BTime e q) (hX : PTime e X) : PTime e fun a => reduce (q a) (X a) :=
  have entry : BTime (ext (ext e fun a => Fin (n a)) fun p => Fin (n p.1)) fun p => X p.1.1 p.1.2 p.2 := hX.rows.unlam.unlam
  PTime.lam (f := fun a i j => reduce (q a) (X a) i j) (.fin hn) <| .lam (.fin hn.weaken) <|
    (PTime.divField (pfield_primeField hq.weaken.weaken) (ptime_intCast_primeField hq.weaken.weaken entry.ratNum)
      (BTime.natCastZMod hq.weaken.weaken entry.ratDen)).congr fun _ => Rat.cast_def _

end WorstCaseEquivalence
