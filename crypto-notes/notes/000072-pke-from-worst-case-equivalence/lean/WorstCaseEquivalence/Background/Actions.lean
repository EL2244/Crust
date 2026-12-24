import WorstCaseEquivalence.Definitions
import WorstCaseEquivalence.Background.PolyTime

/-!
# How permutations act

Words are columns here, and permutations act on the left: `g • C` is the paper's `Cg`.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Equiv Matrix

variable {n : ℕ} {F R : Type} [Field F] [CommRing R]

/-- Every element of `G` fixes `x`. -/
def Fixes {X : Type} [MulAction (Perm (Fin n)) X] (G : Subgroup (Perm (Fin n))) (x : X) : Prop := ∀ g ∈ G, g • x = x

/-! ## On codes -/

instance permuteCode : MulAction (Perm (Fin n)) (LinearCode F (Fin n)) where
  smul g C := C.comap (LinearMap.funLeft F F g)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem mem_smul_code {g : Perm (Fin n)} {C : LinearCode F (Fin n)} {x : Fin n → F} : x ∈ g • C ↔ x ∘ g ∈ C := Iff.rfl

theorem isEquivalence_iff {C C' : LinearCode F (Fin n)} {g : Perm (Fin n)} : IsEquivalence C C' g ↔ g • C = C' :=
  (SetLike.ext_iff (p := g • C) (q := C')).symm

/-! ## On features -/

/-- A table with an entry for each pair of coordinates. The entries can be any data, since all that matters is which are equal. -/
@[ext] structure Feature (n : ℕ) : Type where
  entry : Fin n → Fin n → Tree

instance : Coded (Feature n) := .comap Feature.entry fun _ _ => Feature.ext

instance : MulAction (Perm (Fin n)) (Feature n) where
  smul g x := ⟨fun i j => x.entry (g⁻¹ i) (g⁻¹ j)⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem Feature.smul_eq_iff {g : Perm (Fin n)} {x y : Feature n} : g • x = y ↔ ∀ i j, y.entry (g i) (g j) = x.entry i j := by
  constructor
  · rintro rfl i j
    show x.entry (g⁻¹ (g i)) (g⁻¹ (g j)) = _
    simp
  · refine fun h => Feature.ext (funext₂ fun i j => ?_)
    exact (h (g⁻¹ i) (g⁻¹ j)).symm.trans (by simp)

/-- The feature with the entries `f i j`. -/
def Feature.of {β : Type} [Coded β] (f : Fin n → Fin n → β) : Feature n := ⟨fun i j => enc (f i j)⟩

theorem Feature.smul_of_eq_iff {β : Type} [Coded β] {g : Perm (Fin n)} {f f' : Fin n → Fin n → β} :
    g • Feature.of f = Feature.of f' ↔ ∀ i j, f' (g i) (g j) = f i j := by
  simp only [Feature.smul_eq_iff, Feature.of, enc_injective.eq_iff]

/-! ## As matrices -/

/-- The `n × n` matrices. -/
abbrev Square (R : Type) (n : ℕ) : Type := Matrix (Fin n) (Fin n) R

variable (R) in
/-- The matrix that moves coordinate `j` to the place `g j`. -/
def permMatrix (g : Perm (Fin n)) : Square R n := permMatrixHom g

theorem permMatrix_apply (g : Perm (Fin n)) (i j : Fin n) : permMatrix R g i j = if i = g j then 1 else 0 := by
  simp [permMatrix, symm_apply_eq]

theorem permMatrix_mulVec (g : Perm (Fin n)) (x : Fin n → R) : permMatrix R g *ᵥ x = fun i => x (g⁻¹ i) :=
  Matrix.permMatrix_mulVec g⁻¹

theorem permMatrix_mul_apply (g : Perm (Fin n)) (X : Square R n) (i j : Fin n) : (permMatrix R g * X) i j = X (g⁻¹ i) j :=
  congrFun (permMatrix_mulVec g fun i => X i j) i

theorem mul_permMatrix_apply (g : Perm (Fin n)) (X : Square R n) (i j : Fin n) : (X * permMatrix R g) i j = X i (g j) := by
  simp [Matrix.mul_apply, permMatrix_apply]

@[simp] theorem permMatrix_one : permMatrix R (1 : Perm (Fin n)) = 1 := permMatrixHom.map_one

theorem permMatrix_mul (g h : Perm (Fin n)) : permMatrix R (g * h) = permMatrix R g * permMatrix R h := permMatrixHom.map_mul g h

@[ptime] theorem ptime_permMatrix {α : Type} {e : α → Tree} {n : α → ℕ} {R : α → Type} [∀ a, CommRing (R a)] [∀ a, Coded (R a)]
    {g : ∀ a, Perm (Fin (n a))} (zero : PTime e fun a => (0 : R a)) (one : PTime e fun a => (1 : R a)) (hn : PTime e n)
    (hg : PTime e g) : PTime e fun a => permMatrix (R a) (g a) :=
  PTime.congr (f := fun a => of fun i j => if i = g a j then (1 : R a) else 0) (by polytime)
    fun a => Matrix.ext (permMatrix_apply (g a))

variable (R) in
/-- The linear combinations of the matrices of `G`, which are the image of its group ring. -/
def groupAlgebra (G : Subgroup (Perm (Fin n))) : Subalgebra R (Square R n) :=
  (MonoidAlgebra.lift R (Square R n) G (permMatrixHom.comp G.subtype)).range

/-- `Γ` is a part of `G`, and the matrix of every element of `G` is an integer combination of those of `Γ`. -/
structure Spans (Γ : Finset (Perm (Fin n))) (G : Subgroup (Perm (Fin n))) : Prop where
  subset : ∀ g ∈ Γ, g ∈ G
  combination : ∀ g ∈ G, permMatrix ℤ g ∈ Submodule.span ℤ (permMatrix ℤ '' (Γ : Set (Perm (Fin n))))

end WorstCaseEquivalence
