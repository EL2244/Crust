import QuantumEntropy.Matrices

/-!
# Coordinates on many systems

The systems are the elements of `α`, and `d a` is the basis of the system `a`. Every vector and every operator of the proof lives
on the whole space, whose basis is `Config d`. To compute with one, we choose functions `f` and `g` that read off the two sides
of a cut, which turns a vector into a matrix. Two such functions can be paired, so the same coordinates serve for several cuts.
-/

noncomputable section
namespace QuantumEntropy
open Shared.Quantum Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {d : α → Type} [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)] [∀ a, Nonempty (d a)]

/-- Among the systems `(a, false)` and their duplicates `(a, true)`: the systems in `S` and the duplicates of those in `T`. -/
def sides (S T : Finset α) : Finset (α × Bool) := univ.filter fun p => p.2 = false ∧ p.1 ∈ S ∨ p.2 = true ∧ p.1 ∈ T

theorem mem_sides {S T : Finset α} {p : α × Bool} : p ∈ sides S T ↔ p.2 = false ∧ p.1 ∈ S ∨ p.2 = true ∧ p.1 ∈ T := by
  simp [sides]

open Lean.Parser.Tactic in
/-- Proves an inclusion, equation or disjointness between finite sets, element by element. -/
syntax "sets" (" [" grindParam,* "]")? : tactic

macro_rules
  | `(tactic| sets) => `(tactic| sets [])
  | `(tactic| sets [$facts,*]) => `(tactic| (
    with_reducible first | refine Finset.ext fun a => ?_ | refine disjoint_left.2 fun a => ?_ | skip
    grind (splits := 40) only [= disjoint_left, = subset_iff, = mem_union, = mem_inter, = mem_sdiff, = mem_compl, = mem_insert,
      = mem_singleton, = mem_image, = mem_biUnion, = mem_sides, ← mem_univ, ← notMem_empty, $facts,*]))

/-- A basis vector of all the systems. -/
abbrev Config (d : α → Type) : Type := ∀ a, d a

/-- A basis vector of the systems in `J`, such as `J.restrict x`. -/
abbrev ConfigOn (d : α → Type) (J : Finset α) : Type := ∀ a : J, d a

variable {A B A' B' : Type} {f : Config d → A} {g : Config d → B} {f' : Config d → A'} {g' : Config d → B'} {J X Y : Finset α}

/-! ## Reading a set of systems -/

/-- The values of `f` label the basis vectors of the systems in `J`. -/
structure Reads (f : Config d → A) (J : Finset α) : Prop where
  eq_iff : ∀ x y, f x = f y ↔ ∀ a ∈ J, x a = y a
  surjective : f.Surjective

theorem reads_restrict (J : Finset α) : Reads (J.restrict (π := d)) J where
  eq_iff x y := by simp [funext_iff]
  surjective p := ⟨fun a => if h : a ∈ J then p ⟨a, h⟩ else Classical.arbitrary _, funext fun a => dite_eq_left a.2⟩

theorem exists_reads (d : α → Type) [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)] [∀ a, Nonempty (d a)] (J : Finset α) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (f : Config d → A), Reads f J :=
  ⟨_, inferInstance, inferInstance, _, reads_restrict J⟩

theorem Reads.pair (hf : Reads f X) (hg : Reads g Y) (h : Disjoint X Y := by sets) :
    Reads (fun x => (f x, g x)) (X ∪ Y) where
  eq_iff := ReadsSystems.pair hf.eq_iff hg.eq_iff
  surjective := by
    rintro ⟨a, b⟩
    obtain ⟨x, rfl⟩ := hf.surjective a
    obtain ⟨y, rfl⟩ := hg.surjective b
    exact ⟨fun a => if a ∈ X then x a else y a, Prod.ext ((hf.eq_iff _ _).2 fun a ha => ite_eq_left ha)
      ((hg.eq_iff _ _).2 fun a ha => ite_eq_right (disjoint_right.1 h ha))⟩

theorem Reads.congr (hf : Reads f X) (h : X = Y) : Reads f Y := h ▸ hf

/-- Coordinates are unique up to relabelling. -/
theorem Reads.exists_equiv (hf : Reads f J) (hf' : Reads f' J) : ∃ e : A ≃ A', f' = fun x => e (f x) := by
  have same (x y) : f x = f y ↔ f' x = f' y := (hf.eq_iff x y).trans (hf'.eq_iff x y).symm
  choose s hs using hf.surjective
  choose s' hs' using hf'.surjective
  exact ⟨⟨fun a => f' (s a), fun a => f (s' a), fun a => ((same _ _).2 (hs' _)).trans (hs a),
    fun a => ((same _ _).1 (hs _)).trans (hs' a)⟩, funext fun x => (same _ _).1 (hs _).symm⟩

/-! ## Cuts -/

/-- `f` and `g` are coordinates for the two sides of the cut around `J`. -/
structure IsCut (J : Finset α) (f : Config d → A) (g : Config d → B) : Prop where
  left : Reads f J
  right : Reads g Jᶜ

theorem isCut (J : Finset α) (hf : Reads f X) (hg : Reads g Y) (hX : X = J := by sets) (hY : Y = Jᶜ := by sets) : IsCut J f g :=
  ⟨hf.congr hX, hg.congr hY⟩

theorem isCut_restrict (d : α → Type) [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)] [∀ a, Nonempty (d a)] (J : Finset α) :
    IsCut J (J.restrict (π := d)) Jᶜ.restrict := ⟨reads_restrict _, reads_restrict _⟩

/-- The vector whose matrix of coefficients is `M`. -/
def ofMatrix (f : Config d → A) (g : Config d → B) (M : Matrix A B ℂ) : Ket (Config d) := fun x => M (f x) (g x)

/-- The operator whose matrix in the coordinates `f`, `g` is `N`. -/
def ofBlocks (f : Config d → A) (g : Config d → B) (N : Op (A × B)) : Op (Config d) :=
  N.submatrix (fun x => (f x, g x)) fun x => (f x, g x)

/-- `ofMatrix` in the coordinates of a given cut. -/
abbrev IsCut.vector (_ : IsCut J f g) (M : Matrix A B ℂ) : Ket (Config d) := ofMatrix f g M

namespace IsCut
variable (h : IsCut J f g)
include h

theorem symm : IsCut Jᶜ g f := ⟨h.right, h.left.congr (compl_compl J).symm⟩

def equiv : Config d ≃ A × B :=
  have both := h.left.pair h.right disjoint_compl_right
  .ofBijective (fun x => (f x, g x)) ⟨fun x y e => funext fun a => (both.eq_iff x y).1 e a (by simp), both.surjective⟩

theorem left_symm (p : A × B) : f (h.equiv.symm p) = p.1 := congrArg Prod.fst (h.equiv.apply_symm_apply p)

theorem right_symm (p : A × B) : g (h.equiv.symm p) = p.2 := congrArg Prod.snd (h.equiv.apply_symm_apply p)

theorem nonempty : Nonempty A := ⟨f fun _ => Classical.arbitrary _⟩

/-- A vector, written as a matrix. -/
def matrix (φ : Ket (Config d)) : Matrix A B ℂ := of fun a b => φ (h.equiv.symm (a, b))

theorem ofMatrix_matrix (φ : Ket (Config d)) : ofMatrix f g (h.matrix φ) = φ :=
  funext fun x => congrArg φ (h.equiv.symm_apply_apply x)

theorem exists_matrix (φ : Ket (Config d)) : ∃ M, φ = ofMatrix f g M := ⟨_, (h.ofMatrix_matrix φ).symm⟩

/-- An operator, written as a matrix of blocks. -/
def blocks (F : Op (Config d)) : Op (A × B) := F.submatrix h.equiv.symm h.equiv.symm

theorem exists_blocks (F : Op (Config d)) : ∃ N, F = ofBlocks f g N :=
  ⟨h.blocks F, Matrix.ext fun x y => (congrArg₂ F (h.equiv.symm_apply_apply x) (h.equiv.symm_apply_apply y)).symm⟩

/-- Other coordinates for the same cut permute the rows and the columns. -/
theorem exists_submatrix (h' : IsCut J f' g') (M : Matrix A B ℂ) :
    ∃ (e : A' ≃ A) (e' : B' ≃ B), h'.matrix (ofMatrix f g M) = M.submatrix e e' := by
  obtain ⟨e, rfl⟩ := h'.left.exists_equiv h.left
  obtain ⟨e', rfl⟩ := h'.right.exists_equiv h.right
  exact ⟨e, e', by ext a b; simp only [matrix, ofMatrix, of_apply, submatrix_apply, h'.left_symm, h'.right_symm]⟩

variable [Fintype A] [Fintype B]

theorem sum_eq {R : Type} [AddCommMonoid R] (t : A → B → R) : ∑ x, t (f x) (g x) = ∑ a, ∑ b, t a b :=
  (h.equiv.sum_comp fun p => t p.1 p.2).trans (Fintype.sum_prod_type _)

theorem norm_ofMatrix (M : Matrix A B ℂ) : ‖ofMatrix f g M‖₂ = M.frobeniusNorm := by
  simp only [l2Norm_def, frobeniusNorm_def, ← h.sum_eq, ofMatrix]

theorem ofBlocks_mul (N N' : Op (A × B)) : ofBlocks f g N * ofBlocks f g N' = ofBlocks f g (N * N') :=
  submatrix_mul_equiv N N' _ h.equiv _

theorem opNorm_ofBlocks (N : Op (A × B)) : (ofBlocks f g N).opNorm = N.opNorm := opNorm_submatrix_equiv N h.equiv h.equiv

end IsCut

theorem conjTranspose_ofBlocks (N : Op (A × B)) : (ofBlocks f g N)ᴴ = ofBlocks f g Nᴴ := rfl

end QuantumEntropy
