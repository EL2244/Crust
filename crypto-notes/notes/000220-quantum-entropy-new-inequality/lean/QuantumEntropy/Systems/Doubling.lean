import QuantumEntropy.Systems.Norms

/-!
# Reading an operator as a vector

Each system `a` becomes two: `(a, false)` holds the row index of the operator, and its duplicate `(a, true)` the column index.
-/

noncomputable section
namespace QuantumEntropy
open Shared.Quantum Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {d : α → Type} [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)] [∀ a, Nonempty (d a)]
variable {A B : Type} {f : Config d → A} {g : Config d → B} {S T J : Finset α}

abbrev Double (d : α → Type) (p : α × Bool) : Type := d p.1

/-- The first or the second half of a basis vector of the doubled systems. -/
def half (side : Bool) (z : Config (Double d)) : Config d := fun a => z (a, side)

def halves : Config (Double d) ≃ Config d × Config d where
  toFun z := (half false z, half true z)
  invFun x p := bif p.2 then x.2 p.1 else x.1 p.1
  left_inv z := by ext ⟨a, _ | _⟩ <;> rfl
  right_inv _ := rfl

theorem compl_sides : (sides S T)ᶜ = sides Sᶜ Tᶜ := by sets

/-- The vectorization of an operator: `Matrix.vec` of its transpose, as a vector of the doubled systems. -/
def vec (F : Op (Config d)) : Ket (Config (Double d)) := fun z => F (half false z) (half true z)

/-- The operator C ⊗ conj C. -/
def withMirror (C : Op (Config d)) : Op (Config (Double d)) :=
  of fun z w => C (half false z) (half false w) * star (C (half true z) (half true w))

theorem withMirror_mulVec (C F : Op (Config d)) : withMirror C *ᵥ vec F = vec (C * F * Cᴴ) := by
  ext z
  refine (halves.sum_comp fun p => C (half false z) p.1 * star (C (half true z) p.2) * F p.1 p.2).trans ?_
  rw [Matrix.mul_assoc]
  simp only [vec, Matrix.mul_apply, Finset.mul_sum, Fintype.sum_prod_type, conjTranspose_apply]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem reads_id : Reads (fun x : Config d => x) univ := ⟨by simp [funext_iff], Function.surjective_id⟩

theorem Reads.first (hf : Reads f S) : Reads (fun z => f (half false z)) (sides S ∅) :=
  ⟨fun x y => by simp [hf.eq_iff, mem_sides, half], fun a => let ⟨x, hx⟩ := hf.surjective a; ⟨fun p => x p.1, hx⟩⟩

theorem Reads.second (hf : Reads f S) : Reads (fun z => f (half true z)) (sides ∅ S) :=
  ⟨fun x y => by simp [hf.eq_iff, mem_sides, half], fun a => let ⟨x, hx⟩ := hf.surjective a; ⟨fun p => x p.1, hx⟩⟩

theorem Reads.both (hf : Reads f S) : Reads (fun z => (f (half false z), f (half true z))) (sides S S) :=
  (hf.first.pair hf.second).congr (by sets)

theorem IsCut.both (h : IsCut S f g) :
    IsCut (sides S S) (fun z => (f (half false z), f (half true z))) fun z => (g (half false z), g (half true z)) :=
  isCut _ h.left.both h.right.both

/-- For a Hermitian operator, the two halves are mirror images. -/
theorem schmidt_vec_mirror {F : Op (Config d)} (hF : F.IsHermitian) :
    maxSchmidt (vec F) (sides ∅ J) = maxSchmidt (vec F) (sides J ∅) ∧
      sumSchmidt (vec F) (sides ∅ J) = sumSchmidt (vec F) (sides J ∅) := by
  have h := isCut_restrict d J
  have first := isCut (sides J ∅) h.left.first (h.right.first.pair reads_id.second)
  have second := isCut (sides ∅ J) h.left.second (h.right.second.pair reads_id.first)
  obtain ⟨M, eq⟩ := first.exists_matrix (vec F)
  have conj : vec F = ofMatrix (fun z => J.restrict (half true z)) (fun z => (Jᶜ.restrict (half true z), half false z)) Mᴴᵀ :=
    funext fun z => (hF.apply _ _).symm.trans (congrArg star (congrFun eq (halves.symm (half true z, half false z))))
  constructor
  · rw [congrArg (maxSchmidt · (sides ∅ J)) conj, eq, first.maxSchmidt_eq, second.maxSchmidt_eq, opNorm_transpose,
      opNorm_conjTranspose]
  · rw [congrArg (sumSchmidt · (sides ∅ J)) conj, eq, first.sumSchmidt_eq, second.sumSchmidt_eq, traceNorm_transpose,
      traceNorm_conjTranspose]

end QuantumEntropy
