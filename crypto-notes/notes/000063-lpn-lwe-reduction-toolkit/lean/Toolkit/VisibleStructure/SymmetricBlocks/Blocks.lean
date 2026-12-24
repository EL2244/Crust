import Toolkit.Background
/-! Matrices that consist of two blocks, one above the other, and the uniform pair of symmetric blocks. -/
namespace Toolkit.SymmetricBlocks
noncomputable section
open Classical Law Matrix

/-- An `n × d` matrix. -/
abbrev Mat (R : Type) (n d : ℕ) := Matrix (Fin n) (Fin d) R

/-- Two `n × d` blocks. Row `x` of block `i` has the index `(i, x)`. -/
abbrev Blocks (R : Type) (n d : ℕ) := Matrix (Bool × Fin n) (Fin d) R

variable {R : Type} {n d k : ℕ}

/-- One of the blocks. The paper's `A₁` is `block A false`, and `A₂` is `block A true`. -/
def block (A : Blocks R n d) (i : Bool) : Mat R n d := of fun x y => A (i, x) y

/-- The matrix with the given blocks. -/
def ofBlocks (A : Bool → Mat R n d) : Blocks R n d := of fun row y => A row.1 row.2 y

/-- Transpose each of the two blocks. -/
def flipBlocks (A : Blocks R n d) : Blocks R d n := ofBlocks fun i => (block A i)ᵀ

@[simp] theorem block_ofBlocks (A : Bool → Mat R n d) (i : Bool) : block (ofBlocks A) i = A i := rfl

theorem ext_blocks {A A' : Blocks R n d} (h : ∀ i, block A i = block A' i) : A = A' :=
  Matrix.ext fun row y => congrFun (congrFun (h row.1) row.2) y

/-- Both blocks are symmetric. -/
def BothSymmetric (S : Blocks R n n) : Prop := ∀ i, (block S i)ᵀ = block S i

/-- Copy the entries above the diagonal of each block to the places below it. -/
def mirror (U : Blocks R n n) : Blocks R n n := of fun row y => if row.2 ≤ y then U row y else U (row.1, y) row.2

theorem bothSymmetric_mirror (U : Blocks R n n) : BothSymmetric (mirror U) := fun i => by
  ext x y
  simp only [transpose_apply, block, mirror, of_apply]
  rcases lt_trichotomy x y with h | rfl | h
  · rw [ite_eq_right h.not_ge, ite_eq_left h.le]
  · rfl
  · rw [ite_eq_left h.le, ite_eq_right h.not_ge]

theorem BothSymmetric.mirror_eq {S : Blocks R n n} (h : BothSymmetric S) : mirror S = S := by
  ext ⟨i, x⟩ y
  exact ite_eq_left_iff.2 fun _ => congrFun (congrFun (h i) x) y

variable [CommRing R]

@[simp] theorem block_add (A A' : Blocks R n d) (i : Bool) : block (A + A') i = block A i + block A' i := rfl

@[simp] theorem block_mul (A : Blocks R n d) (X : Mat R d k) (i : Bool) : block (A * X) i = block A i * X := rfl

theorem mirror_add (U V : Blocks R n n) : mirror (U + V) = mirror U + mirror V := by
  ext row y
  simp only [mirror, of_apply, Matrix.add_apply]
  split <;> rfl

/-! ## Two uniform symmetric blocks -/

variable [Finite R]

variable (R n) in
/-- Two uniform symmetric blocks: the entries on and above the diagonals are uniform and independent. -/
def symmetricPair : Law (Blocks R n n) := (unif _).map mirror

theorem ex_symmetricPair_congr {F G : Blocks R n n → ℝ} (h : ∀ S, BothSymmetric S → F S = G S) :
    (symmetricPair R n).ex F = (symmetricPair R n).ex G := by
  simp only [symmetricPair, ex_map]
  exact ex_congr _ fun U => h _ (bothSymmetric_mirror U)

/-- They are a one-time pad for symmetric blocks. -/
theorem BothSymmetric.ex_add {D : Blocks R n n} (h : BothSymmetric D) (F : Blocks R n n → ℝ) :
    ((symmetricPair R n).ex fun S => F (S + D)) = (symmetricPair R n).ex F := by
  simp only [symmetricPair, ex_map]
  rw [← ex_unif_add_right D fun U => F (mirror U)]
  simp only [mirror_add, h.mirror_eq]

/-! ## Programs -/

variable (B : Operations) (R n d)

omit [CommRing R] [Finite R] in
theorem block_program (i : Bool) : Computes B (fun A : Blocks R n d => block A i) (n * (d + 1)) :=
  (Computes.matrix (c := 0) fun x y => Computes.id.entry (i := (i, x)) (j := y)).le (by cost)

omit [CommRing R] [Finite R] in
theorem ofBlocks_program : Computes B (ofBlocks : (Bool → Mat R n d) → _) (2 * n * (d + 1)) := by
  unfold ofBlocks; wire; cost

theorem symmetricPair_program [Arith B R] : Draws B (symmetricPair R n) (8 * n ^ 2 + 4 * n) := by
  unfold symmetricPair mirror; wire; simp only [max_self]; cost

end
end Toolkit.SymmetricBlocks
