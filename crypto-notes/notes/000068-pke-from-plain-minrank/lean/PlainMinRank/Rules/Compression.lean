import PlainMinRank.Rules.Pads
import PlainMinRank.Definitions.Primitives
import Shared.LinearAlgebra.Rank
import Shared.LinearAlgebra.Blocks

/-!
# Operations that preserve compression families (Sections 6.3 and 15.1)

Inner dimensions add up under sums. They do not grow under multiplication by fixed matrices, or under linear combinations of the
members. Under Kronecker products they grow in proportion to the matrices.
-/

noncomputable section
namespace PlainMinRank
open Complexity Matrix
open scoped Kronecker

variable {ι J J' F p p' m m' A W : Type} {a a' w w' : ℕ} {E E' : J → Matrix p m F2}

/-- The inner indices may be any small enough finite types. -/
theorem mem_compression [Fintype A] [Fintype W] (L : Matrix p A F2) (R : J → Matrix A m F2) (Y : J → Matrix p W F2)
    (X : Matrix W m F2) (ha : Fintype.card A ≤ a) (hw : Fintype.card W ≤ w) (h : ∀ j, E j = L * R j + Y j * X) :
    E ∈ compression a w := by
  obtain ⟨L₁, L₂, rfl⟩ := rank_le_iff_exists_mul.1 (L.rank_le_card_width.trans ha)
  obtain ⟨X₁, X₂, hX⟩ := rank_le_iff_exists_mul.1 (Xᵀ.rank_le_card_width.trans hw)
  refine ⟨L₁, fun j => L₂ * R j, fun j => Y j * X₂ᵀ, X₁ᵀ, fun j => ?_⟩
  rw [h, Matrix.mul_assoc, Matrix.mul_assoc, ← transpose_mul, ← hX, transpose_transpose]

theorem compression_mono (ha : a ≤ a') (hw : w ≤ w') : (compression a w : Set (J → Matrix p m F2)) ⊆ compression a' w' :=
  fun _ ⟨L, R, Y, X, h⟩ => mem_compression L R Y X (by simpa using ha) (by simpa using hw) h

theorem zero_mem_compression : (0 : J → Matrix p m F2) ∈ compression a w := ⟨0, 0, 0, 0, by simp⟩

theorem left_mem_compression [Fintype A] (L : Matrix p A F2) (R : J → Matrix A m F2) (ha : Fintype.card A ≤ a) :
    (fun j => L * R j) ∈ compression a w := mem_compression (W := Fin w) L R 0 0 ha (by simp) (by simp)

theorem right_mem_compression [Fintype W] (Y : J → Matrix p W F2) (X : Matrix W m F2) (hw : Fintype.card W ≤ w) :
    (fun j => Y j * X) ∈ compression a w := mem_compression (A := Fin a) 0 0 Y X (by simp) hw (by simp)

theorem add_mem_compression (h : E ∈ compression a w) (h' : E' ∈ compression a' w') :
    E + E' ∈ compression (a + a') (w + w') := by
  obtain ⟨L, R, Y, X, h⟩ := h
  obtain ⟨L', R', Y', X', h'⟩ := h'
  refine mem_compression (L.fromCols L') (fun j => (R j).fromRows (R' j)) (fun j => (Y j).fromCols (Y' j)) (X.fromRows X')
    (by simp) (by simp) fun j => ?_
  rw [fromCols_mul_fromRows, fromCols_mul_fromRows, Pi.add_apply, h, h', add_add_add_comm]

theorem sum_mem_compression (s : Finset ι) {E : ι → J → Matrix p m F2} (h : ∀ i ∈ s, E i ∈ compression a w) :
    ∑ i ∈ s, E i ∈ compression (s.card * a) (s.card * w) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero_mem_compression
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.succ_mul, add_comm (E i)]
    exact add_mem_compression (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) (h i (Finset.mem_insert_self i s))

theorem transpose_mem_compression (h : E ∈ compression a w) : (fun j => (E j)ᵀ) ∈ compression w a := by
  obtain ⟨L, R, Y, X, h⟩ := h
  exact ⟨Xᵀ, fun j => (Y j)ᵀ, fun j => (R j)ᵀ, Lᵀ, fun j => by simp only [h, transpose_add, transpose_mul, add_comm]⟩

theorem mul_mul_mem_compression [Fintype p] [Fintype m] (h : E ∈ compression a w) (P : Matrix p' p F2) (Q : Matrix m m' F2) :
    (fun j => P * E j * Q) ∈ compression a w := by
  obtain ⟨L, R, Y, X, h⟩ := h
  exact ⟨P * L, fun j => R j * Q, fun j => P * Y j, X * Q, fun j => by
    simp only [h, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]⟩

/-- Deleting, repeating or renaming members, rows and columns. -/
theorem submatrix_mem_compression (h : E ∈ compression a w) (member : J' → J) (row : p' → p) (column : m' → m) :
    (fun j => (E (member j)).submatrix row column) ∈ compression a w := by
  obtain ⟨L, R, Y, X, h⟩ := h
  exact ⟨L.submatrix row id, fun j => (R (member j)).submatrix id column, fun j => (Y (member j)).submatrix row id,
    X.submatrix id column, fun j => by simp only [h]; rfl⟩

/-- The map `T ↦ (∑ f, T f ⊗ B f j)ⱼ`, which expresses a family of large matrices by a family of small ones. -/
def kroneckerFamily [Fintype F] (B : F → J → Matrix p' m' F2) : (F → Matrix p m F2) →+ (J → Matrix (p × p') (m × m') F2) :=
  .mk' (fun T j => ∑ f, T f ⊗ₖ B f j) fun _ _ => funext fun _ => by
    simp only [Pi.add_apply, add_kronecker, Finset.sum_add_distrib]

theorem kroneckerFamily_apply [Fintype F] (B : F → J → Matrix p' m' F2) (T : F → Matrix p m F2) (j : J) :
    kroneckerFamily B T j = ∑ f, T f ⊗ₖ B f j := rfl

theorem kroneckerFamily_add [Fintype F] (B B' : F → J → Matrix p' m' F2) :
    kroneckerFamily (p := p) (m := m) (B + B') = kroneckerFamily B + kroneckerFamily B' :=
  AddMonoidHom.ext fun _ => funext fun _ => by
    simp only [kroneckerFamily_apply, AddMonoidHom.add_apply, Pi.add_apply, kronecker_add, Finset.sum_add_distrib]

theorem kroneckerFamily_mem_compression [Fintype F] [Fintype p'] [Fintype m'] {T : F → Matrix p m F2} (h : T ∈ compression a w)
    (B : F → J → Matrix p' m' F2) : kroneckerFamily B T ∈ compression (a * Fintype.card p') (w * Fintype.card m') := by
  classical
  obtain ⟨L, R, Y, X, h⟩ := h
  refine mem_compression (L ⊗ₖ (1 : Matrix p' p' F2)) (kroneckerFamily B R) (kroneckerFamily B Y) (X ⊗ₖ (1 : Matrix m' m' F2))
    (by simp) (by simp) fun j => ?_
  simp only [kroneckerFamily_apply, h, add_kronecker, Finset.sum_add_distrib, Matrix.mul_sum, Matrix.sum_mul,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-! ## Compression families and rank -/

theorem rank_le_of_mem_compression [Fintype m] (h : E ∈ compression a w) (j : J) : (E j).rank ≤ a + w := by
  obtain ⟨L, R, Y, X, h⟩ := h
  exact h j ▸ (rank_add_le _ _).trans
    (add_le_add (rank_le_iff_exists_mul.2 ⟨_, _, rfl⟩) (rank_le_iff_exists_mul.2 ⟨_, _, rfl⟩))

/-- Unrelated matrices of low rank share the sum of their column spaces. -/
theorem mem_compression_of_rank_le [Fintype J] [Fintype m] {r : ℕ} (h : ∀ j, (E j).rank ≤ r) (ha : Fintype.card J * r ≤ a) :
    E ∈ compression a w := by
  classical
  choose L R h using fun j => rank_le_iff_exists_mul.1 (h j)
  have := sum_mem_compression (a := r) (w := 0) Finset.univ fun i _ =>
    left_mem_compression (L i) (fun j => if i = j then R i else 0) (by simp)
  refine Set.mem_of_eq_of_mem (funext fun j => ?_) (compression_mono ha (Nat.zero_le w) this)
  rw [Finset.sum_apply, Finset.sum_eq_single j (fun i _ ne => by simp [ne]) (by simp), ite_eq_left rfl, h]

/-! ## The bilinear maps that form the noise -/

/-- Matrix multiplication. -/
def matrixProduct (A : Type) [Fintype A] : Matrix p A F2 →+ Matrix A m F2 →+ Matrix p m F2 :=
  .mk' addMonoidHomMulLeft fun L L' => AddMonoidHom.ext (Matrix.add_mul L L')

@[simp] theorem matrixProduct_apply [Fintype A] (L : Matrix p A F2) (R : Matrix A m F2) : matrixProduct A L R = L * R := rfl

/-- A compression family, as a bilinear function of its left factors `(L, Y)` and its right factors `(R, X)`. -/
def compressionProduct (a w : ℕ) : Matrix p (Fin a) F2 × (J → Matrix p (Fin w) F2) →+
    (J → Matrix (Fin a) m F2) × Matrix (Fin w) m F2 →+ (J → Matrix p m F2) :=
  .mk' (fun x => .mk' (fun y j => x.1 * y.1 j + x.2 j * y.2) fun _ _ => funext fun _ => by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.mul_add]; abel) fun x x' =>
    AddMonoidHom.ext fun y => funext fun j =>
      show (x.1 + x'.1) * y.1 j + (x.2 j + x'.2 j) * y.2 = x.1 * y.1 j + x.2 j * y.2 + (x'.1 * y.1 j + x'.2 j * y.2) by
        rw [Matrix.add_mul, Matrix.add_mul, add_add_add_comm]

@[simp] theorem compressionProduct_apply (x y) (j : J) :
    compressionProduct (p := p) (m := m) a w x y j = x.1 * y.1 j + x.2 j * y.2 := rfl

theorem mem_compression_iff : E ∈ compression a w ↔ ∃ x y, E = compressionProduct a w x y :=
  ⟨fun ⟨L, R, Y, X, h⟩ => ⟨(L, Y), (R, X), funext h⟩, fun ⟨x, y, h⟩ => ⟨x.1, y.1, x.2, y.2, congrFun h⟩⟩

theorem products_compressionProduct (w : ℕ) :
    products (compressionProduct (J := J) (p := p) (m := m) 1 1) w = compression w w := by
  ext E
  constructor
  · rintro ⟨x, y, rfl⟩
    simpa using sum_mem_compression Finset.univ fun i _ => mem_compression_iff.2 ⟨x i, y i, rfl⟩
  · rintro ⟨L, R, Y, X, h⟩
    refine ⟨fun i => (.of fun x _ => L x i, fun j => .of fun x _ => Y j x i),
      fun i => (fun j => .of fun _ y => R j i y, .of fun _ y => X i y), ?_⟩
    ext j x y
    simp [h, Finset.sum_apply, Matrix.sum_apply, Matrix.mul_apply, Finset.sum_add_distrib]

end PlainMinRank
