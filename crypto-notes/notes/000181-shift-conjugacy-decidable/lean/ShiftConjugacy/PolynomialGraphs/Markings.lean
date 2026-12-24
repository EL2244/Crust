import ShiftConjugacy.PolynomialGraphs.IsolatedVertices
import Shared.LinearAlgebra.Blocks
/-!
The dimension module D(N) consists of the polynomial row vectors, modulo the rows of N. To know which isomorphism a
sequence of moves induces, we mark generators at the start and see where they go. So a *marking* of N is a list of
elements of D(N), written as the rows of a matrix `m`. (In Section 5.3 of the paper it is an isomorphism with a fixed
module, and these rows are the images of that module's generators.)
-/
namespace ShiftConjugacy
open PowerSeries Matrix
noncomputable section
variable {σ τ ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
variable {N P Q x : SeriesMatrix ι} {m m' m'' n n' : Matrix τ ι Series}

/-- The rows of `m` and of `m'` are the same elements of D(N). -/
def SameModRows (N : SeriesMatrix ι) (m m' : Matrix τ ι Series) : Prop :=
  ∃ Y : Matrix τ ι Series, MatrixIn polys Y ∧ m' = m + Y * N

@[inherit_doc] scoped notation:50 m " ≡ " m' " [ROWS " N "]" => SameModRows N m m'

namespace SameModRows

theorem refl (m : Matrix τ ι Series) : m ≡ m [ROWS N] := ⟨0, .zero, by rw [Matrix.zero_mul, add_zero]⟩

theorem of_eq (h : m = m') : m ≡ m' [ROWS N] := h ▸ refl m

theorem symm : m ≡ m' [ROWS N] → m' ≡ m [ROWS N] :=
  fun ⟨Y, hY, h⟩ => ⟨-Y, hY.neg, by rw [h, Matrix.neg_mul, add_neg_cancel_right]⟩

theorem trans : m ≡ m' [ROWS N] → m' ≡ m'' [ROWS N] → m ≡ m'' [ROWS N] :=
  fun ⟨Y, hY, h⟩ ⟨Y', hY', h'⟩ => ⟨Y + Y', hY.add hY', by rw [h', h, Matrix.add_mul, add_assoc]⟩

theorem add_left (n : Matrix τ ι Series) : m ≡ m' [ROWS N] → n + m ≡ n + m' [ROWS N] :=
  fun ⟨Y, hY, h⟩ => ⟨Y, hY, by rw [h, add_assoc]⟩

theorem mul_left [Fintype τ] {w : Matrix σ τ Series} (h : m ≡ m' [ROWS N]) (hw : MatrixIn polys w) :
    w * m ≡ w * m' [ROWS N] :=
  let ⟨Y, hY, h⟩ := h; ⟨w * Y, hw.mul hY, by rw [h, Matrix.mul_add, Matrix.mul_assoc]⟩

theorem matrixIn (h : m ≡ m' [ROWS N]) (hN : MatrixIn polys N) (hm : MatrixIn polys m) : MatrixIn polys m' :=
  let ⟨_, hY, h⟩ := h; h ▸ hm.add (hY.mul hN)

/-- If NR = LM, then v ↦ vR is a homomorphism D(N) → D(M). -/
theorem map {M : SeriesMatrix κ} {R L : Matrix ι κ Series} (h : m ≡ m' [ROWS N]) (hL : MatrixIn polys L)
    (e : N * R = L * M) : m * R ≡ m' * R [ROWS M] :=
  let ⟨Y, hY, h⟩ := h; ⟨Y * L, hY.mul hL, by rw [h, Matrix.add_mul, Matrix.mul_assoc, e, Matrix.mul_assoc]⟩

/-- The pair (P, Q) induces v ↦ vQ. -/
theorem words (h : m ≡ m' [ROWS N]) (hP : Word polys P) (Q : SeriesMatrix ι) : m * Q ≡ m' * Q [ROWS P * N * Q] :=
  h.map hP.inv.matrixIn (by rw [← mul_assoc, ← mul_assoc, hP.inv_mul, one_mul])

end SameModRows

theorem sameModRows_word_mul (hP : Word polys P) : m ≡ m' [ROWS P * N] ↔ m ≡ m' [ROWS N] :=
  ⟨fun h => by simpa only [Matrix.mul_one] using h.map (R := 1) hP.matrixIn (mul_one _),
    fun h => by simpa only [Matrix.mul_one] using h.words hP 1⟩

theorem WordWith.mul_inv_cancel_right {p : Series → Prop} (hQ : WordWith p Q) (m : Matrix τ ι Series) :
    m * Q * Q⁻¹ = m := by
  rw [Matrix.mul_assoc, hQ.mul_inv, Matrix.mul_one]

theorem WordWith.inv_mul_cancel_right {p : Series → Prop} (hQ : WordWith p Q) (m : Matrix τ ι Series) :
    m * Q⁻¹ * Q = m := by
  rw [Matrix.mul_assoc, hQ.inv_mul, Matrix.mul_one]

theorem Separated.mul_self (h : Separated x) : x * x = 0 :=
  let ⟨_, hs⟩ := h
  Matrix.ext fun i j => Finset.sum_eq_zero fun k _ =>
    by_contra fun h => (hs i k (left_ne_zero_of_mul h)).2 (hs k j (right_ne_zero_of_mul h)).1

/-! ## Isolated vertices -/

/-- The same elements, after isolated vertices are added. -/
def padCols (e : ι ↪ κ) (m : Matrix τ ι Series) : Matrix τ κ Series := m * (inclusion e)ᵀ

section
variable (e : ι ↪ κ) (m)

theorem padCols_row (s : τ) : padCols e m s = padVec e (m s) := vecMul_transpose (inclusion e) (m s)

theorem padCols_eq {n : Matrix τ κ Series} (h : ∀ s i, n s (e i) = m s i) (h' : ∀ s k, (∀ i, e i ≠ k) → n s k = 0) :
    padCols e m = n := by
  refine Matrix.ext fun s k => ?_
  rw [padCols_row]
  rcases in_or_out e k with ⟨i, rfl⟩ | hk
  · rw [padVec_apply, h]
  · rw [padVec_out e _ hk, h' s k hk]

theorem padCols_equiv (e : ι ≃ κ) : padCols e.toEmbedding m = m.submatrix id e.symm :=
  padCols_eq _ _ (by simp) fun _ k h => absurd (by simp) (h (e.symm k))

@[simp] theorem padCols_refl : padCols (.refl ι) m = m := padCols_equiv m (.refl ι)

theorem padCols_inl : padCols (.inl : ι ↪ ι ⊕ κ) m = fromCols m 0 :=
  padCols_eq _ _ (fun _ _ => rfl) (by rintro s (k | k) h; exacts [absurd rfl (h k), rfl])

theorem padCols_inr : padCols (.inr : ι ↪ κ ⊕ ι) m = fromCols 0 m :=
  padCols_eq _ _ (fun _ _ => rfl) (by rintro s (k | k) h; exacts [rfl, absurd rfl (h k)])

theorem padCols_padCols (f : κ ↪ μ) : padCols f (padCols e m) = padCols (e.trans f) m := by
  simp only [padCols, inclusion_trans, transpose_mul, Matrix.mul_assoc]

theorem mul_padCols [Fintype τ] (w : Matrix σ τ Series) : w * padCols e m = padCols e (w * m) :=
  (Matrix.mul_assoc ..).symm

@[simp] theorem padCols_mul_inclusion : padCols e m * inclusion e = m := by
  rw [padCols, Matrix.mul_assoc, inclusion_cancel, Matrix.mul_one]

theorem inclusion_mul_pad (N : SeriesMatrix ι) : (inclusion e)ᵀ * pad e N = N * (inclusion e)ᵀ := by
  simpa only [transpose_mul, pad_transpose, transpose_transpose] using congrArg transpose (pad_mul_inclusion e Nᵀ)

theorem padCols_mul_pad (Q : SeriesMatrix ι) : padCols e m * pad e Q = padCols e (m * Q) := by
  simp only [padCols, Matrix.mul_assoc, inclusion_mul_pad]

end

theorem MatrixIn.padCols (h : MatrixIn polys m) (e : ι ↪ κ) : MatrixIn polys (padCols e m) :=
  h.mul (matrixIn_inclusion e).transpose

theorem SameModRows.pad (h : m ≡ m' [ROWS N]) (e : ι ↪ κ) : padCols e m ≡ padCols e m' [ROWS ShiftConjugacy.pad e N] :=
  h.map (matrixIn_inclusion e).transpose (inclusion_mul_pad e N).symm

/-- The generator of an isolated vertex is 0. -/
theorem sameModRows_padCols (e : ι ↪ κ) {m : Matrix τ κ Series} (hm : MatrixIn polys m) :
    padCols e (m * inclusion e) ≡ m [ROWS pad e N] := by
  refine ⟨m - padCols e (m * inclusion e), hm.sub ((hm.mul (matrixIn_inclusion e)).padCols e), ?_⟩
  rw [pad, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.sub_mul _ _ (inclusion e),
    padCols_mul_inclusion, sub_self, Matrix.zero_mul, Matrix.zero_mul, add_zero, Matrix.mul_one, add_sub_cancel]

end
end ShiftConjugacy
