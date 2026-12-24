import RigidMatrices.Decomposition.Sparse
import RigidMatrices.RankCode.Weights

/-!
# Vandermonde matrices from sparse matrices

The verifier can multiply only by sparse matrices. The paper factors its Fourier matrix by the method of Cooley and
Tukey, which needs a special order. Here the order is `s ^ J`. As in Bluestein's algorithm, a Vandermonde matrix is a
scaled Hankel matrix. A Hankel matrix describes the product of two polynomials, which we compute by evaluation and
interpolation in each of the `J` digits of the exponent. This gives a sum of `2 ^ J` products of `2 J + 3` matrices that
are `s`-sparse.
-/

noncomputable section

namespace RigidMatrices.RankCode

open Finset Matrix Pointwise

variable {L ι : Type} [Field L] [Fintype ι] [DecidableEq ι] {s J d d' : ℕ} {M M' : Matrix ι ι L}

/-- `M` is a product of `d` matrices that are `s`-sparse. -/
def SparseProduct (s d : ℕ) (M : Matrix ι ι L) : Prop := M ∈ {F : Matrix ι ι L | Sparse s F} ^ d

theorem SparseProduct.single (h : Sparse s M) : SparseProduct s 1 M := by simpa [SparseProduct]

theorem SparseProduct.mul (h : SparseProduct s d M) (h' : SparseProduct s d' M') :
    SparseProduct s (d + d') (M * M') := by
  rw [SparseProduct, pow_add]
  exact Set.mul_mem_mul h h'

/-! ## Kronecker products -/

section Kronecker

variable (digits : ι ≃ (Fin J → Fin s))

/-- The matrix that applies `A k` to digit `k` of the index. -/
def digitwise (A : Fin J → Square s L) : Matrix ι ι L := .of fun u v => ∏ k, A k (digits u k) (digits v k)

omit [DecidableEq ι] in
theorem digitwise_mul (A B : Fin J → Square s L) :
    digitwise digits (A * B) = digitwise digits A * digitwise digits B := by
  ext u v
  simp only [digitwise, of_apply, Pi.mul_apply, Matrix.mul_apply, ← prod_mul_distrib]
  rw [prod_univ_sum, Fintype.piFinset_univ, ← digits.sum_comp]

omit [Fintype ι] in
/-- A matrix that acts on a single digit is `s`-sparse. -/
theorem rowSparse_digitwise (A : Fin J → Square s L) (k : Fin J) (one : ∀ l ≠ k, A l = 1) :
    RowSparse s (digitwise digits A) := fun u => by
  refine ⟨univ.image fun a => digits.symm (Function.update (digits u) k a), card_image_le.trans (by simp),
    fun v hv => ?_⟩
  obtain ⟨l, hl, ne⟩ : ∃ l ≠ k, digits u l ≠ digits v l := by
    by_contra! same
    exact hv (mem_image.2 ⟨digits v k, mem_univ _, digits.symm_apply_eq.2 (Function.update_eq_iff.2 ⟨rfl, same⟩)⟩)
  exact prod_eq_zero (mem_univ l) (by rw [one l hl, one_apply_ne ne])

/-- It can be applied one digit at a time. -/
theorem sparseProduct_digitwise (A : Fin J → Square s L) : SparseProduct s J (digitwise digits A) := by
  suffices ∀ I : Finset (Fin J), SparseProduct s #I (digitwise digits fun k => if k ∈ I then A k else 1) by
    simpa using this univ
  intro I
  induction I using Finset.induction_on with
  | empty =>
    refine Set.mem_one.2 (Matrix.ext fun u v => ?_)
    simp [digitwise, Matrix.one_apply, Fintype.prod_boole, ← funext_iff]
  | insert k I hk ih =>
    have one : Sparse s (digitwise digits fun l => if l = k then A k else 1) :=
      ⟨rowSparse_digitwise digits _ k fun l hl => ite_eq_right hl,
        rowSparse_digitwise digits (fun l => (if l = k then A k else 1)ᵀ) k fun l hl => by simp [hl]⟩
    have split : (fun l => if l ∈ insert k I then A l else 1) =
        (fun l => if l ∈ I then A l else 1) * fun l => if l = k then A k else 1 := funext fun l => by
      by_cases h : l = k <;> simp [h, hk]
    rw [card_insert_of_notMem hk, split, digitwise_mul]
    exact ih.mul (.single one)

end Kronecker

/-! ## Hankel and Vandermonde matrices -/

/-- Evaluation at `2 s` points in each digit turns a function of `u + v` into a sum of products. -/
theorem exists_hankel_expansion (x : Bool × Fin s → L) (distinct : Function.Injective x) (h : (Fin J → ℕ) → L) :
    ∃ c : (Fin J → Bool × Fin s) → L, ∀ u v : Fin J → Fin s,
      h (fun k => u k + v k) = ∑ α, (∏ k, x (α k) ^ (u k).val) * c α * ∏ k, x (α k) ^ (v k).val := by
  choose w hw using exists_weights univ x distinct.injOn
  refine ⟨fun α => ∑ m : Fin J → Fin (2 * s), h (fun k => m k) * ∏ k, w (m k) (α k), fun u v => ?_⟩
  have lt (k) : (u k).val + v k < 2 * s := by omega
  calc h (fun k => u k + v k)
    _ = ∑ m : Fin J → Fin (2 * s), h (fun k => m k) * ∏ k, if (u k).val + v k = m k then 1 else 0 := by
      rw [sum_eq_single fun k => ⟨_, lt k⟩]
      · simp
      · intro m _ ne
        obtain ⟨k, hk⟩ := Function.ne_iff.1 ne
        rw [prod_eq_zero (mem_univ k) (ite_eq_right fun e => hk (Fin.ext e.symm)), mul_zero]
      · simp
    _ = ∑ m : Fin J → Fin (2 * s), h (fun k => m k) * ∏ k, ∑ a, w (m k) a * x a ^ ((u k).val + v k) :=
      sum_congr rfl fun m _ => congrArg _ (prod_congr rfl fun k _ => (hw _ _ (by simpa using lt k)).symm)
    _ = _ := by
      simp only [prod_univ_sum, Fintype.piFinset_univ, mul_sum, sum_mul, pow_add, prod_mul_distrib]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Bluestein's chirp `η ^ (u choose 2)`. -/
def chirp (η : L) (u : ℕ) : L := ∏ i ∈ range u, η ^ i

theorem chirp_ne_zero {η : L} (ne : η ≠ 0) (u : ℕ) : chirp η u ≠ 0 := prod_ne_zero_iff.2 fun i _ => pow_ne_zero i ne

/-- Scaled by the chirp, the Vandermonde matrix depends only on `u + v`. -/
theorem chirp_add (η : L) (u v : ℕ) : chirp η (u + v) = chirp η u * (η ^ (u * v) * chirp η v) := by
  simp only [chirp, prod_range_add, pow_add, prod_mul_distrib, prod_const, card_range, pow_mul]

/-- **A scaled Vandermonde matrix is a short sum of short products of sparse matrices.** -/
theorem exists_sparse_factorization [Fintype L] (pos : 1 ≤ s) (large : 2 * s ≤ Fintype.card L) {η : L} (ne : η ≠ 0)
    (p q : Fin (s ^ J) → L) : ∃ term : (Fin J → Bool) → Square (s ^ J) L,
      (∀ ε, SparseProduct s (2 * J + 3) (term ε)) ∧ ∀ u v, (∑ ε, term ε) u v = p u * η ^ (u.val * v.val) * q v := by
  obtain ⟨digits, value⟩ : ∃ digits : Fin (s ^ J) ≃ (Fin J → Fin s), ∀ u, u.val = ∑ k, (digits u k).val * s ^ k.val :=
    ⟨finFunctionFinEquiv.symm, fun u => by rw [← finFunctionFinEquiv_apply, Equiv.apply_symm_apply]⟩
  obtain ⟨x⟩ : Nonempty (Bool × Fin s ↪ L) := Function.Embedding.nonempty_of_card_le (by simpa using large)
  obtain ⟨c, hc⟩ := exists_hankel_expansion x x.injective fun m : Fin J → ℕ => chirp η (∑ k, m k * s ^ k.val)
  refine ⟨fun ε => diagonal (fun u => p u / chirp η u) *
    (digitwise digits (fun k => .of fun u a => x (ε k, a) ^ u.val) * diagonal (fun a => c fun k => (ε k, digits a k)) *
      digitwise digits fun k => .of fun a v => x (ε k, a) ^ v.val) * diagonal fun v => q v / chirp η v,
    fun ε => ?_, fun u v => ?_⟩
  · have scale (f : Fin (s ^ J) → L) := SparseProduct.single ((Sparse.diagonal f).mono pos)
    have evaluate := sparseProduct_digitwise (L := L) digits
    rw [show 2 * J + 3 = 1 + (J + 1 + J) + 1 by omega]
    exact ((scale _).mul (((evaluate _).mul (scale _)).mul (evaluate _))).mul (scale _)
  · have := hc (digits u) (digits v)
    simp only [add_mul, sum_add_distrib, ← value, chirp_add] at this
    simp only [Matrix.sum_apply, mul_diagonal, diagonal_mul, ← sum_mul, ← mul_sum]
    calc _ = p u / chirp η u * (chirp η u * (η ^ (u.val * v.val) * chirp η v)) * (q v / chirp η v) := by
          rw [this, ← (Equiv.arrowProdEquivProdArrow (Fin J) (fun _ => Bool) fun _ => Fin s).symm.sum_comp,
            Fintype.sum_prod_type]
          congr 2
          refine sum_congr rfl fun ε _ => ?_
          rw [Matrix.mul_apply, ← digits.sum_comp]
          simp only [mul_diagonal]
          rfl
      _ = _ := by
          have := chirp_ne_zero ne u
          have := chirp_ne_zero ne v
          field_simp

end RigidMatrices.RankCode
