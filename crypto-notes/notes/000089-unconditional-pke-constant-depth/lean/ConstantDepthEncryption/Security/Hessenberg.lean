import Shared.Probability.Basic

/-!
# The randomized encoding of Ishai and Kushilevitz

A product plus a constant is the determinant of a matrix `N` that has −1 just below the diagonal and 0 further down.
Multiplying `N` on both sides by random unitriangular matrices keeps this shape and the determinant, and destroys everything
else.
-/

noncomputable section

namespace ConstantDepthEncryption

open Matrix Finset

variable {F : Type} [Field F] {h k k' : ℕ} {a c c' : F} {M N U U' : Matrix (Fin (h + 1)) (Fin (h + 1)) F}

/-- The entries `k` places below the diagonal are `c`, and those further down are 0. -/
def LowestDiagonal (k : ℕ) (c : F) (N : Matrix (Fin (h + 1)) (Fin (h + 1)) F) : Prop :=
  ∀ i j, j.val + k ≤ i.val → N i j = if i.val = j.val + k then c else 0

abbrev IsUnitriangular (U : Matrix (Fin (h + 1)) (Fin (h + 1)) F) : Prop := LowestDiagonal 0 1 U

abbrev IsHessenberg (N : Matrix (Fin (h + 1)) (Fin (h + 1)) F) : Prop := LowestDiagonal 1 (-1) N

theorem LowestDiagonal.mul (hM : LowestDiagonal k c M) (hN : LowestDiagonal k' c' N) :
    LowestDiagonal (k' + k) (c * c') (M * N) := fun i j below => by
  rw [Matrix.mul_apply, Fintype.sum_eq_single ⟨j + k', by omega⟩ fun t ne => ?_]
  · rw [hM _ _ (by simp only; omega), hN _ _ le_rfl]
    simp [add_assoc]
  · obtain lt | gt : t.val < j + k' ∨ j + k' < t.val := lt_or_gt_of_ne (Fin.val_ne_of_ne ne)
    · rw [hM i t (by omega), ite_eq_right (by omega), zero_mul]
    · rw [hN t j (by omega), ite_eq_right (by omega), mul_zero]

theorem IsUnitriangular.mul (hU : IsUnitriangular U) (hU' : IsUnitriangular U') : IsUnitriangular (U * U') := by
  simpa using LowestDiagonal.mul hU hU'

theorem IsUnitriangular.det_eq (hU : IsUnitriangular U) : U.det = 1 := by
  rw [det_of_isUpperTriangular fun i j (lt : j < i) => (hU i j lt.le).trans (ite_eq_right (by omega))]
  exact prod_eq_one fun i _ => (hU i i le_rfl).trans (ite_eq_left rfl)

theorem IsUnitriangular.isUnit (hU : IsUnitriangular U) : IsUnit U := (isUnit_iff_isUnit_det U).2 (by simp [hU.det_eq])

/-- The top right entry is a term of the determinant, and is absent from the other terms. -/
theorem IsHessenberg.det_add_corner (hN : IsHessenberg N) (a : F) : (N + single 0 (Fin.last h) a).det = N.det + a := by
  have minors (j : Fin (h + 1)) :
      (N + single 0 (Fin.last h) a).submatrix Fin.succ j.succAbove = N.submatrix Fin.succ j.succAbove := by
    ext i t
    simp [(Fin.succ_ne_zero i).symm]
  have cofactor : (N.submatrix Fin.succ Fin.castSucc).det = (-1) ^ h := by
    rw [det_of_isUpperTriangular fun i j (lt : j < i) => (hN i.succ j.castSucc (by simp; omega)).trans (ite_eq_right (by simp; omega))]
    simp [fun i : Fin h => hN i.succ i.castSucc le_rfl]
  rw [det_succ_row_zero, det_succ_row_zero]
  simp only [minors]
  simp [mul_add, add_mul, sum_add_distrib, single_apply, cofactor, mul_right_comm _ a, ← mul_pow]

/-- The matrix with the diagonal `u`, with −1 below it, and with `β` added in the top right corner. -/
def chain (u : Fin (h + 1) → F) (β : F) : Matrix (Fin (h + 1)) (Fin (h + 1)) F :=
  (of fun i j => if i = j then u i else if i.val = j.val + 1 then -1 else 0) + single 0 (Fin.last h) β

theorem isHessenberg_chain (u : Fin (h + 1) → F) (β : F) : IsHessenberg (chain u β) := fun i j below => by
  have : i ≠ j ∧ 0 ≠ i := by simp only [ne_eq, Fin.ext_iff, Fin.val_zero]; omega
  simp [chain, this]

@[simp] theorem det_chain (u : Fin (h + 1) → F) (β : F) : (chain u β).det = β + ∏ i, u i := by
  have triangular : (chain u 0).det = ∏ i, u i := by
    rw [det_of_isLowerTriangular _ fun i j (lt : i < j) => by simp [chain, lt.ne]; omega]
    simp [chain]
  rw [add_comm β, ← triangular, ← (isHessenberg_chain u 0).det_add_corner]
  simp [chain]

/-- The Hessenberg matrices of one determinant form a single orbit. The lower rows of `N` are, up to sign, the rows of a
unitriangular matrix `U'`, and `U` expresses the top row by them. -/
theorem IsHessenberg.exists_eq_mul (hN : IsHessenberg N) :
    ∃ U U', IsUnitriangular U ∧ IsUnitriangular U' ∧ U * chain 0 N.det * U' = N := by
  let U' : Matrix (Fin (h + 1)) (Fin (h + 1)) F := of (Fin.snoc (fun i => -N i.succ) (Pi.single (Fin.last h) 1))
  have hU' : IsUnitriangular U' := fun i j below => by
    cases i using Fin.lastCases with
    | last => simp [U', Pi.single_apply, Fin.ext_iff, eq_comm]
    | cast i => by_cases diagonal : i.val = j.val <;> simp [U', hN i.succ j (by simpa using below), diagonal]
  obtain ⟨z, top⟩ := vecMul_surjective_iff_isUnit.2 hU'.isUnit (N 0)
  let U : Matrix (Fin (h + 1)) (Fin (h + 1)) F := of (Fin.cons (Fin.cons 1 fun j => -z j.castSucc) fun i => Pi.single i.succ 1)
  have hU : IsUnitriangular U := fun i j below => by
    cases i using Fin.cases with
    | zero => obtain rfl : j = 0 := Fin.ext (Nat.le_zero.1 below); simp [U]
    | succ i => simp [U, Pi.single_apply, Fin.ext_iff, eq_comm]
  have rows (a : F) : chain 0 a * U' = of (Fin.cons (a • U' (Fin.last h)) fun i => N i.succ) := by
    ext i j
    cases i using Fin.cases with
    | zero => simp [Matrix.mul_apply, chain, single_apply]
    | succ i =>
      have row (t) : chain 0 a i.succ t = if i.castSucc = t then -1 else 0 := by
        simp [chain, (Fin.succ_ne_zero i).symm, Fin.ext_iff]; omega
      simp [Matrix.mul_apply, row, U']
  have eq : U * chain 0 (z (Fin.last h)) * U' = N := by
    ext i j
    rw [mul_assoc, rows, Matrix.mul_apply]
    cases i using Fin.cases with
    | zero => rw [← top, Fin.sum_univ_succ]; simp [U, U', vecMul, dotProduct, Fin.sum_univ_castSucc, add_comm]
    | succ i => simp [U, Pi.single_apply]
  have det : N.det = z (Fin.last h) := by rw [← eq]; simp [hU.det_eq, hU'.det_eq]
  exact ⟨U, U', hU, hU', det ▸ eq⟩

variable (F h) in
abbrev Unitriangular : Type := {U : Matrix (Fin (h + 1)) (Fin (h + 1)) F // IsUnitriangular U}

variable (h) in
/-- The Hessenberg matrices of the determinant `a`. -/
abbrev Hessenberg (a : F) : Type := {N : Matrix (Fin (h + 1)) (Fin (h + 1)) F // IsHessenberg N ∧ N.det = a}

instance : Nonempty (Unitriangular F h) := ⟨1, fun i j _ => by simp [Matrix.one_apply, Fin.ext_iff]⟩

instance : Inhabited (Hessenberg h a) := ⟨chain 0 a, isHessenberg_chain 0 a, by simp⟩

/-- The randomized encoding `U N U'`. -/
def scramble (U : Unitriangular F h × Unitriangular F h) (N : Hessenberg h a) : Hessenberg h a :=
  ⟨U.1.1 * N.1 * U.2.1, by simpa using (LowestDiagonal.mul U.1.2 N.2.1).mul U.2.2, by simp [U.1.2.det_eq, U.2.2.det_eq, N.2.2]⟩

/-- **The encoding of any matrix is uniform among those of its determinant.** -/
theorem law_scramble [Fintype F] (N : Hessenberg h a) : law (scramble · N) = unif (Hessenberg h a) := by
  have oneOrbit (N : Hessenberg h a) : law (scramble · N) = law (scramble · default) := by
    obtain ⟨A, B, hA, hB, eq⟩ := N.2.1.exists_eq_mul
    let shift (U : Unitriangular F h × Unitriangular F h) : Unitriangular F h × Unitriangular F h :=
      (⟨_, U.1.2.mul hA⟩, ⟨_, hB.mul U.2.2⟩)
    have : shift.Injective := fun U U' => by
      simp [shift, Prod.ext_iff, Subtype.ext_iff, hA.isUnit.mul_left_inj, hB.isUnit.mul_right_inj]
    rw [← law_comp (law_bijective (Finite.injective_iff_bijective.1 this)) (scramble · default)]
    refine law_congr fun U => Subtype.ext ?_
    change U.1.1 * N.1 * U.2.1 = U.1.1 * A * chain 0 a * (B * U.2.1)
    rw [← eq, N.2.2]
    simp only [mul_assoc]
  have permutes (U) : law (scramble U) = unif (Hessenberg h a) := law_bijective (Finite.injective_iff_bijective.1 fun N N' => by
    simp [scramble, Subtype.ext_iff, U.2.2.isUnit.mul_left_inj, U.1.2.isUnit.mul_right_inj])
  calc law (scramble · N) = (unif (Hessenberg h a)).bind fun N => law (scramble · N) := by
        rw [Law.bind_congr _ oneOrbit, Law.bind_const, oneOrbit]
    _ = (unif _).bind fun U => law (scramble U) := Law.bind_comm ..
    _ = unif _ := by simp only [permutes, Law.bind_const]

end ConstantDepthEncryption
