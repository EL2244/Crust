import AESIndependence.AnySBox.EvenPermutations

/-!
# The angle that the matrix makes

Section 11 bounds the cosine `μ` between the even permutations of the words before the matrix and those after it. Each
bound climbs two rungs: from the linear maps of single words to the linear maps of the column (`LinearCosLE`), and on to
all its even permutations (`LinearCosLE.climb`). The second rung loses less when a column has three or more words.
-/

noncomputable section
namespace AESIndependence
open AnySBox

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {a : ℕ} {M : (Fin a → F) ≃+ (Fin a → F)} [CharP F 2]

theorem matrixCosLE_four_bits (ha : 2 ≤ a) (hq : 16 ≤ Fintype.card F) (hM : InvertibleBlocks M) :
    MatrixCosLE M 0.9862 ∧ (3 ≤ a → MatrixCosLE M 0.9685) := by
  have first : LinearCosLE M 0.9499 := linearCosLE_of_invertibleBlocks (r := 4) (w := 2) ha hM (by norm_num)
    (by norm_num) (by exact_mod_cast hq) (by norm_num) (by norm_num)
  exact ⟨first.climb (l := 2) (k := 1) hq ha etaSq_16_4_4, fun ha => first.climb (l := 4) (k := 2) hq ha etaSq_16_16_16⟩

theorem matrixCosLE_ten_bits (ha : 2 ≤ a) (hq : 1024 ≤ Fintype.card F) (hM : InvertibleBlocks M) :
    MatrixCosLE M 0.765 ∧ (3 ≤ a → MatrixCosLE M 0.757) := by
  have first : LinearCosLE M 0.75 := linearCosLE_of_invertibleBlocks (r := 32) (w := 5) ha hM (by norm_num)
    (by norm_num) (by exact_mod_cast hq) (by norm_num) (by norm_num)
  exact ⟨first.climb (l := 5) (k := 1) hq ha etaSq_1024_32_32,
    fun ha => first.climb (l := 10) (k := 2) hq ha etaSq_1024_1024_1024⟩

theorem matrixCosLE_ten_bits_of_fieldLinear (ha : 2 ≤ a) (hq : 1024 ≤ Fintype.card F) (hM : InvertibleBlocks M)
    (linear : IsFieldLinear M) : MatrixCosLE M 0.28 := by
  have large : (1024 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq
  have root : √(3 * Fintype.card F) ≤ 0.0542 * Fintype.card F := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have first : LinearCosLE M 0.25 := linearCosLE_of_fieldLinear (r := 32) (p := 0.0575) ha hM linear (by norm_num)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  exact first.climb (l := 5) (k := 1) hq ha etaSq_1024_32_32

/-- The case of AES. -/
theorem matrixCosLE_bytes (ha : 3 ≤ a) (hq : 256 ≤ Fintype.card F) (hM : InvertibleBlocks M)
    (linear : IsFieldLinear M) : MatrixCosLE M 0.39 := by
  have large : (256 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq
  have root : √(3 * Fintype.card F) ≤ 0.1083 * Fintype.card F := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have first : LinearCosLE M 0.37 := linearCosLE_of_fieldLinear (r := 16) (p := 0.121) (by omega) hM linear
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  exact first.climb (l := 8) (k := 2) hq ha etaSq_256_256_256

end AESIndependence
