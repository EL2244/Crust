import PlantedXor.Lookup.ByShifts
import PlantedXor.Statements

/-!
# A lookup has low degree (Lemma 11.2)

This is the observation on which the paper rests. It has three ingredients.

* `Lookup/Lines`: an entry of a table is the sum of its extension over any line through the address.
* `Lookup/Shifts`: up to low rank, a shift is a polynomial of low degree.
* `Lookup/ByShifts`: using all lines at once, a lookup is made of two shifts.

Here we supply a field, and derive the statements of Section 3.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Finset Lookup
open scoped Kronecker

/-- Self-correction for addresses of `h b` bits, over the field with `4 ^ b` elements. -/
theorem exists_selfCorrects_str {p h b : ℕ} (length : p = h * b) (pos : 0 < b) (few : h ≤ 2 ^ b) :
    ∃ (Z : Type) (_ : Fintype Z) (scale : Z → _) (extension : Str p → _),
      Fintype.card Z ≤ 4 ^ b ∧ SelfCorrects scale extension := by
  have : NeZero b := .of_pos pos
  have := Fintype.ofFinite (GaloisField 2 (b + b))
  have ε : (Str b × Str b) ≃ₗ[F2] GaloisField 2 (b + b) := .ofFinrankEq _ _ (by simp [GaloisField.finrank, pos.ne'])
  have digits : Str p ≃ₗ[F2] Fin h → Str b := .ofFinrankEq _ _ (by simp [Module.finrank_pi_fintype, length])
  obtain ⟨bit, one⟩ := Module.Projective.exists_dual_eq_one F2 (one_ne_zero' (GaloisField 2 (b + b)))
  have corrects := selfCorrects_lagrange (h := h) ε.toAddEquiv (by simpa using few) bit.toAddMonoidHom one
  exact ⟨_, _, _, _, (Fintype.card_subtype_le _).trans (by simp [← mul_pow]), corrects.rename digits.toAddEquiv⟩

theorem derivativeMatrix_eq (p : ℕ) : derivativeMatrix p = derivative := by
  ext I x y
  have entry (v : Str p) : shiftMatrix p v x y = if v = y - x then 1 else 0 :=
    (shift_apply v x y).trans (if_congr eq_sub_iff_add_eq'.symm rfl rfl)
  have bit (a b : F2) : a + b + 1 = if b - a = 0 then 1 else 0 := by revert a b; decide
  simp only [derivativeMatrix, Matrix.sum_apply, entry, sum_ite_eq', mem_filter, mem_univ, true_and, derivative, bitwise,
    Matrix.of_apply, Pi.sub_apply, bit]
  split_ifs with h
  · exact (prod_eq_one fun i _ => by split_ifs with mem zero; exacts [rfl, rfl, absurd (h i mem) zero]).symm
  · push Not at h
    obtain ⟨i, notMem, ne⟩ := h
    exact (prod_eq_zero (mem_univ i) (by rw [ite_eq_right notMem, ite_eq_right ne])).symm

theorem nearlyPolynomial_shift {p k : ℕ} {ε : ℝ} (low : ∀ π : Str p, ((shift π - taylor k π).rank : ℝ) ≤ ε * 2 ^ p) :
    NearlyPolynomial (shiftMatrix p) (derivativeMatrix p) k ε :=
  derivativeMatrix_eq p ▸ fun π => (low π).trans_eq (by simp)

theorem shift_has_low_degree : ShiftHasLowDegree := fun _ k =>
  nearlyPolynomial_shift fun π => by simpa only [Fintype.card_fin] using rank_shift_sub_taylor k π

/-- The same with the exact tails of the binomial distribution, in place of Hoeffding's bound on them. -/
theorem nearlyPolynomial_shift_of_tails {p k r : ℕ} {ε : ℝ} (le : p ≤ k + 2 * r + 2)
    (tails : 2 * (∑ i ∈ range (r + 1), p.choose i : ℕ) ≤ ε * 2 ^ p) :
    NearlyPolynomial (shiftMatrix p) (derivativeMatrix p) k ε := by
  refine nearlyPolynomial_shift fun π => le_trans ?_ tails
  have tail (c : F2) := card_rare_le_sum (ι := Fin p) c (k := k + 1) (r := r) (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at tail
  exact_mod_cast (rank_le_card_rare k π).trans ((Nat.add_le_add (tail 0) (tail 1)).trans_eq (two_mul _).symm)

theorem card_low_degree (p k : ℕ) : Nat.card {I : Finset (Fin p) // #I ≤ k} = ∑ i ∈ range (k + 1), p.choose i := by
  simpa [Fintype.card_subtype, monomials] using card_monomials (ι := Fin p) k

theorem shift_on_hundred_bits : ShiftOnHundredBits := by
  have counts : 50 * ∑ i ∈ range (39 + 1), Nat.choose 100 i ≤ 2 ^ 100 ∧
      (∑ i ∈ range (20 + 1), Nat.choose 100 i) * 10 ^ 9 < 2 ^ 100 := by
    simp only [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  refine ⟨nearlyPolynomial_shift_of_tails (r := 39) le_rfl ?_, by rw [card_low_degree]; exact counts.2⟩
  have tail := counts.1
  rify at tail ⊢
  linarith only [tail]

/-- The coefficients are additive in the table. -/
theorem coefficient_add {Z A B ι : Type} [Fintype Z] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype ι]
    [DecidableEq ι] (scale : Z → (ι → F2) × (ι → F2) → (ι → F2) × (ι → F2))
    (extension : (ι → F2) → (ι → F2) × (ι → F2) → F2) (f f' : (ι → F2) → Matrix A B F2) (k : ℕ) (J : Finset ι) :
    coefficient scale extension (f + f') k J = coefficient scale extension f k J + coefficient scale extension f' k J := by
  have table : extendedTable extension (f + f') = extendedTable extension f + extendedTable extension f' := by
    simp only [extendedTable, Pi.add_apply, smul_add, sum_add_distrib]
    exact Matrix.blockDiagonal_add _ _
  have lookup (X Y) : lookupWith scale extension (f + f') X Y =
      lookupWith scale extension f X Y + lookupWith scale extension f' X Y := by
    simp only [lookupWith, table, Matrix.mul_add, Matrix.add_mul, ← sum_add_distrib]
    rfl
  simp only [coefficient, lookup, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> simp

theorem lookup_has_low_degree : LookupHasLowDegree := by
  intro p h b k m length few
  obtain rfl | pos := b.eq_zero_or_pos
  · obtain rfl : p = 0 := length
    exact ⟨0, fun f π => (Nat.cast_le.2 (Matrix.rank_le_card_width _)).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num))⟩
  obtain ⟨Z, _, scale, extension, scalars, corrects⟩ := exists_selfCorrects_str length pos few
  obtain ⟨σ⟩ : Nonempty (Fin (4 ^ p) ≃ Str p × Str p) := ⟨Fintype.equivOfCardEq (by simp [← Nat.mul_pow])⟩
  let number (i : Fin m × Fin (4 ^ p)) := (i.1, σ i.2)
  refine ⟨(AddMonoidHom.mk' (fun f I => (coefficient scale extension f k I).submatrix number number) fun f f' =>
    funext fun I => by rw [coefficient_add]; rfl).toZModLinearMap 2, fun f π => ?_⟩
  have low := rank_lookup_sub_polynomial f corrects (Fintype.card_fin m).le (Fintype.card_fin m).le k π
  refine le_trans (Nat.cast_le.2 (le_of_eq_of_le (congrArg Matrix.rank (Matrix.ext fun i j => ?_))
    (Matrix.rank_submatrix_le _ number number))) (low.trans ?_)
  · simp only [number, monomials, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, σ.injective.eq_iff, AddMonoidHom.coe_toZModLinearMap,
      AddMonoidHom.mk'_apply]
  · have scalars : (Fintype.card Z : ℝ) ≤ 4 ^ b := by exact_mod_cast scalars
    have size : (Fintype.card (Fin m × Fin (4 ^ p)) : ℝ) = m * 4 ^ p := by simp
    rw [size, Fintype.card_fin, pow_succ' 4 b]
    gcongr

end PlantedXor
