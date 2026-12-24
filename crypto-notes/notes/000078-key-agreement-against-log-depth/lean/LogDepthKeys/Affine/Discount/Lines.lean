import LogDepthKeys.Affine.Codes
import LogDepthKeys.Companion.LongSums
import LogDepthKeys.Companion.Polynomials
import Shared.Algebra.MvPolynomial.Lines
import Shared.Algebra.Fields.Subfields

/-!
# The middle coefficient of a polynomial of small degree (Lemma 10.3)

There are `m` variables. The paper writes the exponents in the base `m`, and we in the base 2. A polynomial for one
digit then has degree `m`, and its middle coefficient is the sum of its values on `{0, 1} ^ m`. Its values over a
subfield of `2 m` elements add up to zero on every line, so they form a locally correctable code, to which the companion
note 000121 applies. No trace to the subfield is needed.
-/

noncomputable section

namespace LogDepthKeys.Discount

open Complexity Finset MvPolynomial
open RandomizedEncodings (middle)

variable {Y F K : Type} [Field F] [Field K] {m : ℕ}

/-- Take homogeneous polynomials of degree `m (b - 1)` in `m` variables. In batches of at least `P`, a label of a bit
of the middle coefficient costs `ρ` labels of bits of values. -/
def MiddleRate (χ : K →+ F2) (m b ρ P : ℕ) : Prop :=
  ∀ (Y : Type) (H : Y → MvPolynomial (Fin m) K), (∀ y, (H y).IsHomogeneous (m * (b - 1))) →
    HasRate (fun y => χ (middle b (H y))) ρ P (valueBits χ fun y x => eval x (H y))

/-- The sum over `{0, 1} ^ m` kills every monomial that lacks a variable. -/
theorem middle_two [CharP K 2] [DecidableEq F] (ι : F →+* K) {H : MvPolynomial (Fin m) K} (hH : H.IsHomogeneous m) :
    middle 2 H = ∑ x ∈ Fintype.piFinset fun _ : Fin m => ({0, 1} : Finset F), eval (fun i => ι (x i)) H := by
  conv_lhs => rw [middle, as_sum H, coeff_sum]
  simp only [eval_eq']
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  rw [← mul_sum, ← prod_univ_sum _ fun i z => ι z ^ e i, coeff_monomial]
  simp only [sum_pair (zero_ne_one' F), map_zero, map_one, one_pow]
  split_ifs with ones
  · simp [ones]
  · obtain ⟨i, hi⟩ : ∃ i, e i = 0 := by
      by_contra! occurs
      have degree := isHomogeneous_iff.1 hH e he
      rw [Finsupp.sum_id_eq_sum] at degree
      have := (sum_eq_sum_iff_of_le (s := univ) fun i _ => Nat.one_le_iff_ne_zero.2 (occurs i)).1 (by simp [degree])
      exact ones (Finsupp.ext fun i => (this i (mem_univ i)).symm)
    rw [prod_eq_zero (mem_univ i) (by rw [hi, pow_zero, CharTwo.add_self_eq_zero]), mul_zero]

variable [Fintype F]

/-- A polynomial of small degree adds up to zero on every line over a subfield. -/
theorem sum_eval_line (ι : F →+* K) {H : MvPolynomial (Fin m) K} (hH : H.totalDegree < Fintype.card F - 1)
    (x w : Fin m → F) : ∑ z, eval (fun i => ι (x i + z * w i)) H = 0 := by
  have line (z) : (fun i => ι (x i + z * w i)) = ι ∘ x + ι z • ι ∘ w := funext fun i => by simp
  simp only [line, ← eval_restrictLine, Polynomial.eval_eq_sum_range' ((natDegree_restrictLine_le _ _ H).trans_lt hH)]
  rw [sum_comm]
  refine sum_eq_zero fun j hj => ?_
  simp only [← mul_sum, ← map_pow, ← map_sum]
  rw [FiniteField.sum_pow_lt_card_sub_one (h := mem_range.1 hj), map_zero, mul_zero]

/-- So a value is the sum of the other values on any line through its point. -/
theorem locallyCorrectable_values (ι : F →+* K) (χ : K →+ F2) (l : Fin m) {H : Y → MvPolynomial (Fin m) K}
    (hH : ∀ y, (H y).totalDegree < Fintype.card F - 1) {r : ℕ} (hr : Fintype.card F ≤ r) :
    LocallyCorrectable (fun (x : Fin m → F) y => χ (eval (fun i => ι (x i)) (H y))) r := by
  classical
  refine fun x => ⟨{w : Fin m → F // w l = 1}, univ.erase (0 : F), inferInstance, inferInstance,
    fun p i => x i + p.2.val * p.1.val i, ?_, ?_, fun w y => ?_⟩
  · rintro ⟨⟨w, hw⟩, z, hz⟩ ⟨⟨w', hw'⟩, z', hz'⟩ h
    obtain rfl : z = z' := by simpa [hw, hw'] using congrFun h l
    obtain rfl : w = w' := funext fun i => by simpa [ne_of_mem_erase hz] using congrFun h i
    rfl
  · refine le_trans ?_ (Nat.mul_le_mul_right _ hr)
    rw [← Fintype.card_prod]
    exact Fintype.card_le_of_surjective (fun p => Function.update p.2.val l p.1)
      fun w => ⟨(w l, ⟨Function.update w l 1, by simp⟩), by simp⟩
  · have := congrArg χ (sum_eval_line ι (hH y) x w)
    rw [map_sum, map_zero, ← sum_erase_add _ _ (mem_univ 0), ← sum_coe_sort] at this
    simpa only [zero_mul, add_zero] using CharTwo.add_eq_zero.1 this

/-- **Lemma 10.3.** Let `m = 2 ^ k`, and let `K` have a subfield of `2 m` elements. In `m` variables, one digit has the
rate `poly(m)`, in batches of `2 ^ O((m log m)⁷)` labels. -/
theorem middleRate_one_digit : ∃ C : ℕ, ∀ k ≥ 1, ∀ (K : Type) [Field K] [Fintype K] [CharP K 2] (s : ℕ) (χ : K →+ F2),
    Fintype.card K = 2 ^ s → k + 1 ∣ s → MiddleRate χ (2 ^ k) 2 (2 ^ (C * k)) (2 ^ (C * (2 ^ k * k) ^ 7)) := by
  obtain ⟨C, long_sums⟩ := hasRate_sum_of_locallyCorrectable
  refine ⟨128 * C + 18, fun k hk K _ _ _ s χ hK ⟨e, hs⟩ Y H hH => ?_⟩
  replace hH (y) : (H y).IsHomogeneous (2 ^ k) := by simpa using hH y
  have subfield := GaloisField.fintype_card 2 (k + 1) (by omega)
  obtain ⟨ι⟩ : Nonempty (GaloisField 2 (k + 1) →+* K) :=
    FiniteField.nonempty_ringHom_of_card_eq_pow (n := e) (by rw [hK, hs, subfield, pow_mul])
  have large : k < 2 ^ k := Nat.lt_two_pow_self
  have length : Fintype.card (Fin (2 ^ k) → GaloisField 2 (k + 1)) ≤ 2 ^ (2 ^ (k + 1) * k) := by
    rw [Fintype.card_fun, subfield, Fintype.card_fin, ← pow_mul, mul_comm, pow_succ, mul_assoc]
    gcongr <;> omega
  have correctable := locallyCorrectable_values ι χ ⟨k, large⟩ (fun y => (hH y).totalDegree_le.trans_lt (by omega))
    (subfield.trans_le (Nat.le_mul_of_pos_right _ hk))
  refine .of_comp (fun x : Fin (2 ^ k) → _ => (1, fun i => ι (x i))) ?_
  unfold valueBits
  simp only [middle_two ι (hH _), map_sum, one_mul]
  refine (long_sums _ (Nat.mul_pos (Nat.two_pow_pos _) hk) Y _ _ length correctable _).mono ?rate ?batch
  case rate =>
    calc _ ≤ 2 ^ C * (2 ^ (k + 1) * 2 ^ k) ^ 6 := by gcongr; exact Nat.lt_two_pow_self.le
      _ = 2 ^ (C + 12 * k + 6) := by ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by nlinarith only [hk])
  case batch => exact Nat.pow_le_pow_right two_pos (Nat.le.intro (k := 18 * (2 ^ k * k) ^ 7) (by ring))

end LogDepthKeys.Discount
