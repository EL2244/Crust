import Shared.Probability.Fourier.Definitions
import Shared.Probability.Uniform

/-! # The Fourier expansion on the cube, and Parseval's identity -/

noncomputable section

open Finset

variable {α ι κ : Type*} {B : Type} [BitType B]

/-! ## Signs of bits -/

/-- The other bit. -/
def BitType.not (b : B) : B := BitType.toBool.symm (!BitType.toBool b)

@[simp] theorem BitType.not_not (b : B) : BitType.not (BitType.not b) = b := by simp [BitType.not]
theorem BitType.eq_or_eq_not (a b : B) : a = b ∨ a = BitType.not b := by
  rw [← BitType.toBool.injective.eq_iff, BitType.not, Equiv.eq_symm_apply]
  cases BitType.toBool a <;> cases BitType.toBool b <;> simp
theorem bitSign_eq_or (b : B) : bitSign b = 1 ∨ bitSign b = -1 := by
  unfold bitSign
  split_ifs <;> simp
@[simp] theorem bitSign_mul_self (b : B) : bitSign b * bitSign b = 1 := by rcases bitSign_eq_or b with h | h <;> simp [h]
@[simp] theorem bitSign_sq (b : B) : bitSign b ^ 2 = 1 := by rw [sq, bitSign_mul_self]
@[simp] theorem abs_bitSign (b : B) : |bitSign b| = 1 := by rcases bitSign_eq_or b with h | h <;> simp [h]
theorem bitSign_ne_zero (b : B) : bitSign b ≠ 0 := by rcases bitSign_eq_or b with h | h <;> simp [h]
@[simp] theorem bitSign_bitNot (b : B) : bitSign (BitType.not b) = -bitSign b := by
  simp only [bitSign, BitType.not, Equiv.apply_symm_apply]
  cases BitType.toBool b <;> simp
theorem bitSign_injective : Function.Injective (bitSign : B → ℝ) := fun a b h =>
  (BitType.eq_or_eq_not a b).resolve_right fun e => bitSign_ne_zero b (by rw [e, bitSign_bitNot] at h; linarith)
theorem bitSign_mul_bitSign [DecidableEq B] (a b : B) : bitSign a * bitSign b = if a = b then 1 else -1 := by
  split_ifs with h
  · rw [h, bitSign_mul_self]
  · rw [(BitType.eq_or_eq_not a b).resolve_left h, bitSign_bitNot, neg_mul, bitSign_mul_self]

theorem bitSign_bool (b : Bool) : bitSign b = if b then -1 else 1 := rfl
@[simp] theorem bitSign_true : bitSign true = -1 := by simp [bitSign_bool]
@[simp] theorem bitSign_false : bitSign false = 1 := by simp [bitSign_bool]
@[simp] theorem bitSign_not (b : Bool) : bitSign (!b) = -bitSign b := by cases b <;> simp
theorem bitSign_xor (a b : Bool) : bitSign (xor a b) = bitSign a * bitSign b := by cases a <;> cases b <;> simp
theorem bitSign_zmod (b : ZMod 2) : bitSign b = if b = 1 then -1 else 1 := by
  show (if decide (b = 1) = true then (-1 : ℝ) else 1) = _
  simp only [decide_eq_true_eq]
@[simp] theorem bitSign_zero : bitSign (0 : ZMod 2) = 1 := by rw [bitSign_zmod, ite_eq_right (by decide)]
@[simp] theorem bitSign_one : bitSign (1 : ZMod 2) = -1 := by rw [bitSign_zmod, ite_eq_left rfl]
theorem bitSign_add (a b : ZMod 2) : bitSign (a + b) = bitSign a * bitSign b := by
  rw [bitSign_mul_bitSign, bitSign_zmod]
  simp only [(by decide : ∀ a b : ZMod 2, a + b = 1 ↔ ¬a = b), ite_not]
theorem bitSign_sub (a b : ZMod 2) : bitSign (a - b) = bitSign a * bitSign b := by
  rw [(by decide : ∀ a b : ZMod 2, a - b = a + b), bitSign_add]
theorem bitSign_sum (s : Finset κ) (b : κ → ZMod 2) : bitSign (∑ i ∈ s, b i) = ∏ i ∈ s, bitSign (b i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s h ih => rw [sum_cons, prod_cons, bitSign_add, ih]

/-- Correlation is agreement minus disagreement. -/
theorem Law.ex_bitSign_mul (μ : Law α) (f g : α → B) :
    (μ.ex fun a => bitSign (f a) * bitSign (g a)) = 2 * (μ.pr fun a => f a = g a) - 1 := by
  classical
  simp only [bitSign_mul_bitSign, Law.ex_ite]
  ring
theorem Law.ex_bitSign (μ : Law α) (f : α → ZMod 2) :
    (μ.ex fun a => bitSign (f a)) = 1 - 2 * μ.pr fun a => f a = 1 := by
  simp only [bitSign_zmod, Law.ex_ite]
  ring
theorem Law.ex_bitSign_bool (μ : Law α) (f : α → Bool) :
    (μ.ex fun a => bitSign (f a)) = 1 - 2 * μ.pr fun a => f a = true := by
  simp only [bitSign_bool, Law.ex_ite]
  ring

theorem BitType.ex_unif [Finite B] [Nonempty B] (φ : B → ℝ) (b : B) : (unif B).ex φ = (φ b + φ (BitType.not b)) / 2 := by
  obtain ⟨c, rfl⟩ := BitType.toBool.symm.surjective b
  rw [← ex_unif_equiv BitType.toBool.symm, ex_unif_bool, BitType.not, Equiv.apply_symm_apply]
  cases c
  · rfl
  · exact congrArg (· / 2) (add_comm _ _)
@[simp] theorem ex_unif_bitSign [Finite B] [Nonempty B] : ((unif B).ex fun b => bitSign b) = 0 := by
  simp [BitType.ex_unif _ (Classical.arbitrary B)]
theorem BitType.card_cube [Fintype ι] : Nat.card (ι → B) = 2 ^ Fintype.card ι := by
  classical
  rw [Nat.card_congr (Equiv.piCongrRight fun _ : ι => (BitType.toBool : B ≃ Bool)), Nat.card_eq_fintype_card]
  simp

namespace Cube

/-! ## Characters -/

@[simp] theorem chi_empty (x : ι → B) : chi ∅ x = 1 := prod_empty
@[simp] theorem chi_singleton (i : ι) (x : ι → B) : chi {i} x = bitSign (x i) := prod_singleton _ _
theorem chi_insert [DecidableEq ι] {i : ι} {S : Finset ι} (h : i ∉ S) (x : ι → B) :
    chi (insert i S) x = bitSign (x i) * chi S x := prod_insert h
theorem chi_congr {S : Finset ι} {x y : ι → B} (h : ∀ i ∈ S, x i = y i) : chi S x = chi S y :=
  prod_congr rfl fun i hi => by rw [h i hi]
@[simp] theorem chi_mul_self (S : Finset ι) (x : ι → B) : chi S x * chi S x = 1 := by simp [chi, ← prod_mul_distrib]
@[simp] theorem chi_sq (S : Finset ι) (x : ι → B) : chi S x ^ 2 = 1 := by rw [sq, chi_mul_self]
@[simp] theorem abs_chi (S : Finset ι) (x : ι → B) : |chi S x| = 1 := by simp [chi, abs_prod]
theorem chi_inter_mul_chi_sdiff [DecidableEq ι] (S T : Finset ι) (x : ι → B) : chi (S ∩ T) x * chi (S \ T) x = chi S x := by
  rw [chi, chi, chi, ← prod_filter_mul_prod_filter_not S (· ∈ T), filter_mem_eq_inter, sdiff_eq_filter]
theorem chi_mul_chi [DecidableEq ι] (S T : Finset ι) (x : ι → B) : chi S x * chi T x = chi (symmDiff S T) x := by
  have h : chi (symmDiff S T) x = chi (S \ T) x * chi (T \ S) x := prod_union disjoint_sdiff_sdiff
  rw [h, ← chi_inter_mul_chi_sdiff S T, ← chi_inter_mul_chi_sdiff T S, inter_comm T S, mul_mul_mul_comm, chi_mul_self,
    one_mul]
theorem chi_eq_bitSign_sum (S : Finset ι) (x : ι → ZMod 2) : chi S x = bitSign (∑ i ∈ S, x i) := (bitSign_sum S x).symm

variable [Fintype ι]

/-- The expansion of a Riesz product. -/
theorem sum_prod_mul_chi (c : ι → ℝ) (x : ι → B) :
    ∑ S : Finset ι, (∏ i ∈ S, c i) * chi S x = ∏ i, (1 + c i * bitSign (x i)) := by
  classical
  simp only [prod_one_add, powerset_univ, chi, prod_mul_distrib]
theorem sum_chi_mul_chi (x y : ι → B) [Decidable (x = y)] :
    ∑ S : Finset ι, chi S x * chi S y = if x = y then 2 ^ Fintype.card ι else 0 := by
  classical
  refine (sum_prod_mul_chi (fun i => bitSign (x i)) y).trans ?_
  split_ifs with h
  · simp [h, one_add_one_eq_two]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ i) (by rw [bitSign_mul_bitSign, ite_eq_right hi, add_neg_cancel])

variable [Finite B] [Nonempty B]

theorem mass_unif (x : ι → B) : (unif (ι → B)).mass x = 1 / 2 ^ Fintype.card ι := by
  rw [mass_unif', BitType.card_cube, Nat.cast_pow, Nat.cast_ofNat]
theorem ex_chi [DecidableEq ι] (S : Finset ι) : ((unif (ι → B)).ex fun x => chi S x) = if S = ∅ then 1 else 0 := by
  rw [unif_fun]
  refine (Law.ex_pi_prod_finset _ S fun _ b => bitSign b).trans ?_
  simp [zero_pow_eq]
/-- The characters are orthonormal. -/
theorem ex_chi_mul_chi [DecidableEq ι] (S T : Finset ι) :
    ((unif (ι → B)).ex fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  simp only [chi_mul_chi, ex_chi, ← bot_eq_empty, symmDiff_eq_bot]

/-! ## Coefficients -/

theorem coeff_chi [DecidableEq ι] (S T : Finset ι) : coeff (fun x : ι → B => chi S x) T = if S = T then 1 else 0 :=
  ex_chi_mul_chi S T
@[simp] theorem coeff_empty (f : (ι → B) → ℝ) : coeff f ∅ = (unif (ι → B)).ex f := by simp [coeff]
theorem coeff_const [DecidableEq ι] (c : ℝ) (S : Finset ι) : coeff (fun _ : ι → B => c) S = if S = ∅ then c else 0 := by
  simp [coeff, Law.ex_const_mul, ex_chi]
theorem coeff_add (f g : (ι → B) → ℝ) (S : Finset ι) : coeff (fun x => f x + g x) S = coeff f S + coeff g S := by
  simp only [coeff, add_mul, Law.ex_add]
theorem coeff_sub (f g : (ι → B) → ℝ) (S : Finset ι) : coeff (fun x => f x - g x) S = coeff f S - coeff g S := by
  simp only [coeff, sub_mul, Law.ex_sub]
theorem coeff_neg (f : (ι → B) → ℝ) (S : Finset ι) : coeff (fun x => -f x) S = -coeff f S := by
  simp only [coeff, neg_mul, Law.ex_neg]
theorem coeff_const_mul (c : ℝ) (f : (ι → B) → ℝ) (S : Finset ι) : coeff (fun x => c * f x) S = c * coeff f S := by
  simp only [coeff, mul_assoc, Law.ex_const_mul]
theorem coeff_sum (s : Finset κ) (f : κ → (ι → B) → ℝ) (S : Finset ι) :
    coeff (fun x => ∑ k ∈ s, f k x) S = ∑ k ∈ s, coeff (f k) S := by simp only [coeff, sum_mul, Law.ex_sum]
theorem coeff_ex (μ : Law κ) (f : κ → (ι → B) → ℝ) (S : Finset ι) :
    coeff (fun x => μ.ex fun k => f k x) S = μ.ex fun k => coeff (f k) S := by
  simp only [μ.ex_eq_sum_support, coeff_sum, coeff_const_mul]
theorem abs_coeff_le (f : (ι → B) → ℝ) (S : Finset ι) : |coeff f S| ≤ (unif (ι → B)).ex fun x => |f x| :=
  (Law.abs_ex_le _ _).trans_eq (by simp only [abs_mul, abs_chi, mul_one])

/-- The coefficients of a combination of characters are those of the combination. -/
theorem coeff_sum_mul_chi (c : Finset ι → ℝ) (T : Finset ι) : coeff (fun x : ι → B => ∑ S, c S * chi S x) T = c T := by
  classical
  simp [coeff_sum, coeff_const_mul, coeff_chi]
/-- Fourier inversion. -/
theorem sum_coeff_mul_chi (f : (ι → B) → ℝ) (x : ι → B) : ∑ S, coeff f S * chi S x = f x := by
  classical
  have point (y : ι → B) : ∑ S, f y * chi S y * chi S x = if y = x then f x * 2 ^ Fintype.card ι else 0 := by
    simp only [mul_assoc, ← mul_sum, sum_chi_mul_chi]
    split_ifs with h <;> simp [h]
  simp only [coeff, ← Law.ex_mul_const, ← Law.ex_sum, point]
  rw [Law.ex_ite, ← Law.mass_def, mass_unif]
  field_simp
  ring
theorem ext_coeff {f g : (ι → B) → ℝ} (h : ∀ S, coeff f S = coeff g S) : f = g :=
  funext fun x => by simp only [← sum_coeff_mul_chi f x, ← sum_coeff_mul_chi g x, h]
/-- The mean of `f` under any law, in terms of the means of the characters. -/
theorem ex_eq_sum_coeff (μ : Law (ι → B)) (f : (ι → B) → ℝ) : μ.ex f = ∑ S, coeff f S * μ.ex fun x => chi S x := by
  simp only [← Law.ex_const_mul, ← Law.ex_sum, sum_coeff_mul_chi]
/-- Plancherel's identity. -/
theorem plancherel (f g : (ι → B) → ℝ) : ∑ S, coeff f S * coeff g S = (unif (ι → B)).ex fun x => f x * g x := by
  conv_rhs => simp only [← sum_coeff_mul_chi g, mul_sum, mul_left_comm (f _), Law.ex_sum, Law.ex_const_mul]
  exact sum_congr rfl fun S _ => mul_comm _ _
/-- Parseval's identity. -/
theorem parseval (f : (ι → B) → ℝ) : ∑ S, coeff f S ^ 2 = (unif (ι → B)).ex fun x => f x ^ 2 := by
  simp only [sq, plancherel]
theorem sum_coeff_sq_le (f : (ι → B) → ℝ) (F : Finset (Finset ι)) :
    ∑ S ∈ F, coeff f S ^ 2 ≤ (unif (ι → B)).ex fun x => f x ^ 2 :=
  parseval f ▸ sum_le_sum_of_subset_of_nonneg (subset_univ F) fun _ _ _ => sq_nonneg _
theorem sum_coeff_sq_le_one {f : (ι → B) → ℝ} (h : ∀ x, |f x| ≤ 1) (F : Finset (Finset ι)) :
    ∑ S ∈ F, coeff f S ^ 2 ≤ 1 :=
  (sum_coeff_sq_le f F).trans (Law.ex_le_const _ fun x => (sq_le_one_iff_abs_le_one _).2 (h x))
theorem variance_eq [DecidableEq ι] (f : (ι → B) → ℝ) :
    (unif (ι → B)).variance f = ∑ S ∈ univ.erase ∅, coeff f S ^ 2 := by
  rw [Law.variance_eq, ← parseval, ← add_sum_erase _ _ (mem_univ ∅), coeff_empty, add_sub_cancel_left]
theorem coeff_chi_mul [DecidableEq ι] (f : (ι → B) → ℝ) (S T : Finset ι) :
    coeff (fun x => chi S x * f x) T = coeff f (symmDiff S T) :=
  Law.ex_congr _ fun x => by rw [← chi_mul_chi]; ring
/-- The coefficients of a product. -/
theorem coeff_mul [DecidableEq ι] (f g : (ι → B) → ℝ) (T : Finset ι) :
    coeff (fun x => f x * g x) T = ∑ S, coeff f S * coeff g (symmDiff S T) := by
  simp only [← coeff_chi_mul, ← coeff_const_mul, ← coeff_sum, ← mul_assoc, ← sum_mul, sum_coeff_mul_chi]

end Cube
