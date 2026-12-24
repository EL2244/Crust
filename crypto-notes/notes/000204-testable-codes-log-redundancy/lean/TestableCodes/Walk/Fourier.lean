import Shared.Probability.Fourier.Cube
import TestableCodes.Words

/-!
# Fourier analysis on the space of checks

The characters of a finite vector space `V` over `F₂` are the functions `χ_w (f) = (-1) ^ w (f)`, which we write
`bitSign (w f)`, for the linear functionals `w` on `V`. They are an orthonormal basis of the real functions on `V`, and
they are eigenvectors of every walk whose steps add a random vector.
-/

noncomputable section

namespace TestableCodes.Walk
open Finset Module

variable {V : Type} [AddCommGroup V] [Module F₂ V] [Finite V]

scoped instance fintypeDual : Fintype (Dual F₂ V) :=
  have : Finite (Dual F₂ V) := .of_injective _ DFunLike.coe_injective
  .ofFinite _

/-! ## The characters -/

open Classical in
theorem orthonormal (w w' : Dual F₂ V) :
    ((unif V).ex fun f => bitSign (w f) * bitSign (w' f)) = if w = w' then 1 else 0 := by
  split_ifs with same
  · simp [same]
  obtain ⟨f, ne⟩ := DFunLike.ne_iff.1 same
  let χ : AddChar V ℝ :=
    ⟨fun f => bitSign (w f) * bitSign (w' f), by simp, fun _ _ => by simp only [map_add, bitSign_add]; ring⟩
  have nontrivial : χ ≠ 1 := AddChar.ne_one_iff.2 ⟨f, by norm_num [χ, bitSign_mul_bitSign, ne]⟩
  have := Fintype.ofFinite V
  rw [ex_unif, div_eq_zero_iff]
  exact .inl (χ.sum_eq_zero_of_ne_one nontrivial)

theorem card_dual : Nat.card (Dual F₂ V) = Nat.card V := Nat.card_congr (finBasis F₂ V).toDualEquiv.symm.toEquiv

open Classical in
/-- The other orthogonality relation, with a sum over the characters, is the first one for the dual space. -/
theorem sum_bitSign_mul_bitSign (f f' : V) :
    ∑ w : Dual F₂ V, bitSign (w f) * bitSign (w f') = if f = f' then (Nat.card V : ℝ) else 0 := by
  have dual := orthonormal (Dual.eval F₂ V f) (Dual.eval F₂ V f')
  simp only [Dual.eval_apply, (eval_apply_injective F₂).eq_iff] at dual
  simp [sum_eq_card_mul_ex_unif, dual, ← card_dual (V := V)]

/-! ## Coefficients -/

/-- The Fourier coefficient `Â (w)`. -/
def coeff (A : V → ℝ) (w : Dual F₂ V) : ℝ := (unif V).ex fun f => A f * bitSign (w f)

variable (A B : V → ℝ)

@[simp] theorem coeff_zero : coeff A 0 = (unif V).ex A := by simp [coeff]

/-- Every function is the sum of its Fourier series. -/
theorem sum_coeff_mul (f : V) : ∑ w, coeff A w * bitSign (w f) = A f := by
  classical
  have := Fintype.ofFinite V
  simp only [coeff, ← Law.ex_mul_const, ← Law.ex_sum, mul_assoc, ← mul_sum, sum_bitSign_mul_bitSign]
  simp [ex_unif]

theorem plancherel : ((unif V).ex fun f => A f * B f) = ∑ w, coeff A w * coeff B w := by
  simp only [← sum_coeff_mul A, sum_mul, Law.ex_sum, mul_assoc, Law.ex_const_mul]
  simp only [coeff, mul_comm]

theorem parseval : ∑ w, coeff A w ^ 2 = (unif V).ex fun f => A f ^ 2 := by simp only [sq, plancherel]

theorem sum_coeff_sq_le_one {A : V → ℝ} (bounded : ∀ f, A f ∈ Set.Icc 0 1) : ∑ w, coeff A w ^ 2 ≤ 1 := by
  rw [parseval]
  exact Law.ex_le_const _ fun f => pow_le_one₀ (bounded f).1 (bounded f).2

/-! ## Parts of the Fourier series -/

open Classical in
/-- The sum of the terms of `A` with the property `p`. -/
def part (p : Dual F₂ V → Prop) (f : V) : ℝ := ∑ w, (if p w then coeff A w else 0) * bitSign (w f)

open Classical in
/-- The **Fourier weight** of `A` on the characters with the property `p`. -/
def fourierWeight (p : Dual F₂ V → Prop) : ℝ := ∑ w, coeff A w ^ 2 * if p w then 1 else 0

variable (p : Dual F₂ V → Prop)

theorem part_eq [DecidablePred p] (f : V) : part A p f = ∑ w with p w, coeff A w * bitSign (w f) := by
  rw [sum_filter]
  exact sum_congr rfl fun w _ => by by_cases h : p w <;> simp [h]

theorem fourierWeight_eq [DecidablePred p] : fourierWeight A p = ∑ w with p w, coeff A w ^ 2 := by
  rw [sum_filter]
  exact sum_congr rfl fun w _ => by by_cases h : p w <;> simp [h]

theorem fourierWeight_nonneg : 0 ≤ fourierWeight A p := by
  classical
  exact fourierWeight_eq A p ▸ sum_nonneg fun _ _ => sq_nonneg _

theorem sub_part (f : V) : A f - part A p f = part A (¬p ·) f := by
  classical
  rw [part_eq, part_eq, sub_eq_iff_eq_add', sum_filter_add_sum_filter_not, sum_coeff_mul]

theorem coeff_part (w : Dual F₂ V) [Decidable (p w)] : coeff (part A p) w = if p w then coeff A w else 0 := by
  classical
  rw [coeff]
  simp only [part, sum_mul, Law.ex_sum, mul_assoc, Law.ex_const_mul, orthonormal]
  by_cases h : p w <;> simp [h]

theorem part_part (p' : Dual F₂ V → Prop) : part (part A p) p' = part A fun w => p w ∧ p' w := by
  classical
  exact funext fun f => sum_congr rfl fun w _ => by by_cases h : p w <;> simp [coeff_part, h]

theorem ex_mul_part : ((unif V).ex fun f => A f * part A p f) = fourierWeight A p := by
  classical
  simp [plancherel, coeff_part, fourierWeight, sq]

theorem ex_part_sq : ((unif V).ex fun f => part A p f ^ 2) = fourierWeight A p := by
  classical
  simp +contextual [plancherel, coeff_part, fourierWeight, sq]

theorem ex_fourierWeight {α : Type} (μ : Law α) (p : α → Dual F₂ V → Prop) :
    (μ.ex fun a => fourierWeight A (p a)) = ∑ w, coeff A w ^ 2 * μ.pr (p · w) := by
  simp only [fourierWeight, Law.ex_sum, Law.ex_const_mul, Law.pr]

/-- If a multiplier `g ≤ 1` is small outside `p`, then little survives it beyond the Fourier weight on `p`. -/
theorem sum_coeff_sq_mul_le {g : Dual F₂ V → ℝ} {c : ℝ} (hc : 0 ≤ c) (le_one : ∀ w, g w ≤ 1)
    (small : ∀ w, ¬p w → g w ≤ c) : ∑ w, coeff A w ^ 2 * g w ≤ fourierWeight A p + (∑ w, coeff A w ^ 2) * c := by
  simp only [fourierWeight, sum_mul, ← sum_add_distrib, ← mul_add]
  refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  split_ifs with h
  exacts [by linarith [le_one w], by linarith [small w h]]

/-! ## Adding noise -/

variable (𝒟 : Law V)

/-- The **noise operator** `T` of a law on `V`. -/
def smooth (𝒟 : Law V) (A : V → ℝ) (f : V) : ℝ := 𝒟.ex fun c => A (f + c)

/-- The eigenvalue of the noise operator on the character `χ_w`. -/
def eigenvalue (w : Dual F₂ V) : ℝ := 𝒟.ex fun c => bitSign (w c)

/-- The **noise stability** `⟨A, T A⟩`, which is the left side of Theorem 8.1 (c). -/
def stability (𝒟 : Law V) (A : V → ℝ) : ℝ := (unif V).ex fun f => 𝒟.ex fun c => A f * A (f + c)

theorem eigenvalue_sq_le_one (w : Dual F₂ V) : eigenvalue 𝒟 w ^ 2 ≤ 1 := (𝒟.ex_sq_le _).trans_eq (by simp)

theorem eigenvalue_le_one (w : Dual F₂ V) : eigenvalue 𝒟 w ≤ 1 :=
  𝒟.ex_le_const fun _ => (le_abs_self _).trans (abs_bitSign _).le

/-- The noise operator multiplies each Fourier coefficient by its eigenvalue. -/
theorem coeff_smooth (w : Dual F₂ V) : coeff (smooth 𝒟 A) w = coeff A w * eigenvalue 𝒟 w := by
  rw [eigenvalue, ← Law.ex_const_mul]
  simp only [coeff, smooth, ← Law.ex_mul_const]
  refine (Law.ex_comm _ _ _).trans (𝒟.ex_congr fun c => ?_)
  rw [← ex_unif_comp (law_add_right c) fun f => A f * bitSign (w f) * bitSign (w c)]
  simp [bitSign_add, mul_assoc]

theorem ex_smooth : (unif V).ex (smooth 𝒟 A) = (unif V).ex A := by simpa [eigenvalue] using coeff_smooth A 𝒟 0

theorem smooth_mem_Icc {A : V → ℝ} (bounded : ∀ f, A f ∈ Set.Icc 0 1) (f : V) : smooth 𝒟 A f ∈ Set.Icc 0 1 :=
  ⟨𝒟.ex_nonneg _ fun _ => (bounded _).1, 𝒟.ex_le_const fun _ => (bounded _).2⟩

theorem stability_eq : stability 𝒟 A = ∑ w, coeff A w ^ 2 * eigenvalue 𝒟 w := by
  simpa only [stability, smooth, Law.ex_const_mul, coeff_smooth, sq, mul_assoc] using plancherel A (smooth 𝒟 A)

end TestableCodes.Walk
