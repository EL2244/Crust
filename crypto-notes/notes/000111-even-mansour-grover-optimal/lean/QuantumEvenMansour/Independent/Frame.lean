import Shared.Quantum.Permutation.Kim
import QuantumEvenMansour.Basic.Points

/-! # Kim's embedding as a frame

For independent round keys the attacker makes far more than √N queries, so we use the exact parts (a) and (b) of Kim's
embedding W (Lemma 6.4). Since W is an isometry, the real and imaginary parts of its rows form a tight frame: they expand
every function of a permutation, just as an orthonormal basis would. -/

noncomputable section
namespace QuantumEvenMansour.Independent
open Equiv Finset
open Fintype (card)
open scoped BigOperators

section Tight
variable {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Fintype ι] {e : ι → Ω → ℝ}

/-- The functions `e i` form a tight frame. -/
def IsTight (e : ι → Ω → ℝ) : Prop := ∀ ω ω', ∑ i, e i ω * e i ω' = if ω = ω' then (card Ω : ℝ) else 0

/-- So do their products, with one factor for each round. -/
theorem IsTight.pi (h : IsTight e) (ρ : Type) [Fintype ρ] [DecidableEq ρ] :
    IsTight fun (I : ρ → ι) (P : ρ → Ω) => ∏ c, e (I c) (P c) := fun P P' => by
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum fun c i => e i (P c) * e i (P' c), prod_congr rfl fun c _ => h (P c) (P' c)]
  simp [Fintype.prod_ite_zero, funext_iff]

/-- The coefficients of a function. -/
def coefficient (e : ι → Ω → ℝ) (f : Ω → ℝ) (i : ι) : ℝ := 𝔼 ω : Ω, f ω * e i ω

theorem IsTight.expansion (h : IsTight e) (f : Ω → ℝ) (ω : Ω) : ∑ i, coefficient e f i * e i ω = f ω := by
  have : Nonempty Ω := ⟨ω⟩
  simp only [coefficient, expect_mul]
  rw [← expect_sum_comm, ← expect_boole_mul' f ω]
  exact expect_congr rfl fun ω' _ => by simp only [mul_assoc, ← mul_sum, h ω' ω, mul_comm _ (f ω')]

omit [DecidableEq Ω] in
theorem sum_mul_coefficient (g : ι → ℝ) (f : Ω → ℝ) : ∑ i, g i * coefficient e f i = 𝔼 ω : Ω, f ω * ∑ i, g i * e i ω := by
  simp only [coefficient, mul_sum, expect_sum_comm, mul_left_comm (f _), ← mul_expect]

theorem IsTight.parseval (h : IsTight e) (f : Ω → ℝ) : ∑ i, coefficient e f i ^ 2 = 𝔼 ω : Ω, f ω ^ 2 := by
  simp only [sq, sum_mul_coefficient, h.expansion]

theorem IsTight.expect_sq_le (h : IsTight e) (g : ι → ℝ) : 𝔼 ω : Ω, (∑ i, g i * e i ω) ^ 2 ≤ ∑ i, g i ^ 2 := by
  have inner := sum_mul_coefficient (e := e) g fun ω => ∑ i, g i * e i ω
  have parseval := h.parseval fun ω => ∑ i, g i * e i ω
  generalize coefficient e (fun ω => ∑ i, g i * e i ω) = a at inner parseval
  have : ∑ i, 2 * (g i * a i) ≤ ∑ i, (g i ^ 2 + a i ^ 2) := sum_le_sum fun i _ => by linarith [sq_nonneg (g i - a i)]
  rw [← mul_sum, sum_add_distrib] at this
  simp only [← sq] at inner
  linarith

end Tight

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A tight frame for the functions of one permutation, with two members for each table. -/
structure IsFrame (e : Table X × Bool → Perm X → ℝ) : Prop where
  tight : IsTight e
  /-- A member does not notice a relabelling of the inputs that its table has not recorded. -/
  relabel : ∀ I (P α : Perm X), (∀ a ∈ I.1, α a.1 = a.1) → e I (P * α) = e I P
  /-- It is orthogonal to the indicator of any smaller table. -/
  orthogonal : ∀ I (J : Table X), #J < #I.1 → 𝔼 P : Perm X, (if Extends P J then 1 else 0) * e I P = 0

open Shared.Quantum Shared.Quantum.IdealOracle in
theorem exists_frame (X : Type) [Fintype X] [DecidableEq X] : ∃ e : Table X × Bool → Perm X → ℝ, IsFrame e := by
  obtain ⟨kim, -, relabel⟩ := exists_permutation_embedding X
  refine ⟨fun I P => √(card (Perm X)) * if I.2 then (kim.W I.1 P).re else (kim.W I.1 P).im, fun P P' => ?_,
    fun I P α fixed => ?_, fun I J smaller => ?_⟩
  · have isometry : (∑ I, star (kim.W I P) * kim.W I P').re = (if P = P' then 1 else 0 : ℂ).re :=
      congrArg Complex.re (congrFun (congrFun kim.isIsometry P) P')
    have root : √(card (Perm X)) * √(card (Perm X)) = card (Perm X) := Real.mul_self_sqrt (by positivity)
    calc _ = √(card (Perm X)) * √(card (Perm X)) * (∑ I, star (kim.W I P) * kim.W I P').re := by
          rw [Fintype.sum_prod_type, Complex.re_sum, mul_sum]
          refine sum_congr rfl fun I _ => ?_
          have : (star (kim.W I P) * kim.W I P').re =
            (kim.W I P).re * (kim.W I P').re + (kim.W I P).im * (kim.W I P').im := by simp
          simp only [Fintype.sum_bool, this, ite_true, Bool.false_eq_true, ite_false]
          ring
      _ = _ := by rw [root, isometry]; split_ifs <;> simp
  · have same : relabelEntries α 1 I.1 = I.1 := by
      rw [relabelEntries, map_eq_image]
      refine Eq.trans (image_congr (g := id) fun a ha => ?_) image_id
      exact Prod.ext (fixed a ha) rfl
    have := relabel α 1 I.1 (P * α)
    rw [same, one_mul, mul_inv_cancel_right] at this
    simp only [this]
  · have zero : ∑ P, kim.W I.1 P * (permutation X).completions J P = 0 := by_contra fun h =>
      smaller.not_ge (kim.size #J _ (Submodule.subset_span ⟨J, le_rfl, rfl⟩) I.1 h)
    have indicator (P : Perm X) : (permutation X).completions J P = ((if Extends P J then 1 else 0 : ℝ) : ℂ) := by
      by_cases h : Extends P J
      · rw [ite_eq_left h, completions, ite_eq_left (show (permutation X).Contains P J from h), Complex.ofReal_one]
      · rw [ite_eq_right h, completions, ite_eq_right (show ¬(permutation X).Contains P J from h), Complex.ofReal_zero]
    have re := congrArg Complex.re zero
    have im := congrArg Complex.im zero
    simp only [indicator, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, zero_add, Complex.zero_re, Complex.zero_im] at re im
    have reorder (a b c : ℝ) : a * (b * c) = b * (c * a) := by ring
    rw [expect_congr rfl fun P _ => reorder _ _ _, ← mul_expect, Fintype.expect_eq_sum_div_card]
    cases I.2
    · simp only [Bool.false_eq_true, ite_false, im, zero_div, mul_zero]
    · simp only [ite_true, re, zero_div, mul_zero]

end QuantumEvenMansour.Independent
