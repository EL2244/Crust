import Mathlib
import Shared.Probability.Basic
import Shared.Probability.Fourier.Cube
import Shared.Complexity.Math.F2

/-!
# Fourier analysis on a vector space over F₂

The characters are the signs `(-1) ^ y x` of the linear forms `y`. We need two consequences of their orthogonality: a
step of small bias is a step in an expander, and a function that passes the affine test is close to an affine function.
-/

noncomputable section

namespace MinimumBisection

open Finset

/-- The linear forms over F₂. -/
abbrev Form (G : Type) [AddCommGroup G] [Module (ZMod 2) G] : Type := Module.Dual (ZMod 2) G

variable {G : Type} [AddCommGroup G]

/-- The averaging operator of a random step. -/
def average (ν : Law G) (f : G → ℝ) (x : G) : ℝ := ν.ex fun z => f (x + z)

theorem ex_add_right [Finite G] (f : G → ℝ) (z : G) : ((unif G).ex fun x => f (x + z)) = (unif G).ex f :=
  ex_unif_comp (law_add_right z) f

theorem ex_add_left [Finite G] (f : G → ℝ) (z : G) : ((unif G).ex fun x => f (z + x)) = (unif G).ex f :=
  ex_unif_comp (law_add_left z) f

variable [Module (ZMod 2) G]

/-- Every nontrivial character has mean at most `η` in absolute value. -/
def HasBiasLE (ν : Law G) (η : ℝ) : Prop := ∀ y : Form G, y ≠ 0 → |ν.ex fun z => bitSign (y z)| ≤ η

open Classical in
theorem sum_character [Fintype G] (y : Form G) : ∑ x, bitSign (y x) = if y = 0 then (Nat.card G : ℝ) else 0 := by
  let χ : AddChar G ℝ := ⟨fun x => bitSign (y x), by simp, by simp [bitSign_add]⟩
  have zero : χ = 0 ↔ y = 0 := by
    simp only [DFunLike.ext_iff]
    exact forall_congr' fun x => bitSign_injective.eq_iff' bitSign_zero
  exact χ.sum_eq_ite.trans (by simp [zero])

variable [Finite G]

instance : Fintype (Form G) := @Fintype.ofFinite _ (DFunLike.finite _)

theorem card_form : Nat.card (Form G) = Nat.card G := Nat.card_congr (Module.finBasis (ZMod 2) G).toDualEquiv.symm

theorem ex_character {y : Form G} (h : y ≠ 0) : ((unif G).ex fun x => bitSign (y x)) = 0 := by
  have := Fintype.ofFinite G
  rw [ex_unif, sum_character, ite_eq_right h, zero_div]

/-- A nonzero linear form is 1 at half of the points. -/
theorem pr_form_eq_one {y : Form G} (h : y ≠ 0) : ((unif G).pr fun x => y x = 1) = 1 / 2 := by
  linarith [ex_character h, (unif G).ex_bitSign y]

/-- A Fourier coefficient. -/
def fourier (f : G → ℝ) (y : Form G) : ℝ := (unif G).ex fun x => f x * bitSign (y x)

/-- The characters are eigenfunctions of every averaging operator. -/
theorem fourier_average (ν : Law G) (f : G → ℝ) (y : Form G) :
    fourier (average ν f) y = (ν.ex fun z => bitSign (y z)) * fourier f y := by
  simp only [fourier, average, ← Law.ex_mul_const]
  rw [Law.ex_comm]
  refine ν.ex_congr fun z => ?_
  rw [← ex_add_right (fun x => f x * bitSign (y x)) z, ← Law.ex_const_mul]
  refine Law.ex_congr _ fun x => ?_
  rw [map_add, bitSign_add]
  linear_combination (-(f (x + z) * bitSign (y x))) * bitSign_mul_self (y z)

open Classical in
theorem sum_over_characters (x : G) : ∑ y : Form G, bitSign (y x) = if x = 0 then (Nat.card G : ℝ) else 0 := by
  simpa only [Module.eval_apply_eq_zero_iff, Module.Dual.eval_apply, card_form] using
    sum_character (Module.Dual.eval (ZMod 2) G x)

theorem fourier_inversion (f : G → ℝ) (x : G) : ∑ y, fourier f y * bitSign (y x) = f x := by
  have := Fintype.ofFinite G
  classical
  simp only [fourier, ← Law.ex_mul_const, ← Law.ex_sum, mul_assoc, ← mul_sum, ← bitSign_sub, ← map_sub,
    sum_over_characters, sub_eq_zero]
  simp [ex_unif]

theorem parseval (f : G → ℝ) : ∑ y, fourier f y ^ 2 = (unif G).ex fun x => f x ^ 2 := calc
  _ = (unif G).ex fun x => ∑ y, fourier f y * (f x * bitSign (y x)) := by
    simp only [Law.ex_sum, Law.ex_const_mul, sq, fourier]
  _ = _ := Law.ex_congr _ fun x => by simp only [mul_left_comm _ (f x), ← mul_sum, fourier_inversion, sq]

/-- **Inequality (6.1).** Averaging over a step of bias `η` shrinks the variance by a factor `η²`. -/
theorem HasBiasLE.variance_average_le {ν : Law G} {η : ℝ} (h : HasBiasLE ν η) {σ : G → ℝ} (mean : (unif G).ex σ = 0) :
    ((unif G).ex fun x => average ν σ x ^ 2) ≤ η ^ 2 * (unif G).ex fun x => σ x ^ 2 := by
  rw [← parseval, ← parseval, mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [fourier_average, mul_pow]
  by_cases hy : y = 0
  · simp [hy, fourier, mean]
  · exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (h y hy)).1 (abs_le.1 (h y hy)).2) (sq_nonneg _)

theorem ex_affine_test (f : G → ℝ) :
    ((unif G).ex fun p => (unif G).ex fun p' => (unif G).ex fun p'' => f p * f p' * f p'' * f (p + p' + p'')) =
      ∑ y, fourier f y ^ 4 := by
  have expand (p p' p'' : G) : f p * f p' * f p'' * f (p + p' + p'') =
      ∑ y, fourier f y * (f p * bitSign (y p)) * (f p' * bitSign (y p')) * (f p'' * bitSign (y p'')) := by
    rw [← fourier_inversion f (p + p' + p''), mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [map_add, bitSign_add]
    ring
  have fold (y : Form G) (c : ℝ) : ((unif G).ex fun p => c * (f p * bitSign (y p))) = c * fourier f y :=
    Law.ex_const_mul ..
  simp only [expand, Law.ex_sum, fold, Law.ex_mul_const]
  exact sum_congr rfl fun y _ => by ring

/-- **The affine test.** A function fails it with probability at least its distance from some affine function. -/
theorem exists_affine_close (A : G → ZMod 2) : ∃ (y : Form G) (b : ZMod 2),
    ((unif G).pr fun p => A p ≠ y p + b) ≤
      (unif G).ex fun p => (unif G).ex fun p' => (unif G).pr fun p'' => A p + A p' + A p'' + A (p + p' + p'') = 1 := by
  let f (p : G) := bitSign (A p)
  -- Take the affine function that correlates best with `A`.
  obtain ⟨⟨y, b⟩, -, best⟩ :=
    exists_max_image univ (fun l : Form G × ZMod 2 => fourier f l.1 * bitSign l.2) ⟨(0, 0), mem_univ _⟩
  have total : ∑ z, fourier f z ^ 2 = 1 := by simp [parseval, f]
  have fourth : ∑ z, fourier f z ^ 4 ≤ fourier f y * bitSign b := by
    rw [← mul_one (_ * _), ← total, mul_sum]
    refine sum_le_sum fun z _ => ?_
    have small : |fourier f z| ≤ 1 := Law.abs_ex_le_const _ fun p => by simp [f, abs_mul]
    have le : |fourier f z| ≤ fourier f y * bitSign b :=
      abs_le'.2 ⟨by simpa using best (z, 0) (mem_univ _), by simpa using best (z, 1) (mem_univ _)⟩
    calc fourier f z ^ 4 = |fourier f z| * |fourier f z| * fourier f z ^ 2 := by rw [abs_mul_abs_self]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _) small).trans le) (sq_nonneg _)
  have distance : fourier f y * bitSign b = 1 - 2 * (unif G).pr fun p => A p ≠ y p + b := by
    simp only [fourier, f, ← Law.ex_mul_const, ← bitSign_add, add_assoc]
    simp only [Law.ex_bitSign, Complexity.F2.add_eq_one_iff]
  rw [← ex_affine_test, distance] at fourth
  simp only [f, ← bitSign_add, Law.ex_bitSign, Law.ex_sub, Law.ex_const, Law.ex_const_mul] at fourth
  exact ⟨y, b, by linarith⟩

end MinimumBisection
