import Mathlib

/-!
# The corrector as a multilinear map (Section 8.2)

A word `x` is represented by its indicator vector `F`, which has a coordinate for each position and each symbol. The
output distribution of a corrector is then `T (F, …, F)` for a multilinear map `T`, which makes sense on all vectors.
This file says what we know about `T`, and `TreeWeights` obtains it from the decision trees.
-/

noncomputable section

namespace ThreeQueryLCC.Correctors

open Matrix
open Finset hiding card
open Fintype (card)
open Function (update)

variable {ι A : Type} [Fintype A] {q : ℕ} {δ ε : ℝ}

/-! ## The size of a vector -/

/-- The paper's `‖Y‖_{∞,1} ≤ y`: at each position, the total absolute value is at most `y`. -/
def SizeLE (Y : ι × A → ℝ) (y : ℝ) : Prop := ∀ p, ∑ a, |Y (p, a)| ≤ y

namespace SizeLE

variable {Y Y' : ι × A → ℝ} {y y' : ℝ}

theorem mono (h : SizeLE Y y) (le : y ≤ y') : SizeLE Y y' := fun p => (h p).trans le

theorem abs_le (h : SizeLE Y y) (v : ι × A) : |Y v| ≤ y :=
  (single_le_sum (f := fun a => |Y (v.1, a)|) (fun _ _ => abs_nonneg _) (mem_univ v.2)).trans (h v.1)

theorem nonneg [Nonempty ι] (h : SizeLE Y y) : 0 ≤ y :=
  (sum_nonneg fun _ _ => abs_nonneg _).trans (h (Classical.arbitrary ι))

theorem zero (hy : 0 ≤ y) : SizeLE (0 : ι × A → ℝ) y := fun _ => by simpa using hy

theorem one : SizeLE (fun _ : ι × A => 1) (card A) := fun _ => by simp

theorem add (h : SizeLE Y y) (h' : SizeLE Y' y') : SizeLE (Y + Y') (y + y') := fun p =>
  (sum_le_sum fun _ _ => abs_add_le _ _).trans (sum_add_distrib.trans_le (add_le_add (h p) (h' p)))

theorem smul (h : SizeLE Y y) {c : ℝ} (hc : 0 ≤ c) : SizeLE (c • Y) (c * y) := fun p => by
  simpa [abs_mul, abs_of_nonneg hc, ← mul_sum] using mul_le_mul_of_nonneg_left (h p) hc

theorem sub (h : SizeLE Y y) (h' : SizeLE Y' y') : SizeLE (Y - Y') (y + y') :=
  sub_eq_add_neg Y Y' ▸ h.add fun p => by simpa using h' p

end SizeLE

/-- The vector `F` of a word. -/
def indicator [DecidableEq A] (x : ι → A) (v : ι × A) : ℝ := if x v.1 = v.2 then 1 else 0

theorem sizeLE_indicator [DecidableEq A] (x : ι → A) : SizeLE (indicator x) 1 := fun p => by
  simp [indicator, apply_ite (abs : ℝ → ℝ)]

theorem sizeLE_single [DecidableEq ι] [DecidableEq A] (j : ι × A) : SizeLE (Pi.single j 1) 1 := fun p => by
  by_cases h : p = j.1 <;> simp [Pi.single_apply, apply_ite (abs : ℝ → ℝ), Prod.ext_iff, h]

/-! ## Changing one factor at a time -/

/-- The list that follows `a` before the index `h`, and `b` from there on. -/
def hybrid {α : Type} (a b : Fin q → α) (h k : Fin q) : α := if k < h then a k else b k

theorem hybrid_apply {α : Type} (Y Y' : Fin q → α → ℝ) (π : Fin q → α) (h k : Fin q) :
    hybrid Y Y' h k (π k) = hybrid (fun k => Y k (π k)) (fun k => Y' k (π k)) h k := by
  unfold hybrid
  split_ifs <;> rfl

theorem sizeLE_hybrid {Y Y' : Fin q → ι × A → ℝ} {y y' : Fin q → ℝ} (hY : ∀ k, SizeLE (Y k) (y k))
    (hY' : ∀ k, SizeLE (Y' k) (y' k)) (h k : Fin q) : SizeLE (hybrid Y Y' h k) (hybrid y y' h k) := by
  unfold hybrid
  split_ifs
  exacts [hY k, hY' k]

theorem sizeLE_update {Y : Fin q → ι × A → ℝ} {y : Fin q → ℝ} (hY : ∀ k, SizeLE (Y k) (y k)) {v : ι × A → ℝ} {c : ℝ}
    (hv : SizeLE v c) (h k : Fin q) : SizeLE (update Y h v k) (update y h c k) := by
  by_cases e : k = h <;> simp [e, hv, hY]

theorem prod_comp_update {α : Type} {s : Finset (Fin q)} {h : Fin q} (mem : h ∈ s) (φ : Fin q → α → ℝ) (Y : Fin q → α)
    (v : α) : ∏ k ∈ s, φ k (update Y h v k) = φ h v * ∏ k ∈ s.erase h, φ k (Y k) := by
  simp only [Function.apply_update φ, prod_update_of_mem mem, erase_eq]

/-- The difference of two products, with the factors changed one at a time. -/
theorem prod_sub_prod (s : Finset (Fin q)) (a b : Fin q → ℝ) :
    ∏ k ∈ s, b k - ∏ k ∈ s, a k = ∑ h ∈ s, (b h - a h) * ∏ k ∈ s.erase h, hybrid a b h k := by
  have ordered := prod_sub_ordered s b fun k => b k - a k
  simp only [sub_sub_cancel] at ordered
  simp only [ordered, sub_sub_cancel, hybrid, prod_ite, mul_assoc]
  exact sum_congr rfl fun h _ => by congr 3 <;> grind

/-! ## The multilinear map -/

variable [Fintype ι]

/-- The multilinear map of a `δ`-smooth corrector. -/
structure SmoothMap (q : ℕ) (δ : ℝ) (ι A : Type) [Fintype ι] [Fintype A] where
  /-- `weight (i, a) π` is the probability that the tree for position `i` has a path with the queries and answers `π`
  and the output `a`. -/
  weight : ι × A → (Fin q → ι × A) → ℝ
  nonneg : ∀ v π, 0 ≤ weight v π
  /-- Sizes multiply along the paths of a tree. -/
  total : ∀ {Y : Fin q → ι × A → ℝ} {y : Fin q → ℝ}, (∀ k, SizeLE (Y k) (y k)) →
    ∀ i, ∑ a, ∑ π, weight (i, a) π * ∏ k, |Y k (π k)| ≤ ∏ k, y k
  /-- If one argument is concentrated at the position `p`, then only the trees that contain `p` contribute. -/
  smooth : ∀ {Y : Fin q → ι × A → ℝ} {y : Fin q → ℝ}, (∀ k, SizeLE (Y k) (y k)) → ∀ h p, (∀ v, v.1 ≠ p → Y h v = 0) →
    ∀ i, ∑ a, ∑ π, weight (i, a) π * ∏ k, |Y k (π k)| ≤ (∏ k, y k) / (δ * card ι)

namespace SmoothMap

variable (T : SmoothMap q δ ι A)

/-- The vector `T (Y 0, …, Y (q - 1))`. -/
def eval (Y : Fin q → ι × A → ℝ) (v : ι × A) : ℝ := ∑ π, T.weight v π * ∏ k, Y k (π k)

theorem abs_eval_le (Y : Fin q → ι × A → ℝ) (v : ι × A) : |T.eval Y v| ≤ ∑ π, T.weight v π * ∏ k, |Y k (π k)| :=
  (abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul, abs_prod, abs_of_nonneg (T.nonneg _ _)])

/-- Inequality (8.1). -/
theorem sizeLE_eval {Y : Fin q → ι × A → ℝ} {y : Fin q → ℝ} (hY : ∀ k, SizeLE (Y k) (y k)) :
    SizeLE (T.eval Y) (∏ k, y k) := fun i => (sum_le_sum fun _ _ => T.abs_eval_le _ _).trans (T.total hY i)

variable [DecidableEq A]

/-- On the word `x`, the corrector has error at most `ε`. -/
def Corrects (ε : ℝ) (x : ι → A) : Prop := ∀ i, 1 - ε ≤ T.eval (fun _ => indicator x) (i, x i)

/-- Equation (8.2): with `λ = 1 / (1 - ε)`, the vector `F - λ T (F, …, F)` has size `λ ε`. -/
theorem sizeLE_defect {x : ι → A} (h : T.Corrects ε x) (hε : ε < 1) :
    SizeLE (indicator x - (1 - ε)⁻¹ • T.eval fun _ => indicator x) ((1 - ε)⁻¹ * ε) := fun i => by
  have pos : 0 < 1 - ε := by linarith
  have le (a : A) : indicator x (i, a) ≤ (1 - ε)⁻¹ * T.eval (fun _ => indicator x) (i, a) := by
    rw [le_inv_mul_iff₀ pos]
    by_cases e : x i = a
    · rw [indicator, ite_eq_left e, mul_one, ← e]
      exact h i
    · rw [indicator, ite_eq_right e, mul_zero]
      exact sum_nonneg fun π _ => mul_nonneg (T.nonneg _ _) (prod_nonneg fun k _ => by unfold indicator; positivity)
  have total := (sum_le_sum fun a _ => le_abs_self _).trans (T.sizeLE_eval (fun _ => sizeLE_indicator x) i)
  calc _ = ∑ a, ((1 - ε)⁻¹ * T.eval (fun _ => indicator x) (i, a) - indicator x (i, a)) :=
        sum_congr rfl fun a _ => (abs_sub_comm _ _).trans (abs_of_nonneg (sub_nonneg.2 (le a)))
    _ = (1 - ε)⁻¹ * ∑ a, T.eval (fun _ => indicator x) (i, a) - 1 := by
        rw [sum_sub_distrib, mul_sum]
        simp [indicator]
    _ ≤ (1 - ε)⁻¹ * 1 - 1 := by gcongr; simpa using total
    _ = _ := by field_simp; ring

variable [DecidableEq ι]

/-- The matrix of the linear map `v ↦ T (Y 0, …, v, …, Y (q - 1))`, with `v` in the place `h`. -/
def slot (h : Fin q) (Y : Fin q → ι × A → ℝ) : Matrix (ι × A) (ι × A) ℝ :=
  of fun i j => ∑ π, if π h = j then T.weight i π * ∏ k ∈ univ.erase h, Y k (π k) else 0

theorem slot_mulVec_apply (h : Fin q) (Y : Fin q → ι × A → ℝ) (v : ι × A → ℝ) (i : ι × A) :
    (T.slot h Y *ᵥ v) i = ∑ π, T.weight i π * (v (π h) * ∏ k ∈ univ.erase h, Y k (π k)) := by
  simp only [slot, mulVec, dotProduct, of_apply, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun π _ => by simp; ring

theorem slot_mulVec (h : Fin q) (Y : Fin q → ι × A → ℝ) (v : ι × A → ℝ) : T.slot h Y *ᵥ v = T.eval (update Y h v) :=
  funext fun i => (T.slot_mulVec_apply h Y v i).trans
    (sum_congr rfl fun π _ => by rw [prod_comp_update (mem_univ h) fun k (Y : ι × A → ℝ) => Y (π k)])

theorem eval_sub_eval (Y Y' : Fin q → ι × A → ℝ) :
    T.eval Y' - T.eval Y = ∑ h, T.slot h (hybrid Y Y' h) *ᵥ (Y' h - Y h) := by
  funext i
  simp only [Finset.sum_apply, slot_mulVec_apply, Pi.sub_apply, eval, ← sum_sub_distrib, ← mul_sub, prod_sub_prod,
    mul_sum, hybrid_apply]
  exact sum_comm

end SmoothMap

end ThreeQueryLCC.Correctors
