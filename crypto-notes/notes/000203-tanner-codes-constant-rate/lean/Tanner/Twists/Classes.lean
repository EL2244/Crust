import Mathlib

/-!
# Sets that nearly fill the classes that they meet

The classes of an equivalence relation will be the cosets of a subgroup, or their lifts to a covering. If a set `X`
nearly fills every class that it meets, then extending a function from `X` to those classes adds little to its norm.
-/

noncomputable section

namespace Tanner.Twists
open Finset Classical

variable {Y T : Type} {r : Y → Y → Prop} {θ : ℝ} {X : Set Y}

/-- The real functions that are constant on each class of `r`. -/
def constantOn (r : Y → Y → Prop) : Submodule ℝ (Y → ℝ) where
  carrier := {f | ∀ y y', r y y' → f y = f y'}
  zero_mem' _ _ _ := rfl
  add_mem' hf hg y y' h := congrArg₂ (· + ·) (hf y y' h) (hg y y' h)
  smul_mem' c _ hf y y' h := congrArg (c • ·) (hf y y' h)

/-- `X` has density at least `1 - θ` in every class that it meets. -/
def NearlyFills (r : Y → Y → Prop) (θ : ℝ) (X : Set Y) : Prop :=
  ∀ y ∈ X, (1 - θ) * {y' | r y y'}.ncard ≤ {y' | r y y' ∧ y' ∈ X}.ncard

/-- The indicator function. -/
abbrev ind (X : Set Y) : Y → ℝ := X.indicator fun _ => 1

/-! ## Classes that are lines -/

/-- `y'` lies on the line through `y`. -/
def Along (line : Y → T → Y) (y y' : Y) : Prop := ∃ t, line y t = y'

theorem equivalence_along [AddGroup T] {line : Y → T → Y} (zero : ∀ y, line y 0 = y)
    (add : ∀ y t t', line (line y t) t' = line y (t + t')) : Equivalence (Along line) where
  refl y := ⟨0, zero y⟩
  symm := fun ⟨t, h⟩ => ⟨-t, by rw [← h, add, add_neg_cancel, zero]⟩
  trans := fun ⟨t, h⟩ ⟨t', h'⟩ => ⟨t + t', by rw [← add, h, h']⟩

theorem nearlyFills_along [Fintype T] {line : Y → T → Y} (injective : ∀ y, (line y).Injective)
    (h : ∀ y ∈ X, (1 - θ) * Fintype.card T ≤ {t | line y t ∈ X}.ncard) : NearlyFills (Along line) θ X := fun y hy => by
  have whole : {y' | Along line y y'} = Set.range (line y) := rfl
  have inside : {y' | Along line y y' ∧ y' ∈ X} = line y '' {t | line y t ∈ X} :=
    Set.ext fun y' => ⟨by rintro ⟨⟨t, rfl⟩, h⟩; exact ⟨t, h, rfl⟩, by rintro ⟨t, h, rfl⟩; exact ⟨⟨t, rfl⟩, h⟩⟩
  rw [whole, inside, Set.ncard_range_of_injective (injective y), Set.ncard_image_of_injective _ (injective y),
    Nat.card_eq_fintype_card]
  exact h y hy

/-! ## Extending a function -/

/-- Extend `a` from `X` to the classes that meet `X`, and by zero to the others. -/
def extend (r : Y → Y → Prop) (X : Set Y) (a : Y → ℝ) (y : Y) : ℝ := if h : ∃ y' ∈ X, r y y' then a h.choose else 0

theorem class_eq (hr : Equivalence r) {y y' : Y} (h : r y y') : r y = r y' :=
  funext fun _ => propext ⟨hr.trans (hr.symm h), hr.trans h⟩

theorem extend_mem (hr : Equivalence r) (X : Set Y) (a : Y → ℝ) : extend r X a ∈ constantOn r := fun _ _ h =>
  congrArg (fun p : Y → Prop => if h : ∃ y' ∈ X, p y' then a h.choose else 0) (class_eq hr h)

theorem extend_of_mem (hr : Equivalence r) {a : Y → ℝ} (ha : ∀ y ∈ X, ∀ y' ∈ X, r y y' → a y = a y') {y : Y}
    (hy : y ∈ X) : extend r X a y = a y := by
  have h : ∃ y' ∈ X, r y y' := ⟨y, hy, hr.refl y⟩
  rw [extend, dite_eq_left h, ha y hy _ h.choose_spec.1 h.choose_spec.2]

theorem extend_sub_const (a : Y → ℝ) (c : ℝ) (y : Y) :
    extend r X (fun y => a y - c) y = extend r X a y - c * extend r X (fun _ => 1) y := by
  unfold extend
  split_ifs <;> ring

variable [Fintype Y]

theorem sum_ind (X : Set Y) : ∑ y, ind X y = X.ncard := by
  simp [Set.indicator_apply, Set.ncard_eq_toFinset_card']

theorem sum_sq_ind_sub (X : Set Y) (c : ℝ) :
    ∑ y, (ind X y - c) ^ 2 = (1 - 2 * c) * X.ncard + Fintype.card Y * c ^ 2 := by
  have pointwise : ∀ y, (ind X y - c) ^ 2 = (1 - 2 * c) * ind X y + c ^ 2 := fun y => by
    rw [ind, Set.indicator_apply]
    split_ifs <;> ring
  simp only [pointwise, sum_add_distrib, ← mul_sum, sum_ind, sum_const, card_univ, nsmul_eq_mul]

/-- The indicator of a set of density `p` is at squared distance at least `|X| (1 - p)` from every constant. -/
theorem variance_le [Nonempty Y] (X : Set Y) (c : ℝ) :
    X.ncard * (1 - X.ncard / Fintype.card Y) ≤ ∑ y, (ind X y - c) ^ 2 := by
  have total : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  have size := (div_mul_cancel₀ (X.ncard : ℝ) total.ne').symm
  rw [sum_sq_ind_sub]
  generalize (X.ncard / Fintype.card Y : ℝ) = p at size ⊢
  rw [size]
  linarith [mul_nonneg total.le (sq_nonneg (c - p))]

/-- After subtracting a constant, the extension has mean zero. -/
theorem exists_sum_extend_eq_zero (hr : Equivalence r) (hX : X.Nonempty) (a : Y → ℝ) :
    ∃ c, ∑ y, extend r X (fun y => a y - c) y = 0 := by
  obtain ⟨y₀, hy₀⟩ := hX
  have positive : 0 < ∑ y, extend r X (fun _ => 1) y :=
    sum_pos' (fun y _ => by unfold extend; split_ifs <;> norm_num)
      ⟨y₀, mem_univ _, by rw [extend_of_mem hr (fun _ _ _ _ _ => rfl) hy₀]; norm_num⟩
  refine ⟨(∑ y, extend r X a y) / ∑ y, extend r X (fun _ => 1) y, ?_⟩
  simp only [extend_sub_const, sum_sub_distrib, ← mul_sum, div_mul_cancel₀ _ positive.ne', sub_self]

/-! ## Summing class by class -/

theorem sum_nonpos_of_classes (hr : Equivalence r) {φ : Y → ℝ} (h : ∀ y₀, ∑ y with r y₀ y, φ y ≤ 0) :
    ∑ y, φ y ≤ 0 := by
  rw [← sum_fiberwise_of_maps_to (g := r) fun y hy => mem_image_of_mem r hy]
  refine sum_nonpos fun _ hclass => ?_
  obtain ⟨y₀, -, rfl⟩ := mem_image.1 hclass
  refine le_of_eq_of_le (sum_congr (Finset.ext fun y => ?_) fun _ _ => rfl) (h y₀)
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun e => e ▸ hr.refl y, fun h => (class_eq hr h).symm⟩

/-- A good constant for each class gives a good function that is constant on the classes. -/
theorem exists_constantOn (hr : Equivalence r) {φ : Y → ℝ → ℝ} (h : ∀ y₀, ∃ c, ∑ y with r y₀ y, φ y c ≤ 0) :
    ∃ c ∈ constantOn r, ∑ y, φ y (c y) ≤ 0 := by
  let constant (p : Y → Prop) : ℝ := Classical.epsilon fun c => ∑ y with p y, φ y c ≤ 0
  refine ⟨fun y => constant (r y), fun _ _ h => congrArg constant (class_eq hr h), ?_⟩
  refine sum_nonpos_of_classes hr fun y₀ => ?_
  refine le_of_eq_of_le (sum_congr rfl fun y hy => ?_) (Classical.epsilon_spec (h y₀))
  exact congrArg (fun p => φ y (constant p)) (class_eq hr (mem_filter.1 hy).2).symm

namespace NearlyFills

/-- At most a fraction `θ` of the squared norm of an extension lies outside `X`. -/
theorem sum_outside_le (hX : NearlyFills r θ X) (hr : Equivalence r) (a : Y → ℝ) :
    ∑ y, (1 - ind X y) * extend r X a y ^ 2 ≤ θ * ∑ y, extend r X a y ^ 2 := by
  rw [← sub_nonpos, mul_sum, ← sum_sub_distrib]
  refine sum_nonpos_of_classes hr fun y₀ => ?_
  rw [sum_congr rfl fun y hy => by rw [← sub_mul, ← extend_mem hr X a y₀ y (mem_filter.1 hy).2], ← sum_mul]
  by_cases meets : ∃ y₁ ∈ X, r y₀ y₁
  · obtain ⟨y₁, hy₁, related⟩ := meets
    have dense := hX y₁ hy₁
    rw [← class_eq hr related, ← sum_ind, ← sum_ind, ← sub_nonpos, mul_sum, ← sum_sub_distrib] at dense
    refine mul_nonpos_of_nonpos_of_nonneg (le_of_eq_of_le ?_ dense) (sq_nonneg _)
    rw [sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : r y₀ y <;> by_cases h' : y ∈ X <;> simp [h, h']
  · rw [extend, dite_eq_right meets]
    simp

/-- The indicator of `X` is close to a function that is constant on the classes. -/
theorem exists_near (hX : NearlyFills r θ X) (hr : Equivalence r) (hθ : θ ≤ 1) :
    ∃ a ∈ constantOn r, ∑ y, (ind X y - a y) ^ 2 ≤ θ * X.ncard := by
  let χ := extend r X fun _ => 1
  have pointwise : ∀ y, (ind X y - (1 - θ) * χ y) ^ 2 =
      θ * ind X y + (1 - θ) * ((1 - ind X y) * χ y ^ 2 - θ * χ y ^ 2) := fun y => by
    by_cases hy : y ∈ X
    · rw [show χ y = 1 from extend_of_mem hr (fun _ _ _ _ _ => rfl) hy, ind, Set.indicator_of_mem hy]
      ring
    · rw [ind, Set.indicator_of_notMem hy]
      ring
  refine ⟨(1 - θ) • χ, Submodule.smul_mem _ _ (extend_mem hr X _), ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, pointwise, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ind]
  exact add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hθ) (sub_nonpos.2 (hX.sum_outside_le hr _)))

end NearlyFills

end Tanner.Twists
