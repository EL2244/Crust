import ConcreteGap.Halves.Subfunctions.Weights

/-!
# Counting subfunctions: the potential

We go through the circuit from the outputs to the inputs, keeping the list of the uses of earlier wires. The claim is that in
any case in which all these wires are described, the number of subfunctions is at most a constant times the weight of the
description. Here we show that negations and forks leave the constant unchanged.
-/

noncomputable section
namespace ConcreteGap.Subfunctions
open Complexity Finset Classical

variable {Par Var β : Type}

/-! ## Cases -/

/-- The number of subfunctions for the parameters in the case `p`. -/
def count (out : Par → β) (p : Finset Par) : ℚ := #(p.image out)

variable {out : Par → β} {p p' : Finset Par}

theorem count_le_add (P Q : Par → Prop) (cover : ∀ a ∈ p, P a ∨ Q a) {x y : ℚ}
    (hP : ∀ p' ⊆ p, (∀ a ∈ p', P a) → count out p' ≤ x) (hQ : ∀ p' ⊆ p, (∀ a ∈ p', Q a) → count out p' ≤ y) :
    count out p ≤ x + y := by
  refine le_trans ?_ (add_le_add (hP (p.filter P) (filter_subset _ _) (by simp)) (hQ (p.filter Q) (filter_subset _ _) (by simp)))
  unfold count
  exact_mod_cast (card_le_card fun _ => by grind).trans (card_union_le _ _)

theorem count_le_card_mul {ι : Type} (t : Finset ι) (P : ι → Par → Prop) (cover : ∀ a ∈ p, ∃ i ∈ t, P i a) {x : ℚ}
    (h : ∀ i ∈ t, ∀ p' ⊆ p, (∀ a ∈ p', P i a) → count out p' ≤ x) : count out p ≤ #t * x := by
  rw [← nsmul_eq_mul]
  refine le_trans ?_ (sum_le_card_nsmul t _ x fun i hi => h i hi (p.filter (P i)) (filter_subset _ _) (by simp))
  unfold count
  refine mod_cast (card_le_card fun b hb => ?_).trans card_biUnion_le
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
  obtain ⟨i, hi, holds⟩ := cover a ha
  exact mem_biUnion.2 ⟨i, hi, mem_image_of_mem _ (mem_filter.2 ⟨ha, holds⟩)⟩

/-! ## Descriptions -/

/-- For the parameters `a`, the wire `f` carries the function `y` with the sign `σ a`. -/
def Carries (f : Par × Var → F2) (m : Sign) (y : Var → F2) (σ : Par → F2) (a : Par) : Prop :=
  m ≠ .absent ∧ (m = .known → σ a = 0) ∧ ∀ z, f (a, z) = y z + σ a

/-- For the parameters `a`, the wire `f` carries one of the constants in `C`. -/
def IsConstant (f : Par × Var → F2) (C : Finset F2) (a : Par) : Prop := ∃ c ∈ C, ∀ z, f (a, z) = c

/-- A use of a wire, and whether it is exact. -/
abbrev Use (Par Var : Type) : Type := (Par × Var → F2) × Bool

/-- `Describes p U Z x`: in the case `p` the uses `U` have a description with the list of signs `Z`, and `x` is the product
of their weights. The potential is `base ^ #Z * x`. -/
inductive Describes (p : Finset Par) : List (Use Par Var) → Finset (Par → F2) → ℚ → Prop
  | nil : Describes p [] ∅ 1
  | cons {f exact m C y σ U Z x} (fits : ∀ a ∈ p, Carries f m y σ a ∨ IsConstant f C a) (rest : Describes p U Z x) :
      Describes p ((f, exact) :: U) (if listed exact m then insert σ Z else Z) (weight exact m #C * x)

/-- The claim for the uses `U`, with the constant `M`. -/
def Bounded (out : Par → β) (U : List (Use Par Var)) (M : ℚ) : Prop :=
  ∀ p Z x, Describes p U Z x → count out p ≤ M * (base ^ #Z * x)

variable {U V : List (Use Par Var)} {Z : Finset (Par → F2)} {x M : ℚ} {f : Par × Var → F2} {exact : Bool}

theorem Describes.nonneg (h : Describes p U Z x) : 0 ≤ x := by
  induction h with
  | nil => exact zero_le_one
  | cons _ _ ih => exact mul_nonneg (weight_nonneg _ _ _) ih

theorem Describes.mono (h : Describes p U Z x) (sub : p' ⊆ p) : Describes p' U Z x := by
  induction h with
  | nil => exact .nil
  | cons fits _ ih => exact .cons (fun a ha => fits a (sub ha)) ih

theorem Describes.perm (h : Describes p U Z x) (perm : U.Perm V) : Describes p V Z x := by
  induction perm generalizing Z x with
  | nil => exact h
  | cons _ _ ih => cases h with | cons fits rest => exact .cons fits (ih rest)
  | swap =>
    obtain _ | ⟨fits, _ | ⟨fits', rest⟩⟩ := h
    convert Describes.cons fits' (.cons fits rest) using 1
    · split_ifs <;> first | rfl | exact insert_comm _ _ _
    · ring
  | trans _ _ first second => exact second (first h)

/-- One more use multiplies the potential by its price. -/
theorem potential_cons (exact : Bool) (m : Sign) (n : ℕ) (σ : Par → F2) (Z : Finset (Par → F2)) (x : ℚ) :
    base ^ #(if listed exact m then insert σ Z else Z) * (weight exact m n * x) =
      base ^ #Z * x * price exact m n (listed exact m && σ ∈ Z) := by
  by_cases held : σ ∈ Z <;> cases h : listed exact m <;> simp [price, h, held, pow_succ] <;> ring

/-- A sign that is constant in the case can leave the list, and a wire that held it earns the discount. -/
theorem Describes.fix (h : Describes p U Z x) {τ : Par → F2} {s : F2} (constant : ∀ a ∈ p, τ a = s) :
    ∃ x' ≤ x, (τ ∈ Z → x' ≤ discount * x) ∧ Describes p U (Z.erase τ) x' := by
  induction h with
  | nil => exact ⟨1, le_rfl, by simp, .nil⟩
  | @cons f exact m C y σ U Z x fits rest ih =>
    obtain ⟨x', le, lighter, rest'⟩ := ih
    by_cases holds : listed exact m ∧ σ = τ
    · obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (exact = true ∧ m = .shared) ∧ σ = τ := by simpa [listed] using holds
      have table : ∀ C : Finset F2, weight true .known #C ≤ weight true .shared #C ∧
        weight true .known #C ≤ discount * weight true .shared #C := by decide +kernel
      refine ⟨weight true .known #C * x', mul_le_mul (table C).1 le rest'.nonneg (weight_nonneg _ _ _), fun _ => ?_, ?_⟩
      · rw [← mul_assoc]
        exact mul_le_mul (table C).2 le rest'.nonneg (mul_nonneg discount_pos.le (weight_nonneg _ _ _))
      · have := Describes.cons (f := f) (exact := true) (m := .known) (C := C) (y := (y · + s)) (σ := 0)
          (fun a ha => (fits a ha).imp_left fun h => ⟨nofun, fun _ => rfl, by simp [h.2.2, constant a ha]⟩) rest'
        simpa [listed] using this
    · refine ⟨weight exact m #C * x', mul_le_mul_of_nonneg_left le (weight_nonneg _ _ _), fun mem => ?_, ?_⟩
      · rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (lighter (by grind)) (weight_nonneg _ _ _)
      · convert Describes.cons (exact := exact) fits rest' using 1
        grind

/-! ## Negations and forks -/

theorem Bounded.perm (h : Bounded out U M) (perm : U.Perm V) : Bounded out V M :=
  fun p Z x described => h p Z x (described.perm perm.symm)

theorem Bounded.mono (h : Bounded out U M) {M' : ℚ} (le : M ≤ M') : Bounded out U M' := fun p Z x described =>
  (h p Z x described).trans (mul_le_mul_of_nonneg_right le (mul_nonneg (pow_pos base_pos _).le described.nonneg))

/-- A negation is free. -/
theorem Bounded.negate {c : F2} (h : Bounded out ((fun w => f w + c, exact) :: U) M) : Bounded out ((f, exact) :: U) M := by
  rintro p _ _ (_ | @⟨_, _, m, C, y, σ, _, Z, x, fits, rest⟩)
  rw [← card_image_of_injective C (add_left_injective c)]
  refine h p _ _ (.cons (y := (y · + c)) (fun a ha => (fits a ha).imp (fun h => ⟨h.1, h.2.1, fun z => ?_⟩) ?_) rest)
  · simp only [h.2.2, add_right_comm]
  · exact fun ⟨d, mem, hd⟩ => ⟨d + c, mem_image_of_mem _ mem, fun z => by simp only [hd]⟩

/-- **A fork is free.** We split off the cases in which the wire is constant, since a constant with two uses is light. In the
remaining case the two uses share their sign. -/
theorem Bounded.fork {e₁ e₂ : Bool} (h : Bounded out ((f, e₁) :: (f, e₂) :: U) M) (hM : 0 ≤ M) :
    Bounded out ((f, e₁ || e₂) :: U) M := by
  rintro p _ _ (_ | @⟨_, _, m, C, y, σ, _, Z, x, fits, rest⟩)
  have twice {p' m C} (sub : p' ⊆ p) (fits : ∀ a ∈ p', Carries f m y σ a ∨ IsConstant f C a) : count out p' ≤
      M * (base ^ #Z * x) * (price e₂ m #C (σ ∈ Z) * price e₁ m #C (listed e₂ m || σ ∈ Z)) := by
    refine (h p' _ _ (.cons fits (.cons fits (rest.mono sub)))).trans_eq ?_
    rw [potential_cons, potential_cons]
    cases h₁ : listed e₁ m <;> cases h₂ : listed e₂ m <;> simp [price, h₁, h₂, mul_assoc]
  have carrying (p') (sub : p' ⊆ p) (carries : ∀ a ∈ p', Carries f m y σ a) :=
    twice (m := if m = .free then .shared else m) (C := ∅) sub fun a ha =>
      have ⟨present, known, value⟩ := carries a ha
      .inl ⟨by grind, by grind, value⟩
  have constant (c : F2) (p') (sub : p' ⊆ p) (constant : ∀ a ∈ p', ∀ z, f (a, z) = c) :=
    twice (m := .absent) (C := {c}) sub fun a ha => .inr ⟨c, mem_singleton_self c, constant a ha⟩
  simp only [card_singleton] at constant
  refine (count_le_add _ _ fits carrying fun p' sub cover =>
    count_le_card_mul C _ cover fun c _ p'' sub' => constant c p'' (sub'.trans sub)).trans ?_
  have table : ∀ e₁ e₂ m (C : Finset F2) held, let m' := if m = .free then .shared else m
      price e₂ m' 0 held * price e₁ m' 0 (listed e₂ m' || held) +
        #C * (price e₂ .absent 1 held * price e₁ .absent 1 (listed e₂ .absent || held)) ≤
          price (e₁ || e₂) m #C (listed (e₁ || e₂) m && held) := by decide +kernel
  rw [potential_cons, card_empty]
  linarith [mul_le_mul_of_nonneg_left (table e₁ e₂ m C (σ ∈ Z)) (mul_nonneg hM (mul_nonneg (pow_pos base_pos #Z).le rest.nonneg))]

end ConcreteGap.Subfunctions
