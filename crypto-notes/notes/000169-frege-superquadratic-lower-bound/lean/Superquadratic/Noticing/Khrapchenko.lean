import Shared.Probability.Basic
/-!
# Khrapchenko's argument (Step 3 of Lemma 10.5)

A point X is drawn from the law `start`, and a neighbor Y from the law `step X`. Suppose that each leaf of a De Morgan
formula differs on X and Y with probability at most p₁ given X, and at most p₂ given Y. Let η(X) be the probability,
given X, that the whole formula differs. If there are ℓ leaves, then the mean of η² is at most ℓ p₁ p₂, where a union
bound would give only (ℓ p₁)².

The proof descends through the formula with a rectangle 𝒳 × 𝒴 that the formula separates, as in the game of Karchmer and
Wigderson. At a conjunction one side of the rectangle is split in two. An exclusive or would need both sides split, which
is why that connective is excluded from the theorem.
-/
namespace Superquadratic
variable {σ : Type}

/-- The property f is computed by a formula of ¬, ∧ and constants with at most ℓ leaves, all of which satisfy `Leaf`. -/
inductive HasDeMorgan (Leaf : (σ → Prop) → Prop) : ℕ → (σ → Prop) → Prop
  | const (p : Prop) : HasDeMorgan Leaf 0 fun _ => p
  | leaf {f} : Leaf f → HasDeMorgan Leaf 1 f
  | not {ℓ f} : HasDeMorgan Leaf ℓ f → HasDeMorgan Leaf ℓ fun X => ¬f X
  | and {k ℓ f g} : HasDeMorgan Leaf k f → HasDeMorgan Leaf ℓ g → HasDeMorgan Leaf (k + ℓ) fun X => f X ∧ g X
  | mono {k ℓ f} : HasDeMorgan Leaf k f → k ≤ ℓ → HasDeMorgan Leaf ℓ f

variable {Leaf : (σ → Prop) → Prop} {f g : σ → Prop} {k ℓ : ℕ}

namespace HasDeMorgan

theorem congr (h : HasDeMorgan Leaf ℓ f) (same : ∀ X, g X ↔ f X) : HasDeMorgan Leaf ℓ g := by
  rwa [show g = f from funext fun X => propext (same X)]

theorem or (hf : HasDeMorgan Leaf k f) (hg : HasDeMorgan Leaf ℓ g) : HasDeMorgan Leaf (k + ℓ) fun X => f X ∨ g X :=
  (hf.not.and hg.not).not.congr fun _ => by tauto

/-- An equivalence needs two copies of each argument. -/
theorem iff (hf : HasDeMorgan Leaf k f) (hg : HasDeMorgan Leaf ℓ g) :
    HasDeMorgan Leaf (2 * (k + ℓ)) fun X => f X ↔ g X :=
  (((hf.and hg).or (hf.not.and hg.not)).mono (by omega)).congr fun _ => by tauto

theorem exists_mem {ι : Type} {A : Finset ι} {ℓ : ι → ℕ} {f : ι → σ → Prop} (h : ∀ i ∈ A, HasDeMorgan Leaf (ℓ i) (f i)) :
    HasDeMorgan Leaf (∑ i ∈ A, ℓ i) fun X => ∃ i ∈ A, f i X := by
  classical
  induction A using Finset.induction_on with
  | empty => exact (const False).congr (by simp)
  | insert i A new ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert new]
    exact (h.1.or (ih h.2)).congr (by simp)

end HasDeMorgan

variable (start : Law σ) (step : σ → Law σ)

/-- The property f differs on X and Y with probability at most p₁ given X, and at most p₂ given Y. -/
structure RarelyChanges (p₁ p₂ : ℝ) (f : σ → Prop) : Prop where
  given_start : ∀ X, ((step X).pr fun Y => ¬(f Y ↔ f X)) ≤ p₁
  given_end : ∀ 𝒴 : σ → Prop,
    (start.ex fun X => (step X).pr fun Y => ¬(f Y ↔ f X) ∧ 𝒴 Y) ≤ p₂ * (start.bind step).pr 𝒴

/-- The mean square of the probability, given X, that (X, Y) lies in the rectangle 𝒳 × 𝒴. -/
noncomputable def rectangleWeight (𝒳 𝒴 : σ → Prop) : ℝ := start.ex fun X => ((step X).pr fun Y => 𝒳 X ∧ 𝒴 Y) ^ 2

variable {start step} {𝒳 𝒴 : σ → Prop} {p₁ p₂ : ℝ}

/-- When the first side is split, the weights add. -/
theorem rectangleWeight_split_left (f : σ → Prop) : rectangleWeight start step 𝒳 𝒴 =
    rectangleWeight start step (fun X => 𝒳 X ∧ f X) 𝒴 + rectangleWeight start step (fun X => 𝒳 X ∧ ¬f X) 𝒴 := by
  simp only [rectangleWeight, ← Law.ex_add]
  exact start.ex_congr fun X => by by_cases h : f X <;> simp [h, Law.pr_false]

/-- When the second side is split, bounds on the weights combine by the Cauchy–Schwarz inequality. -/
theorem rectangleWeight_split_right (f : σ → Prop) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : rectangleWeight start step 𝒳 (fun Y => 𝒴 Y ∧ f Y) ≤ k * x)
    (h' : rectangleWeight start step 𝒳 (fun Y => 𝒴 Y ∧ ¬f Y) ≤ ℓ * y) :
    rectangleWeight start step 𝒳 𝒴 ≤ (k + ℓ) * (x + y) := by
  let η X := (step X).pr fun Y => 𝒳 X ∧ 𝒴 Y ∧ f Y
  let η' X := (step X).pr fun Y => 𝒳 X ∧ 𝒴 Y ∧ ¬f Y
  replace h : (start.ex fun X => η X ^ 2) ≤ k * x := h
  replace h' : (start.ex fun X => η' X ^ 2) ≤ ℓ * y := h'
  have expand : rectangleWeight start step 𝒳 𝒴 =
      (start.ex fun X => η X ^ 2) + (start.ex fun X => η' X ^ 2) + 2 * start.ex fun X => η X * η' X := by
    simp only [rectangleWeight, ← Law.ex_const_mul, ← Law.ex_add]
    refine start.ex_congr fun X => ?_
    rw [← (step X).pr_and_add_pr_and_not _ f]
    simp only [and_assoc, η, η']
    ring
  have cross : (start.ex fun X => η X * η' X) ^ 2 ≤ ((k * y + ℓ * x) / 2) ^ 2 :=
    calc _ ≤ _ := start.ex_mul_sq_le η η'
      _ ≤ k * x * (ℓ * y) := mul_le_mul h h' (start.ex_nonneg _ fun _ => sq_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith [sq_nonneg (k * y - ℓ * x)]
  linarith [abs_le_of_sq_le_sq' cross (by positivity) |>.2]

/-- The weight of a rectangle on which a single leaf differs. -/
theorem RarelyChanges.rectangleWeight_le (h : RarelyChanges start step p₁ p₂ f) (hp₁ : 0 ≤ p₁)
    (separates : ∀ X Y, 𝒳 X → 𝒴 Y → ¬(f Y ↔ f X)) :
    rectangleWeight start step 𝒳 𝒴 ≤ p₁ * p₂ * (start.bind step).pr 𝒴 :=
  calc rectangleWeight start step 𝒳 𝒴 ≤ start.ex fun X => p₁ * (step X).pr fun Y => ¬(f Y ↔ f X) ∧ 𝒴 Y := by
        refine start.ex_mono fun X => ?_
        rw [pow_two]
        refine mul_le_mul (le_trans ?_ (h.given_start X)) ?_ (Law.pr_nonneg _ _) hp₁
        · exact Law.pr_mono _ fun Y mem => separates X Y mem.1 mem.2
        · exact Law.pr_mono _ fun Y mem => ⟨separates X Y mem.1 mem.2, mem.2⟩
    _ ≤ _ := by rw [Law.ex_const_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h.given_end 𝒴) hp₁

/-- The weight of a rectangle on which a formula has the truth value c on one side and the other value on the other. -/
theorem HasDeMorgan.rectangleWeight_le (h : HasDeMorgan (RarelyChanges start step p₁ p₂) ℓ f) (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (c : Prop) (left : ∀ X, 𝒳 X → (f X ↔ c)) (right : ∀ Y, 𝒴 Y → (f Y ↔ ¬c)) :
    rectangleWeight start step 𝒳 𝒴 ≤ ℓ * (p₁ * p₂ * (start.bind step).pr 𝒴) := by
  have nonneg (𝒴) : 0 ≤ p₁ * p₂ * (start.bind step).pr 𝒴 := mul_nonneg (mul_nonneg hp₁ hp₂) (Law.pr_nonneg _ _)
  induction h generalizing c 𝒳 𝒴 with
  | const p =>
    have empty (X) : ((step X).pr fun Y => 𝒳 X ∧ 𝒴 Y) = 0 :=
      Law.pr_eq_zero _ fun Y mem => iff_not_self ((left X mem.1).symm.trans (right Y mem.2))
    simp [rectangleWeight, empty, Law.ex_const]
  | leaf h =>
    rw [Nat.cast_one, one_mul]
    exact h.rectangleWeight_le hp₁ fun X Y hX hY => by rw [left X hX, right Y hY]; exact not_iff_self
  | not _ ih =>
    exact ih (¬c) (fun X hX => by rw [← left X hX, not_not]) fun Y hY => by rw [← right Y hY, not_not]
  | mono _ le ih => exact (ih c left right).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le) (nonneg _))
  | @and k ℓ f g _ _ ihf ihg =>
    by_cases hc : c <;> simp only [hc, iff_true, iff_false, not_true, not_false_iff, not_and] at left right
    · -- The conjunction is false on 𝒴, which is split according to the conjunct that fails.
      refine (rectangleWeight_split_right f (nonneg _) (nonneg _)
        (ihg True (fun X hX => by simp [left X hX]) fun Y hY => by simp [right Y hY.1 hY.2])
        (ihf True (fun X hX => by simp [left X hX]) fun Y hY => by simp [hY.2])).trans_eq ?_
      rw [← mul_add, Law.pr_and_add_pr_and_not, Nat.cast_add, add_comm]
    · -- It is false on 𝒳, which is split instead.
      rw [rectangleWeight_split_left f, Nat.cast_add, add_mul, add_comm]
      exact add_le_add (ihf False (fun X hX => by simp [hX.2]) fun Y hY => by simp [right Y hY])
        (ihg False (fun X hX => by simp [left X hX.1 hX.2]) fun Y hY => by simp [right Y hY])

/-- **Khrapchenko's bound.** The mean square of the probability that a step changes a formula is linear in its size. -/
theorem HasDeMorgan.khrapchenko (h : HasDeMorgan (RarelyChanges start step p₁ p₂) ℓ f) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) :
    (start.ex fun X => ((step X).pr fun Y => ¬(f Y ↔ f X)) ^ 2) ≤ ℓ * (p₁ * p₂) :=
  calc _ = rectangleWeight start step f (¬f ·) + rectangleWeight start step (¬f ·) f := by
        simp only [rectangleWeight, ← Law.ex_add]
        exact start.ex_congr fun X => by by_cases hX : f X <;> simp [hX, Law.pr_false]
    _ ≤ ℓ * (p₁ * p₂ * (start.bind step).pr (¬f ·)) + ℓ * (p₁ * p₂ * (start.bind step).pr f) :=
        add_le_add (h.rectangleWeight_le hp₁ hp₂ True (by simp) (by simp))
          (h.rectangleWeight_le hp₁ hp₂ False (by simp) (by simp))
    _ = ℓ * (p₁ * p₂) := by rw [Law.pr_not]; ring

end Superquadratic
