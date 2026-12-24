import RigidMatrices.AlmostLinear.Norms

/-!
# Testing `K` steps of a program at once

The predicted remainder is a quadratic expression in descriptions and in the remainders of the two previous steps. So
its norm can be computed, provided that these remainders are small. The `K` steps of a program form one batch.
-/

noncomputable section

namespace RigidMatrices.AlmostLinear

open Finset Matrix

variable {p : ℕ} [Fact p.Prime]

section

variable {ν a b : ℕ}

/-- One description, as a lifting. -/
def Description.alone (F : Description p ν) : Lifting p ν := fun i => if i = 0 then F else .zero p

theorem Description.lowPart_alone (F : Description p ν) (large : 2 ^ (ν + 2 * p + 1 + 2) ≤ p ^ a) :
    lowPart a F.alone = integers F.value := by
  obtain _ | a := a
  · exact absurd large (Nat.one_lt_two_pow (by omega)).not_ge
  simpa [lowPart, lifted_eq, Fin.sum_univ_succ, alone] using F.small.remainder_eq large 0

/-- The matrices in the prediction for a step: the remainders at two times, the single descriptions at three times, the
identity and the constant of the assignment. -/
abbrev Ingredient (a : ℕ) : Type := Fin 2 × Register ⊕ Fin 3 × Register × Fin a ⊕ Bool

variable (F : ℕ → Register → Lifting p ν) (A : Assignment p ν) (t : ℕ)

/-- The ingredients of step `t` that are not remainders have one description each. -/
def describedIngredient (j : Fin 3 × Register × Fin a ⊕ Bool) : Description p ν :=
  j.elim (fun j => F (t + j.1) j.2.1 j.2.2) fun identity => if identity then .one p else A.constant

/-- A lifting of each ingredient. -/
def ingredient (j : Ingredient a) : Lifting p ν :=
  j.elim (fun j => F (t + j.1) j.2) fun j => (describedIngredient F A t j).alone

variable {F A t}

theorem lowPart_ingredient (large : 2 ^ (ν + 2 * p + 1 + 2) ≤ p ^ a) (j : Fin 3 × Register × Fin a ⊕ Bool) :
    lowPart a (ingredient F A t (.inr j)) = integers (describedIngredient F A t j).value := by
  rw [ingredient, Sum.elim_inr, Description.lowPart_alone _ large]

theorem small_ingredient (ready : Ready (p ^ a) (fun t r => lifted a (F t r)) b t) (wide : ν + 2 * p + 1 ≤ b)
    (large : 2 ^ (ν + 2 * p + 1 + 2) ≤ p ^ a) : ∀ j : Ingredient a, Small b (lowPart a (ingredient F A t j))
  | .inl (d, r) => ready r d
  | .inr _ => by
    rw [lowPart_ingredient large]
    exact (Description.small _).mono wide

end

variable {Γ : Type} [Context Γ] {a b : Γ → ℕ} (F : ∀ γ : Γ, ℕ → Register → Lifting p (logOrder γ))
  (A : ∀ γ : Γ, Batch (logOrder γ) → Assignment p (logOrder γ))

variable (a) in
/-- At each step, `X` is a known combination of the ingredients of that step. -/
abbrev Linear (X : ∀ γ : Γ, Batch (logOrder γ) → IntMatrix (logOrder γ)) : Prop :=
  Combination (fun γ t (j : Ingredient (a γ)) => lowPart (a γ) (ingredient (F γ) (A γ t) t j)) X

section

variable {r : ∀ γ : Γ, Batch (logOrder γ) → Register} (ha : Accessible a)
  (large : ∀ γ, 2 ^ (logOrder γ + 2 * p + 1 + 2) ≤ p ^ a γ) (few : Polylog a)
include ha

theorem linear_lowPart (d : Fin 2) (hr : Accessible r) : Linear a F A fun γ t => lowPart (a γ) (F γ (t + d) (r γ t)) :=
  Combination.member (J := fun γ => Ingredient (a γ)) fun γ t => .inl (d, r γ t)

include large

theorem linear_constant : Linear a F A fun γ t => integers (A γ t).constant.value :=
  .congr (.member fun _ _ => .inr (.inr false)) fun γ _ => by rw [lowPart_ingredient (large γ)]; rfl

theorem linear_one : Linear a F A fun _ _ => 1 :=
  .congr (.member fun _ _ => .inr (.inr true)) fun γ _ => by
    rw [lowPart_ingredient (large γ), ← Description.integers_one (p := p)]
    rfl

include few

theorem linear_lifted (d : Fin 3) (hr : Accessible r) : Linear a F A fun γ t => lifted (a γ) (F γ (t + d) (r γ t)) :=
  .congr (.sum (a := a) (fun _ i => (p ^ i.val : ℕ)) fun γ t i => .inr (.inl (d, r γ t, i))) fun γ _ => by
    simp only [lowPart_ingredient (large γ), describedIngredient, Sum.elim_inl, lifted_eq]

theorem linear_decoded (hr : Accessible r) : Linear a F A fun γ t =>
    ((p ^ a γ : ℕ) : ℤ) • decoded (p ^ a γ) (fun t r => lifted (a γ) (F γ t r)) t (r γ t) := by
  simp only [smul_decoded]
  exact .add (.sub (.smul (linear_lowPart F A ha 0 hr)) (linear_lifted F A ha large few 1 hr))
    (linear_lowPart F A ha 1 hr)

/-- The prediction, times `p ^ (2 a)`, is a quadratic expression in the ingredients. -/
theorem quadratic_predicted (hA : Accessible A) (hr : Accessible r) :
    Combination (fun γ t (j : Ingredient (a γ) × Ingredient (a γ)) =>
        lowPart (a γ) (ingredient (F γ) (A γ t) t j.1) * lowPart (a γ) (ingredient (F γ) (A γ t) t j.2))
      fun γ t => (((p ^ a γ : ℕ) : ℤ) * (p ^ a γ : ℕ)) •
        predicted (p ^ a γ) (fun t r => lifted (a γ) (F γ t r)) (A γ t) t (r γ t) := by
  have first := linear_decoded (r := fun γ t => (A γ t).first) F A ha large few (by checkable)
  have second := linear_decoded (r := fun γ t => (A γ t).second) F A ha large few (by checkable)
  have product := first.mul second
  have of_linear {X} (h : Linear a F A X) := (linear_one F A ha large).of_linear h
  simp only [smul_predicted]
  refine .add (.smul product) (of_linear (.smul (.add ?_ ?_)))
  · exact .add (.add (linear_lifted F A ha large few 2 hr) (.smul first)) (.smul second)
  · exact .smul (.sub (linear_constant F A ha large) (linear_lowPart F A ha 1 hr))

end

/-- There is a verifiable test which, at each step that is ready, says whether the prediction has a small norm. -/
theorem exists_step_test (r : Γ → Register) (wide : ∀ γ, logOrder γ + 2 * p + 1 ≤ b γ)
    (large : ∀ γ, 2 ^ (4 * (logOrder γ + b γ) + 2) ≤ p ^ a γ) (hF : Accessible F := by checkable)
    (hA : Accessible A := by checkable) (hr : Accessible r := by checkable) (ha : Accessible a := by checkable)
    (few : Polylog a := by checkable) (hb : Accessible b := by checkable) (short : Polylog b := by checkable) :
    ∃ Test : ∀ γ : Γ, Batch (logOrder γ) → Prop, (Verifiable p fun γ => ∀ t, Test γ t) ∧
      ∀ γ (t : Batch (logOrder γ)), Ready (p ^ a γ) (fun t r => lifted (a γ) (F γ t r)) (b γ) t →
        (Test γ t ↔ SmallNorm (b γ) (predicted (p ^ a γ) (fun t r => lifted (a γ) (F γ t r)) (A γ t) t (r γ))) := by
  have large' γ : 2 ^ (logOrder γ + 2 * p + 1 + 2) ≤ p ^ a γ :=
    le_trans (Nat.pow_le_pow_right Nat.two_pos (by have := wide γ; omega)) (large γ)
  let scale (γ : Γ) : ℤ := (p ^ a γ : ℕ) * (p ^ a γ : ℕ)
  obtain ⟨Test, verifiable, test_iff⟩ := exists_norm_test (F := fun γ t => ingredient (F γ) (A γ t) t)
    (quadratic_predicted (r := fun γ _ => r γ) F A ha large' few hA (by checkable))
    fun γ => scale γ * scale γ * (2 ^ b γ * 2 ^ b γ : ℕ)
  refine ⟨Test, verifiable, fun γ t ready => ?_⟩
  have pos : 0 < scale γ := mul_self_pos.2 (Nat.cast_ne_zero.2 (NeZero.ne _))
  rw [test_iff γ t (b γ) (small_ingredient ready (wide γ) (large' γ)) (large γ), pairing_smul_smul,
    mul_le_mul_iff_right₀ (mul_pos pos pos), SmallNorm]
  norm_cast

end RigidMatrices.AlmostLinear
