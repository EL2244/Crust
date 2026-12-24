import Shared.Probability.Product

/-!
# Hypercontractivity passes to products

The inequalities are written for `F = fᵖ` and `G = gᵠ`, so that the exponents are `a = 1/p` and `b = 1/q`.
-/

noncomputable section

namespace Law

variable {Ω α β ι : Type*}

/-- For `a, b > 0`: the pair `(X, Y)` satisfies `E[f(X) g(Y)] ≤ ‖f‖_{1/a} ‖g‖_{1/b}` for all nonnegative `f` and `g`. -/
def Hypercontractive (μ : Law Ω) (X : Ω → α) (Y : Ω → β) (a b : ℝ) : Prop :=
  ∀ (F : α → ℝ) (G : β → ℝ), (∀ x, 0 ≤ F x) → (∀ y, 0 ≤ G y) →
    (μ.ex fun ω => F (X ω) ^ a * G (Y ω) ^ b) ≤ (μ.ex fun ω => F (X ω)) ^ a * (μ.ex fun ω => G (Y ω)) ^ b

/-- For `a, b > 0`: the pair `(X, Y)` satisfies `E[f(X) g(Y)] ≥ ‖f‖_{1/a} ‖g‖_{1/b}` for all nonnegative `f` and `g`. -/
def ReverseHypercontractive (μ : Law Ω) (X : Ω → α) (Y : Ω → β) (a b : ℝ) : Prop :=
  ∀ (F : α → ℝ) (G : β → ℝ), (∀ x, 0 ≤ F x) → (∀ y, 0 ≤ G y) →
    (μ.ex fun ω => F (X ω)) ^ a * (μ.ex fun ω => G (Y ω)) ^ b ≤ μ.ex fun ω => F (X ω) ^ a * G (Y ω) ^ b

variable [Finite ι] {W A B : ι → Type*} {μ : ∀ i, Law (W i)} {X : ∀ i, W i → A i} {Y : ∀ i, W i → B i} {a b : ℝ}

/-- An inequality `E[Φ(F(X), G(Y))] ≤ Φ(E F(X), E G(Y))` that holds in each coordinate holds in the product. -/
theorem tensorize (Φ : ℝ → ℝ → ℝ)
    (h : ∀ i (F : A i → ℝ) (G : B i → ℝ), (∀ x, 0 ≤ F x) → (∀ y, 0 ≤ G y) →
      ((μ i).ex fun ω => Φ (F (X i ω)) (G (Y i ω))) ≤ Φ ((μ i).ex fun ω => F (X i ω)) ((μ i).ex fun ω => G (Y i ω)))
    (F : (∀ i, A i) → ℝ) (G : (∀ i, B i) → ℝ) (hF : ∀ x, 0 ≤ F x) (hG : ∀ y, 0 ≤ G y) :
    ((pi μ).ex fun ω => Φ (F fun i => X i (ω i)) (G fun i => Y i (ω i))) ≤
      Φ ((pi μ).ex fun ω => F fun i => X i (ω i)) ((pi μ).ex fun ω => G fun i => Y i (ω i)) := by
  classical
  have := Fintype.ofFinite ι
  have z (i : ι) : W i := (μ i).nonempty.some
  rw [← Finset.piecewise_univ μ fun i => Law.pure (z i)]
  generalize (Finset.univ : Finset ι) = S
  induction S using Finset.induction_on generalizing F G with
  | empty => simp only [Finset.piecewise_empty, pi_pure, ex_pure, le_refl]
  | insert i S _ ih =>
    rw [Finset.piecewise_insert, pi_update]
    simp only [ex_bind, ex_map, Function.apply_update X, Function.apply_update Y]
    exact (ex_mono _ fun (ω : ∀ j, W j) => h i (fun x => F (Function.update (fun j => X j (ω j)) i x))
      (fun y => G (Function.update (fun j => Y j (ω j)) i y)) (fun _ => hF _) fun _ => hG _).trans
      (ih (fun x => (μ i).ex fun w => F (Function.update x i (X i w)))
        (fun y => (μ i).ex fun w => G (Function.update y i (Y i w)))
        (fun _ => ex_nonneg _ _ fun _ => hF _) fun _ => ex_nonneg _ _ fun _ => hG _)

theorem Hypercontractive.pi (h : ∀ i, (μ i).Hypercontractive (X i) (Y i) a b) :
    (Law.pi μ).Hypercontractive (fun ω i => X i (ω i)) (fun ω i => Y i (ω i)) a b :=
  tensorize (fun u v => u ^ a * v ^ b) h

theorem ReverseHypercontractive.pi (h : ∀ i, (μ i).ReverseHypercontractive (X i) (Y i) a b) :
    (Law.pi μ).ReverseHypercontractive (fun ω i => X i (ω i)) (fun ω i => Y i (ω i)) a b := by
  have := tensorize (μ := μ) (X := X) (Y := Y) fun u v => -(u ^ a * v ^ b)
  simp only [ex_neg, neg_le_neg_iff] at this
  exact this h

end Law
