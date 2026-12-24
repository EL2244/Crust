import Shared.Probability.Part
import Shared.Probability.Concentration.Chebyshev
import Shared.Complexity.Definitions.Bits

/-!
# Layers of equations

The paper divides the clauses into parts, and tests that every variable comes first in about the same number of clauses
of each part. We discard a few clauses, so that this number is exactly the same. Such a part is a *layer*.
-/

noncomputable section
namespace RefutingSat.Dense
open Complexity Finset

open Classical in
/-- The truth value of a statement, as a real number. -/
def indicator (P : Prop) : ℝ := if P then 1 else 0

theorem indicator_eq (P : Prop) [Decidable P] : indicator P = if P then 1 else 0 := by unfold indicator; congr

@[simp] theorem indicator_true : indicator True = 1 := ite_eq_left trivial

@[simp] theorem indicator_false : indicator False = 0 := ite_eq_right id

theorem indicator_nonneg (P : Prop) : 0 ≤ indicator P := by by_cases h : P <;> simp [h]

theorem indicator_and (P Q : Prop) : indicator (P ∧ Q) = indicator P * indicator Q := by by_cases h : P <;> simp [h]

theorem indicator_mono {P Q : Prop} (imp : P → Q) : indicator P ≤ indicator Q := by
  by_cases h : P
  · simp [h, imp h]
  · simp [h, indicator_nonneg]

theorem indicator_or_le (P Q : Prop) : indicator (P ∨ Q) ≤ indicator P + indicator Q := by
  by_cases h : P <;> simp [h, indicator_nonneg]

theorem ex_indicator {α : Type} (μ : Law α) (E : α → Prop) : (μ.ex fun a => indicator (E a)) = μ.pr E := rfl

/-- Each variable `a` has one equation for each `j`. The entry `(b, c, y)` at `(a, j)` stands for
`x a + x b + x c = y`. -/
abbrev Layer (V J : Type) : Type := V × J → V × V × F2

/-- The second or the third variable of an equation. -/
def neighbor {V : Type} (third : Bool) (e : V × V × F2) : V := bif third then e.2.1 else e.1

variable {V J : Type} [Fintype V] [Nonempty V] [Fintype J]

theorem law_neighbor (third : Bool) : law (neighbor (V := V) third) = unif V := by
  cases third
  · exact (law_fst fun a => a).trans law_id
  · exact (law_snd Prod.fst).trans ((law_fst fun a => a).trans law_id)

/-! ## Sums over the equations of a random layer -/

/-- The second moment of a sum of independent copies of `g`. -/
theorem ex_sum_sq_le {R A : Type} [Finite R] [Finite A] [Nonempty A] {e : J → R} (inj : Function.Injective e)
    (g : A → ℝ) : ((unif (R → A)).ex fun ω => (∑ j, g (ω (e j))) ^ 2) ≤
      Fintype.card J ^ 2 * (unif A).ex g ^ 2 + Fintype.card J * (unif A).ex fun a => g a ^ 2 := by
  have variance := Law.variance_pi_sum (fun _ : J => unif A) univ fun _ => g
  simp only [Law.variance_eq, Law.ex_pi_sum (fun _ : J => unif A) univ fun _ => g, sum_const, card_univ,
    nsmul_eq_mul] at variance
  rw [ex_unif_comp (law_restrict inj) fun ω => (∑ j, g (ω j)) ^ 2, unif_fun]
  nlinarith [mul_nonneg (Nat.cast_nonneg (Fintype.card J)) (sq_nonneg ((unif A).ex g))]

theorem layer_mean_of_square_le (g : V × V × F2 → ℝ) :
    ((unif (Layer V J)).ex fun L => (unif V).ex fun a => (∑ j, g (L (a, j))) ^ 2) ≤
      Fintype.card J ^ 2 * (unif _).ex g ^ 2 + Fintype.card J * (unif _).ex fun e => g e ^ 2 := by
  rw [Law.ex_comm]
  exact Law.ex_le_const _ fun a => ex_sum_sq_le (Prod.mk_right_injective a) g

theorem layer_square_of_mean_le (g : V × V × F2 → ℝ) :
    ((unif (Layer V J)).ex fun L => ((unif V).ex fun a => ∑ j, g (L (a, j))) ^ 2) ≤
      Fintype.card J ^ 2 * (unif _).ex g ^ 2 + (Fintype.card J * (unif _).ex fun e => g e ^ 2) / Fintype.card V := by
  have pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have := ex_sum_sq_le (e := fun r : V × J => r) (fun _ _ e => e) g
  simp only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul] at this
  simp only [ex_unif V, div_pow, Law.ex_div_const]
  refine (div_le_div_of_nonneg_right this (sq_nonneg _)).trans_eq ?_
  field_simp

/-! ## Expansion -/

variable [Nonempty J]

/-- The condition (Spectrum) of Definition 10.3: a move to a random neighbor has second singular value at most `γ`. -/
def Layer.Mixes (L : Layer V J) (γ : ℝ) (third : Bool) : Prop :=
  ∀ f : V → ℝ, ((unif V).ex fun a => (((unif J).ex fun j => f (neighbor third (L (a, j)))) - (unif V).ex f) ^ 2) ≤
    γ ^ 2 * (unif V).ex fun a => f a ^ 2

/-- So a random neighbor of a uniform variable is nearly uniform. -/
theorem Layer.Mixes.ex_le {L : Layer V J} {γ μ : ℝ} {third : Bool} (h : L.Mixes γ third) (γ_nonneg : 0 ≤ γ) {f : V → ℝ}
    (nonneg : ∀ a, 0 ≤ f a) (bounded : ∀ a, f a ≤ μ) :
    ((unif V).ex fun a => (unif J).ex fun j => f (neighbor third (L (a, j)))) ≤ (unif V).ex f + γ * μ := by
  obtain ⟨a⟩ := ‹Nonempty V›
  have square := (Law.ex_sq_le _ _).trans ((h f).trans (mul_le_mul_of_nonneg_left
    (Law.ex_le_const _ fun a => pow_le_pow_left₀ (nonneg a) (bounded a) 2) (sq_nonneg γ)))
  rw [← mul_pow, Law.ex_sub, Law.ex_const] at square
  linarith [(abs_le_of_sq_le_sq' square (mul_nonneg γ_nonneg ((nonneg a).trans (bounded a)))).2]

/-- The share of the equations that `x` violates. For `c = 0` their right sides are set to 0. -/
def Layer.error (L : Layer V J) (c : F2) (x : V → F2) : ℝ :=
  (unif V).ex fun a => (unif J).ex fun j => indicator (x a + x (L (a, j)).1 + x (L (a, j)).2.1 ≠ c * (L (a, j)).2.2)

end RefutingSat.Dense
