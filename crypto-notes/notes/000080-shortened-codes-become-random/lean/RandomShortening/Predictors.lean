import Shared.Probability.Entropy.Conditional
import RandomShortening.Bias.Flat

/-!
# Predictors

The length of the observer's list is measured on a logarithmic scale, on average, and modulo a small subspace
(Section 2.5). A *predictor* is such a subspace together with a distribution that guesses the next row.
-/

noncomputable section

namespace RandomShortening

open Finset Module Submodule

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

variable (F V) in
/-- A guess at the next row, which counts as right if it is right modulo `Θ`. -/
structure Predictor where
  Θ : Submodule F V
  guess : Law V

/-- The number of bits that the predictor needs to be told in order to know `x` modulo `Θ`, capped at `D`. -/
def Predictor.surprise (P : Predictor F V) (D : ℕ) (x : V) : ℝ :=
  -Real.logb 2 (max (P.guess.pr (· - x ∈ P.Θ)) (2⁻¹ ^ D))

/-- Modulo a subspace of dimension at most `e`, the predictor knows the next row of `ν` to within `f` bits. The paper calls
`e` the excess and `f` the value. -/
structure Predicts (p : Params F) (e : ℕ) (f : ℝ) (ν : Law V) (P : Predictor F V) : Prop where
  excess : finrank F P.Θ ≤ e
  value : ν.ex (P.surprise p.D) ≤ f

open Classical in
/-- The label of a row: its residue modulo `Θ` if it is on the list `Ω`, and a blank otherwise. -/
def label (Ω : Finset V) (Θ : Submodule F V) (x : V) : Option (V ⧸ Θ) := if x ∈ Ω then some (Θ.mkQ x) else none

theorem Predictor.surprise_nonneg (P : Predictor F V) (D : ℕ) (x : V) : 0 ≤ P.surprise D x :=
  neg_nonneg.2 <| Real.logb_nonpos one_lt_two (le_max_of_le_left (Law.pr_nonneg _ _))
    (max_le (Law.pr_le_one _ _) (pow_le_one₀ (by norm_num) (by norm_num)))

theorem Predictor.surprise_le (P : Predictor F V) (D : ℕ) (x : V) : P.surprise D x ≤ D := by
  have := Real.logb_le_logb_of_le one_lt_two (by positivity) (le_max_right (P.guess.pr (· - x ∈ P.Θ)) (2⁻¹ ^ D))
  rw [surprise, _root_.neg_le]
  exact le_of_eq_of_le (by rw [inv_pow, Real.logb_inv, Real.logb_two_two_pow]) this

theorem Predicts.mono {p : Params F} {e e' : ℕ} {f f' : ℝ} {ν : Law V} {P : Predictor F V} (h : Predicts p e f ν P)
    (he : e ≤ e') (hf : f ≤ f') : Predicts p e' f' ν P := ⟨h.excess.trans he, h.value.trans hf⟩

end RandomShortening
