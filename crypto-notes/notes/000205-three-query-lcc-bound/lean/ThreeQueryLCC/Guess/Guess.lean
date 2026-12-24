import ThreeQueryLCC.Guess.Count

/-!
# At a stall, a measurement gives a good guess (Lemma 9.2)

Find a stall (`exists_stall`). There the descending transitions are large by `balance`, and at most the quality of the
guess by `count`. So the guess is good, and since the register is small, one outcome is good for many `x`.

The paper concludes that the guess has little mutual information with `x`. We state the consequence that it uses.
-/

namespace ThreeQueryLCC.Guess

open Matrix Finset Real
open Fintype (card)

variable {A X : Type} [Fintype A] {τ : Matrix (A × A) (A × A) ℝ} {ψ : X → A → ℝ} {κ : X → Matrix A A ℝ} {η L : ℝ}

theorem IsTest.contraction (hτ : IsTest τ ψ κ) (hψ : ∀ x, ψ x ⬝ᵥ ψ x = 1) (x : X) (v : A → ℝ) :
    κ x *ᵥ v ⬝ᵥ κ x *ᵥ v ≤ v ⬝ᵥ v := by
  have := hτ.bounded (tensor (κ x *ᵥ v) (ψ x)) (tensor v (ψ x))
  rw [hτ.applies, tensor_dotProduct, tensor_dotProduct, hψ] at this
  linarith

theorem IsTest.value_le (hτ : IsTest τ ψ κ) (hψ : ∀ x, ψ x ⬝ᵥ ψ x = 1) (x : X) : ψ x ⬝ᵥ κ x *ᵥ ψ x ≤ 1 := by
  have := hτ.bounded (tensor (ψ x) (ψ x)) (tensor (ψ x) (ψ x))
  rw [hτ.applies, tensor_dotProduct, hψ] at this
  linarith

/-- **Lemma 9.2.** Let a symmetric test on two copies of `ψ x` have a large value, and let its effect `κ x` on one copy
be a quadratic family with little noise. Then there is one `y` such that `κ x` is large in the direction `ψ y` for many
`x`. -/
theorem exists_guess [Fintype X] [Nonempty X] [Nonempty A] (hτ : IsTest τ ψ κ) (hψ : ∀ x, ψ x ⬝ᵥ ψ x = 1) (hη : 0 < η)
    (hη1 : η ≤ 1) (quadratic : IsQuadratic κ L (η ^ 2)) (large : ∀ x, 100 * η ≤ ψ x ⬝ᵥ κ x *ᵥ ψ x) :
    ∃ (y : X) (S : Finset X), (∀ x ∈ S, η ^ 2 ≤ κ x *ᵥ ψ y ⬝ᵥ κ x *ᵥ ψ y) ∧
      card X * η ^ 2 ≤ exp (log (card A) / η ^ 2 * (log (card A) + L)) * #S := by
  classical
  have hL := quadratic.nonneg
  have hη2 : η ^ 2 ≤ 1 := pow_le_one₀ hη.le hη1
  obtain ⟨U, _, G, size, noise⟩ := quadratic
  have : Nonempty U := not_isEmpty_iff.1 fun _ => by simpa [dotProduct] using G.unit (Classical.arbitrary X)
  obtain ⟨E, _, _, Φ, hΦ, small, stallψ, stallU⟩ := exists_stall hψ G.unit (pow_pos hη 2)
    (le_add_of_nonneg_right hL) (size.trans (le_add_of_nonneg_left (log_natCast_nonneg _)))
  have mean : 100 * η ≤ effect κ (adjoin ψ Φ) (adjoin ψ Φ) := by
    have slice (x e) : (fun a => adjoin ψ Φ (a, e) x) = Φ e x • ψ x := funext fun _ => mul_comm _ _
    rw [← mul_one (100 * η), ← hΦ.frob_eq]
    simp only [frob, effect, mul_sum, slice, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    exact sum_le_sum fun x _ => sum_le_sum fun e _ => by nlinarith [large x, mul_self_nonneg (Φ e x)]
  have good : 2 * η ^ 2 ≤ guessQuality κ ψ Φ := by
    obtain ⟨bound, I, hI, le, upper⟩ := count G noise (hτ.contraction hψ) hη2 hψ hΦ.frob_eq stallU
    have lower := balance hτ hψ hΦ.frob_eq hη2 stallψ hI le
    have log_two : 1 / 2 ≤ log 2 := by linarith [one_sub_inv_le_log_of_pos two_pos]
    linarith [mul_le_mul_of_nonneg_left mean (mul_pos hη (log_pos one_lt_two)).le,
      mul_le_mul_of_nonneg_left log_two (sq_nonneg η), sq_nonneg η]
  -- The quality of a single guess is at most 1, so it is at least `η ^ 2` with probability at least `η ^ 2`.
  let Good (x y : X) := η ^ 2 ≤ κ x *ᵥ ψ y ⬝ᵥ κ x *ᵥ ψ y
  have markov : guessQuality κ ψ Φ ≤
      ∑ x, ∑ y, ((if Good x y then outcome Φ (Φᵀ x) y else 0) + η ^ 2 * outcome Φ (Φᵀ x) y) := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    have := outcome_nonneg Φ (Φᵀ x) y
    split_ifs with h
    · nlinarith [(hτ.contraction hψ x (ψ y)).trans_eq (hψ y), sq_nonneg η]
    · nlinarith [not_le.1 h]
  have total : ∑ x, ∑ y, outcome Φ (Φᵀ x) y ≤ 1 := (sum_le_sum fun x _ => sum_outcome_le Φ _).trans hΦ.frob_eq.le
  simp only [sum_add_distrib, ← mul_sum] at markov
  obtain ⟨y, many⟩ := exists_common_outcome Φ hΦ Good
  refine ⟨y, univ.filter (Good · y), fun x hx => (mem_filter.1 hx).2,
    le_trans ?_ (many.trans (mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _)))⟩
  exact mul_le_mul_of_nonneg_left (by linarith [mul_le_of_le_one_right (sq_nonneg η) total]) (Nat.cast_nonneg _)

end ThreeQueryLCC.Guess
