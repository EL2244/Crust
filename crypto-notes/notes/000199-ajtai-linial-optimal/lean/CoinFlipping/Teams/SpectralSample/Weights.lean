import CoinFlipping.Teams.Basic
import Shared.Probability.Concentration.Jensen

/-!
# Weights on tuples

The quantities in Lemma 7.1, and the two ways of building new weights: averages and pairs. Where the paper has a
probability distribution of full support, we allow positive weights of total at most 1.
-/

noncomputable section

namespace CoinFlipping

open Finset Real

/-- Positive weights on the `j`-tuples of players, of total at most 1. -/
structure TupleWeights (n j : ℕ) where
  weight : (Fin j → Fin n) → ℝ
  pos : ∀ U, 0 < weight U
  total : ∑ U, weight U ≤ 1

namespace TupleWeights

variable {n j : ℕ} (w : TupleWeights n j) {S : Finset (Fin n)} {U : Fin j → Fin n}

/-- The paper's `w[S] ^ (-1 / 3j)`, where `w[S]` is the least weight of a tuple of elements of `S`. It is 0 if there is
no such tuple. -/
def rarity (S : Finset (Fin n)) : ℝ := ⨆ U : {U : Fin j → Fin n // ∀ k, U k ∈ S}, w.weight U ^ (-(3 * j : ℝ)⁻¹)

/-- The left side of (7.1): the mean of `8 ^ (-|S| / j) w[S] ^ (-1 / 3j)` over the spectral sample. -/
def cost (f : (Fin n → Bool) → Bool) : ℝ := (spectralSample f).ex fun S => 2 ^ (-(3 * #S / j : ℝ)) * w.rarity S

theorem le_rarity (h : ∀ k, U k ∈ S) : w.weight U ^ (-(3 * j : ℝ)⁻¹) ≤ w.rarity S :=
  Finite.le_ciSup (fun U : {U : Fin j → Fin n // ∀ k, U k ∈ S} => w.weight U ^ (-(3 * j : ℝ)⁻¹)) ⟨U, h⟩

/-- To prove something of the rarity of `S`, consider a lightest tuple in `S`. -/
theorem rarity_cases (S : Finset (Fin n)) :
    w.rarity S = 0 ∨ ∃ U : Fin j → Fin n, (∀ k, U k ∈ S) ∧ w.rarity S = w.weight U ^ (-(3 * j : ℝ)⁻¹) := by
  rcases isEmpty_or_nonempty {U : Fin j → Fin n // ∀ k, U k ∈ S} with h | h
  · exact .inl (Real.iSup_of_isEmpty _)
  · obtain ⟨U, hU⟩ : ∃ U, _ = w.rarity S := exists_eq_ciSup_of_finite
    exact .inr ⟨U, U.2, hU.symm⟩

theorem rarity_nonneg (S : Finset (Fin n)) : 0 ≤ w.rarity S := iSup_nonneg fun U => rpow_nonneg (w.pos U).le _

/-- The average of random weights. -/
def average {Ω : Type} (μ : Law Ω) (w : Ω → TupleWeights n j) : TupleWeights n j where
  weight U := μ.ex fun ω => (w ω).weight U
  pos U := μ.ex_pos fun ω => (w ω).pos U
  total := by rw [← Law.ex_sum]; exact μ.ex_le_const fun ω => (w ω).total

/-- The weights `w ⊗ w` on tuples of twice the length. -/
def pairs : TupleWeights n (j + j) where
  weight U := w.weight (U ∘ Fin.castAdd j) * w.weight (U ∘ Fin.natAdd j)
  pos _ := mul_pos (w.pos _) (w.pos _)
  total := by
    refine ((Fin.appendEquiv j j).symm.sum_comp fun p => w.weight p.1 * w.weight p.2).trans_le ?_
    rw [Fintype.sum_prod_type, ← sum_mul_sum]
    exact mul_le_one₀ w.total (sum_nonneg fun U _ => (w.pos U).le) w.total

theorem rarity_pairs_le (S : Finset (Fin n)) : w.pairs.rarity S ≤ w.rarity S := by
  obtain h | ⟨U, hU, h⟩ := w.pairs.rarity_cases S <;> rw [h]
  · exact w.rarity_nonneg S
  rw [show -(3 * (j + j : ℕ) : ℝ)⁻¹ = -(3 * j : ℝ)⁻¹ * (1 / 2) by push_cast; ring, rpow_mul (w.pairs.pos U).le,
    ← sqrt_eq_rpow, ← sqrt_mul_self (w.rarity_nonneg S)]
  refine sqrt_le_sqrt ((mul_rpow (w.pos _).le (w.pos _).le).trans_le ?_)
  exact mul_le_mul (w.le_rarity fun _ => hU _) (w.le_rarity fun _ => hU _) (rpow_nonneg (w.pos _).le _)
    (w.rarity_nonneg S)

end TupleWeights

end CoinFlipping
