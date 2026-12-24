import SearchToDecision.Solvers.Guessing
import SearchToDecision.Short.Subcodes

/-!
# Step 4: from one code in eight to nearly all codes (Lemma 10.1)

A weak solver works on an eighth of the codes, and therefore on a sixteenth of the subcodes of nearly every longer code. All the
subcodes have the same secret.
-/

noncomputable section
namespace SearchToDecision
open Complexity Matrix
open Fintype (card)

variable {F : Type} [Field F] [Fintype F] [Bits F] {M : Machine F} {k N : ℕ} {s p : ℝ}

/-- **Lemma 10.1 (amplifying the success probability).** Guess `u + v` further columns, and run the weak solver on a random
subcode. -/
theorem Machine.Finds.amplify (finds : M.Finds (Fin k) (Fin N) s p (1 / 8)) (hN : 0 < N) (hp : 0 ≤ p) (u v : ℕ)
    (room : k + N + u + v ≤ M.width) :
    M.Finds (Fin (k + v)) (Fin (N + u + v)) (s + 9) (p / 16 / (card F * (u + v + N)) ^ (u + v))
      (1 - (card F : ℝ) ^ u / (card F : ℝ) ^ k - 64 * (1 / (card F : ℝ) ^ u + 1 / (card F : ℝ) ^ v)) := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : M.Fits (Fin v ⊕ Fin k) := ⟨by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩
  have : M.Fits ((Fin u ⊕ Fin v) ⊕ Fin N) := ⟨by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩
  obtain ⟨κ, hκ, share⟩ := finds
  let φ (Y : Matrix (Fin k) (Fin N) F) : ℝ := if WorksOn κ p Y then 1 else 0
  have invariant : RowInvariant φ := fun S Y hS => if_congr (worksOn_unit_mul hS) rfl rfl
  replace share : 1 / 8 ≤ 𝔼 Y, φ Y := share.trans (Law.pr_eq ..).le
  let Long := Matrix (Fin v ⊕ Fin k) ((Fin u ⊕ Fin v) ⊕ Fin N) F
  let κ' (x : Long × Long) := (unif (Matrix (Fin u) (Fin v) F)).bind fun Δ => κ (subcode Δ x.1, subcode Δ x.2)
  have cost : M.Samples κ' (s + 8) := .mix _ fun Δ =>
    (hκ.comp (((Computes.subcode Δ).comp Computes.id.fst).pair ((Computes.subcode Δ).comp Computes.id.snd))).mono (by linarith)
  have guessed := finds_of_guess (p := p / 16) cost
    (fun P Z => ¬1 / 16 ≤ |subcodeMean φ P.toCols₁ P.toCols₂ Z - 𝔼 Y, φ Y|) le_rfl ?works
  case works =>
    intro P Z typical g S S' hS hS'
    obtain ⟨P₁, P₂, rfl⟩ : ∃ P₁ P₂, P = fromCols P₁ P₂ := ⟨_, _, (fromCols_toCols P).symm⟩
    rw [toCols₁_fromCols, toCols₂_fromCols, not_le, abs_lt] at typical
    calc p / 16 ≤ p * subcodeMean φ P₁ P₂ Z := by nlinarith only [typical.1, share, hp]
      _ = 𝔼 Δ : Matrix (Fin u) (Fin v) F, p * shortened φ (P₂ - P₁ * Δ) Z := (Law.ex_const_mul ..).symm
      _ ≤ _ := le_of_le_of_eq (Law.ex_mono _ fun Δ => ?_) (Law.pr_bind ..).symm
    by_cases full : (P₂ - P₁ * Δ).rank = card (Fin v)
    · obtain ⟨Y, R, hR, value, first, second⟩ := subcode_instance Δ full Z g hS hS'
      simp only [value φ invariant, first, second]
      by_cases works : WorksOn κ p Y
      · simpa [φ, works] using works g 1 R isUnit_one hR
      · simpa [φ, works] using Law.pr_nonneg ..
    · rw [shortened, reduced_of_rank_ne _ full, mul_zero]
      exact Law.pr_nonneg ..
  refine (guessed.reindex (by simp [add_comm]) (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)).mono (by linarith)
    (by simp) ?_
  have rare := subcodeMean_concentrates (Fin u) (Fin v) invariant (fun Y => by simp only [φ]; split <;> norm_num)
    (β := 1 / 16) (by norm_num)
  rw [mean_fromCols]
  simp only [toCols₁_fromCols, toCols₂_fromCols, Law.pr_not, Law.ex_sub, Law.ex_const]
  simp only [Fintype.card_fin] at rare
  linear_combination rare

end SearchToDecision
