import BeyondAlekhnovich.SecretList.Listed
import Shared.Probability.Concentration.Chernoff

/-!
# Sparse errors pick a thin combination out of the list

The estimate in the proof of Proposition 16.1. Each family of the list is given one LPN sample. The errors select only a
small fraction of the list, so by the Chernoff bound the widths of the selected families have a small sum.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity

variable {J R C : Type} [Fintype J] [Fintype R] [Fintype C] {ρ total η : ℝ} {𝒜 : Submodule F2 (Fam J R C)}

/-- The list needs no more entries than a family has. -/
theorem ThinlySpanned.exists_short (h : ThinlySpanned ρ total 𝒜) :
    ∃ (κ : Type) (_ : Fintype κ) (A : κ → Fam J R C) (width : κ → ℝ), Nonempty (κ ↪ J × R × C) ∧
      𝒜 = Submodule.span F2 (Set.range A) ∧ (∀ c, Thin (width c) (A c) ∧ 0 ≤ width c ∧ width c ≤ ρ) ∧ ∑ c, width c ≤ total := by
  obtain ⟨κ, _, A, w, rfl, thin, sum⟩ := h
  obtain ⟨ι, e, inj, spans, independent⟩ := exists_linearIndependent' F2 A
  have := Fintype.ofInjective e inj
  refine ⟨ι, this, A ∘ e, w ∘ e, Function.Embedding.nonempty_of_card_le ?_, spans.symm, fun _ => thin _, le_trans ?_ sum⟩
  · exact independent.fintype_card_le_finrank.trans_eq (by simp [Module.finrank_pi_fintype])
  · exact (Finset.sum_map Finset.univ ⟨e, inj⟩ w).symm.trans_le (Finset.sum_le_univ_sum_of_nonneg fun c => (thin c).2.1)

theorem pr_not_thin_combine {κ : Type} [Fintype κ] {A : κ → Fam J R C} {w : κ → ℝ}
    (thin : ∀ c, Thin (w c) (A c) ∧ 0 ≤ w c ∧ w c ≤ ρ) (hρ : 0 < ρ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (sparse : η * ∑ c, w c ≤ ρ)
    {t : ℕ} (ht : 6 ≤ t) : ((bernoulliBits κ η).pr fun e => ¬Thin (t * ρ) (combine A e)) ≤ 1 / 2 ^ t := by
  let X (c : κ) (b : F2) : ℝ := if b = 1 then w c / ρ else 0
  have mean : ∑ c, (bernoulliBit η).ex (X c) ≤ 1 := by
    simpa [X, ex_bernoulliBit h0 h1, ← Finset.mul_sum, ← Finset.sum_div, ← mul_div_assoc] using (div_le_one hρ).2 sparse
  have six : (6 : ℝ) ≤ t := by exact_mod_cast ht
  have tail := (Law.subPoisson_sum (fun _ => bernoulliBit η) Finset.univ X fun c _ b _ => by
    simp only [X]
    split_ifs
    exacts [⟨div_nonneg (thin c).2.1 hρ.le, (div_le_one hρ).2 (thin c).2.2⟩, by simp]).six_times (t := t)
      (by linarith) (by linarith)
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← one_div] at tail
  refine le_trans (Law.pr_mono _ fun e thick => le_of_not_gt fun small => thick ?_) tail
  refine (Thin.sum Finset.univ (ε := fun c => X c (e c) * ρ) fun c _ => ?_).mono (by rw [← Finset.sum_mul]; gcongr)
  rcases F2.eq_zero_or_one (e c) with h | h
  · simpa [X, h] using Thin.zero (J := J) (R := R) (C := C) le_rfl
  · simpa [X, h, hρ.ne'] using (thin c).1

/-- A thinly spanned space is the image of a linear map that sends almost every sparse vector to thin noise. -/
theorem ThinlySpanned.exists_planting (h : ThinlySpanned ρ total 𝒜) (hρ : 0 < ρ) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (sparse : η * total ≤ ρ) {t : ℕ} (ht : 6 ≤ t) : ∃ Λ : (J × R × C → F2) →ₗ[F2] Fam J R C, 𝒜 = LinearMap.range Λ ∧
      ((bernoulliBits (J × R × C) η).pr fun e => ¬Thin (t * ρ) (Λ e)) ≤ 1 / 2 ^ t := by
  obtain ⟨κ, _, A, w, ⟨f⟩, rfl, thin, sum⟩ := h.exists_short
  refine ⟨Fintype.linearCombination F2 A ∘ₗ LinearMap.funLeft F2 F2 f, ?_, ?_⟩
  · rw [LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.2 (LinearMap.funLeft_surjective_of_injective F2 F2 f f.injective)),
      Fintype.range_linearCombination]
  · have rare := pr_not_thin_combine thin hρ h0 h1 ((mul_le_mul_of_nonneg_left sum h0).trans sparse) ht
    rwa [bernoulliBits, Law.iid, ← Law.pi_map_comp (fun _ => bernoulliBit η) f.injective] at rare

end BeyondAlekhnovich
