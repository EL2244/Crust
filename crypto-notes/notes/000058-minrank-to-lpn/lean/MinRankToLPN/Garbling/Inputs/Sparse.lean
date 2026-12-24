import MinRankToLPN.Garbling.Inputs.Construction

/-!
# The noise of the inputs is sparse

At the secret input only samples whose literals are all active count, and their secrets are known. So by the merging identity the value
is a sum of `H` products, plus the remainders. Each product has `g` binary factors, which the constants make uniform.
-/

noncomputable section
namespace MinRankToLPN.Pads
open Complexity Cryptography PlainMinRank Module

variable {K B S : Type} [Field K] [Algebra F2 K] {g r m k M D pads H size w : ℕ}

/-- Switching each factor by one literal switches the product by their conjunction. -/
theorem productNoise_factorsAt (ξ : Fin pads × Term g M → Sample K B S g r m k) (x : Str M) (j : Fin pads) :
    (productNoise fun u => factorsAt ξ x u j) = ∑ t, value t x • productNoise (ξ (j, t)).factor := by
  refine funext fun c => ?_
  rw [Finset.sum_apply]
  rcases c with ⟨a, _ | ℓ⟩
  · simp only [Pi.smul_apply, productNoise, Option.elim, smul_zero, Finset.sum_const_zero]
  · simp only [Pi.smul_apply, productNoise, Option.elim, factorsAt, Fintype.sum_prod_type, Finset.smul_sum, value,
      Finset.prod_smul]

/-- A product of `g` uniform bits and anything else is nonzero with probability at most `2⁻ᵍ`. -/
theorem pr_product_ne_zero {φ : Fin (g + 1) → Fin m → K} (bits : ∀ u ≠ 0, IsBit (φ u)) :
    ((unif (Str g)).pr fun ρ => ∏ u, (constants ρ u + φ u) ≠ 0) ≤ 1 / 2 ^ g := by
  choose b hb using fun u : Fin g => isBit_iff.1 (bits u.succ u.succ_ne_zero)
  refine (Law.pr_mono _ fun ρ ne => funext fun u => ?_).trans ((pr_unif_eq fun u => b u + 1).trans (by simp)).le
  refine (F2.add_one_eq_of_ne fun same => ne (Finset.prod_eq_zero (Finset.mem_univ u.succ) ?_)).symm
  rw [constants, Fin.cons_succ, hb, same]
  exact ZModModule.add_self _

variable [Fintype B] [Fintype S] (L : Layout (Term g M × Fin r) B S g D pads H) (π : (Fin pads × Term g M) × Fin k ↪ Fin size)

/-- The contribution of the inputs to the weighted sum: the merged products, and the remainders of the active samples. -/
theorem opened_apply_self (ρ : Str g) (ξ : Fin pads × Term g M → Sample K B S g r m k) (x : Str M) :
    (inputPads L π ρ ξ).opened x x = (fun ω => ∑ h, ∏ u, (constants ρ u + L.factor (factorsAt ξ x u) h u ω)) +
      along L ((fun p => (ξ p).noise) + fun p => productNoise (ξ p).factor) x := by
  have merged : (fun ω => ∑ h, ∏ u, (constants ρ u + L.factor (factorsAt ξ x u) h u ω)) =
      along L (fun p => productNoise (ξ p).factor) x + crossTerms L ρ ξ x := by
    rw [along_eq_spread, crossTerms, ← Finset.sum_add_distrib]
    simp only [← productNoise_factorsAt, ← map_add]
    exact funext fun ω => ((Finset.sum_apply ..).trans (L.identity (constants ρ) (factorsAt ξ x) ω)).symm
  have active : along L (fun p => (ξ p).opened x p.2) x = along L (fun p => (ξ p).noise) x := by
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : x (p.2 0).1 = (p.2 0).2
    · simp only [Sample.opened, ite_eq_left h]
    · simp only [value_eq_zero 0 h, zero_smul]
  rw [opened_inputPads, map_add, Pi.add_apply, Pi.add_apply, merged, active]
  cancel_pairs

/-- The value leaves the span of the remainders only where one of the `H` products is nonzero. -/
theorem outliers_opened {ξ : Fin pads × Term g M → Sample K B S g r m k} (shape : ∀ p, HasFactors w (ξ p).noise (ξ p).factor)
    {w' : ℕ} (room : Fintype.card (Fin pads × Term g M) * w ≤ w') (x : Str M) :
    ((unif (Str g)).ex fun ρ => outliers w' ((inputPads L π ρ ξ).opened x x)) ≤ H / 2 ^ g * D := by
  classical
  choose bits Λ small remainder using shape
  let Noisy (ω : Fin D) (ρ : Str g) := ∃ h, ∏ u, (constants ρ u + L.factor (factorsAt ξ x u) h u ω) ≠ 0
  have dim : finrank K (⨆ p, Λ p : Submodule K (Fin m → K)) ≤ w' :=
    ((Submodule.finrank_iSup_le Λ).trans (Finset.sum_le_card_nsmul _ _ w fun p _ => small p)).trans room
  have count (ρ) : outliers w' ((inputPads L π ρ ξ).opened x x) ≤ (Finset.univ.filter fun ω => Noisy ω ρ).card := by
    refine le_trans (Nat.sInf_le ⟨_, dim, rfl⟩) ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_le_card fun ω h => Finset.mem_filter.2 ⟨Finset.mem_univ _, not_forall.1 fun zero => (Finset.mem_filter.1 h).2 ?_⟩
    rw [opened_apply_self, Pi.add_apply, Finset.sum_eq_zero fun h _ => zero h, zero_add, along_apply, Finset.sum_apply]
    exact Submodule.sum_mem _ fun p _ => Submodule.mem_iSup_of_mem p <| (Λ p).smul_of_tower_mem (value p.2 x) <|
      Submodule.sum_mem _ fun c _ => (Λ p).smul_of_tower_mem (L.merger.spread p.1 ω c) (remainder p c)
  have rare (ω) : (unif (Str g)).pr (Noisy ω) ≤ Fintype.card (Fin H) * (1 / 2 ^ g) :=
    Law.pr_exists_le_card_mul_const _ fun h => pr_product_ne_zero fun u ne =>
      L.isBit_factor (fun j p a ℓ => (bits _ u ne _ _ _).smul _) _ _ _
  calc _ ≤ (unif (Str g)).ex fun ρ => ((Finset.univ.filter fun ω => Noisy ω ρ).card : ℝ) :=
        Law.ex_mono _ fun ρ => Nat.cast_le.2 (count ρ)
    _ ≤ ∑ _ : Fin D, (Fintype.card (Fin H) * (1 / 2 ^ g) : ℝ) :=
        (Law.ex_card_filter _ _ Noisy).trans_le (Finset.sum_le_sum fun ω _ => rare ω)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end MinRankToLPN.Pads
