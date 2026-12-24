import RelaxedFold
/-! The hypotheses of the fold bounds hold together, for a keyed item at h = 128 and any n = 2^l h. -/
namespace EncryptedRunProofs.RelaxedPreimages
open Finset

/-- For any key, the item whose first top part is c = 2^100 has no preimage within the slack, for monomial or for ternary
challenges, at b = 2, B_u = 2^8 and the modulus of `moduli_params`. Two copies of it still pass some folds. -/
theorem short_pass_instance (l p P Q T : ℕ) (g K0 K1 : Fin 4 → Rn (l + 7)) :
    ∃ (ζ : ℂ) (hζ : ζ ^ 2 ^ (l + 7) = -1) (Q0 : ℕ) (c : ℤ), Q0 = ∏ i, factors i ∧ c = 2 ^ 100 ∧
    let φ := canon (l + 7) ζ hζ
    let Ψ := PsiK p P Q Q0 T g K0 K1
    let sz := szK (D := Fin 4) φ (2 ^ 30) (2 ^ 30) (2 ^ 8)
    let ξ := (AdjoinRoot.root _ : Rn (l + 7)) ^ 2 ^ l
    let y := (modK (Rn (l + 7)) P Q Q0).mkQ (0, 0, 0, (c : Rn (l + 7)), 0)
    IsSize φ sz ∧ ξ ^ 2 ^ 7 = -1 ∧ ‖φ ξ‖ ≤ 1 ∧ ¬ Short Ψ sz ((2 : Rn (l + 7)) • y) (2 * (2 ^ 7 : ℕ) * 2) ∧
      ¬ Short Ψ sz y (2 * 2) ∧ ∃ f : Fin 2 → Fin (2 * 2 ^ 7), Short Ψ sz (∑ j, ξ ^ (f j : ℕ) • y) 2 := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (n := 2 ^ (l + 7)) (by positivity)
  obtain ⟨Q0, hQ⟩ : ∃ Q0, Q0 = ∏ i, factors i := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = 2 ^ 100 := ⟨_, rfl⟩
  refine ⟨ζ, hζ, Q0, c, hQ, hc, ?_⟩
  have m : (2 : ℤ) ^ 196 < Q0 := by exact_mod_cast hQ ▸ moduli_params.2.1
  clear hQ
  intro φ Ψ sz ξ y
  have hs : IsSize φ sz := szK_size _ _ _ _ (by positivity) (by positivity) (by positivity)
  have far : ∀ (c : ℤ) (S : ℝ), 2 ^ 100 ≤ c → c ≤ 2 ^ 101 → S ≤ 512 →
      ¬ Short Ψ sz ((modK (Rn (l + 7)) P Q Q0).mkQ (0, 0, 0, (c : Rn (l + 7)), 0)) S := by
    rintro c S c0 c1 hS ⟨w, e, n⟩
    have e := (Submodule.Quotient.eq _).1 e
    simp only [modK, Submodule.mem_prod, Ideal.mem_span_singleton] at e
    have a := no_lift _ ζ hζ _ c (2 ^ 17) (fun k => by
      have : (2 : ℤ) ^ 17 < |c + Q0 * k| := by
        rcases le_or_gt 0 k with h | h
        · exact lt_abs.2 (.inl (by nlinarith))
        · exact lt_abs.2 (.inr (by nlinarith))
      exact_mod_cast this) w.2.2.2.1 e.2.2.2.1
    have b : ‖φ w.2.2.2.1‖ / 2 ^ 8 ≤ S :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans n
    rw [div_le_iff₀ (by positivity)] at b
    linarith
  refine ⟨hs, (ring_xi l 7 ζ hζ).1, (ring_xi l 7 ζ hζ).2, ?_, far _ _ hc.ge (by omega) (by norm_num), ?_⟩
  · have := far (2 * c) (2 * (2 ^ 7 : ℕ) * 2) (by omega) (by omega) (by norm_num)
    rw [← map_smul]
    simpa only [Prod.smul_mk, smul_eq_mul, mul_zero, Int.cast_mul, Int.cast_ofNat] using this
  · classical
    have := short_pass_tight Ψ sz 2 (by simp [sz, szK, Pi.zero_def.symm]) ξ (2 ^ 7) (ring_xi l 7 ζ hζ).1 y
    by_contra n
    rw [filter_eq_empty_iff.2 fun f _ h => n ⟨f, h⟩, card_empty] at this
    omega

#print axioms short_pass_instance
end EncryptedRunProofs.RelaxedPreimages
