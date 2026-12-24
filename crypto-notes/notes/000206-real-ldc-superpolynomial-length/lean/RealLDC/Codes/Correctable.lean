import RealLDC.Codes.Length

/-!
# Locally correctable codes (Section 3)

A linear correctable code is decodable, if we take independent positions as the message.
-/

noncomputable section

namespace RealLDC

open Finset Filter Module Real

variable {𝔽 : Type} [RCLike 𝔽] {n q : ℕ} {ρ : ℝ}

/-- A linear code has a systematic encoding, in which position `p j` stores the `j`th symbol of the message. -/
theorem exists_systematic (C : Submodule 𝔽 (Fin n → 𝔽)) :
    ∃ (enc : (Fin (finrank 𝔽 C) → 𝔽) ≃ₗ[𝔽] C) (p : Fin (finrank 𝔽 C) → Fin n), ∀ x j, (enc x).1 (p j) = x j := by
  -- The positions span the dual of the code. Choose a basis among them, and take the dual basis.
  let position (v : Fin n) : Dual 𝔽 C := LinearMap.proj v ∘ₗ C.subtype
  have top : Submodule.span 𝔽 (Set.range position) = ⊤ := Submodule.span_eq_top_of_ne_zero fun c ne =>
    Set.exists_range_iff.2 (Function.ne_iff.1 (mt Submodule.coe_eq_zero.1 ne))
  have basis := Submodule.exists_fun_fin_finrank_span_eq 𝔽 (Set.range position)
  rw [top, finrank_top, Subspace.dual_finrank_eq] at basis
  obtain ⟨f, mem, spans, independent⟩ := basis
  choose p hp using mem
  let message := (evalEquiv 𝔽 C).trans (Basis.mk independent spans.ge).dualBasis.equivFun
  refine ⟨message.symm, p, message.surjective.forall.2 fun c j => ?_⟩
  rw [message.symm_apply_apply]
  simp [message, ← hp, position]

/-- A linear correctable code is decodable. -/
theorem IsLocallyCorrectable.exists_decodable {C : Submodule 𝔽 (Fin n → 𝔽)} (h : IsLocallyCorrectable q ρ C) :
    ∃ enc : (Fin (finrank 𝔽 C) → 𝔽) →ₗ[𝔽] Fin n → 𝔽, LinearMap.range enc = C ∧ IsLocallyDecodable q ρ enc := by
  obtain ⟨enc, p, systematic⟩ := exists_systematic C
  obtain ⟨ε, pos, A, hA⟩ := h
  exact ⟨C.subtype ∘ₗ enc.toLinearMap, by simp [LinearMap.range_comp], ε, pos, fun j => A (p j),
    fun x j w close => systematic x j ▸ hA _ (enc x).2 (p j) w close⟩

theorem correctable_dimension_bound : CorrectableDimensionBound := by
  intro q ρ δ ρ0 δ0
  obtain ⟨t, ht⟩ := exists_nat_gt (1 / δ)
  obtain ⟨K, long⟩ := eventually_atTop.1 (superpolynomial_length q t ρ ρ0)
  have large : ∀ᶠ n : ℕ in atTop, K ≤ (n : ℝ) ^ δ := by growth
  filter_upwards [large, eventually_ge_atTop 1] with n large n1 𝔽 _ C h
  obtain ⟨enc, -, decodable⟩ := h.exists_decodable
  generalize finrank 𝔽 C = k at enc decodable
  rcases le_total k K with small | big
  · exact (Nat.cast_le.2 small).trans large
  refine (lt_of_pow_lt_pow_left₀ t (by positivity) ?_).le
  calc (k : ℝ) ^ t < n ^ (1 : ℝ) := by rw [rpow_one]; exact_mod_cast long k big 𝔽 n enc decodable
    _ ≤ n ^ (δ * t) := rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 n1) ((div_le_iff₀' δ0).1 ht.le)
    _ = _ := by rw [rpow_mul n.cast_nonneg, rpow_natCast]

/-- The definition can be met: the repetition code is corrected by reading one random position. -/
theorem isLocallyCorrectable_repetition [NeZero n] (hρ : ρ < 1) :
    IsLocallyCorrectable 1 ρ (Submodule.span 𝔽 {(1 : Fin n → 𝔽)}) := by
  refine ⟨1 - ρ, sub_pos.2 hρ, fun _ => .sample id, fun c hc v w close => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.1 hc
  exact Decoder.sample_outputs id close

end RealLDC
