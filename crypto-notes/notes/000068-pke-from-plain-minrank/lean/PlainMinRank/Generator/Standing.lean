import PlainMinRank.Generator.Program
import PlainMinRank.Generator.Planted
import PlainMinRank.SingleMatrices

/-!
# The standing assumptions from pads, hints and a generator (Section 24)

The number `ξ` may grow, so its powers are counted. The planted relation has about `2 ^ z` terms with `z = ξ¹⁴ L⁴ d`, and the
decomposition that turns it into a planted system needs `ξ³⁴ z` index bits. That is the source of the condition on `ξ⁴⁸ L⁴ d`.
-/

namespace PlainMinRank.Tests.PadsAndHints
open Program

variable {𝒟 : Tests} {ε ε' : ℝ} {ξ c ρ lam N q₀ M : ℕ}

theorem exists_multiple_near {a n : ℕ} (pos : 0 < a) (le : a ≤ n) : ∃ ν, a * ν ≤ n ∧ n ≤ 2 * (a * ν) := by
  have := Nat.le_mul_of_pos_right a (Nat.div_pos le pos)
  have := Nat.div_add_mod n a
  have := Nat.mod_lt n pos
  exact ⟨n / a, by omega⟩

theorem unit_le (h : 𝒟.PadsAndHints ε ξ c ρ lam N q₀ M) : 4 * q₀ ≤ 4 * ρ * q₀ :=
  Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 4 h.rho_pos)

/-- Section 21 supplies the pads of Section 23. -/
theorem supplies (h : 𝒟.PadsAndHints ε ξ c ρ lam N q₀ M) : Supplies 𝒟 ((2 ^ (11 * N) : ℕ) * ε) ρ lam N (4 * ρ * q₀) := by
  have unit := h.unit_le
  have large := h.unit_large
  refine ⟨⟨h.rho_pos, h.lam_pos, ?_, le_trans (by have := h.large; omega) (Nat.pow_le_pow_left (show q₀ ≤ _ by omega) 2)⟩,
    fun d l hd hl short => ?_, fun i q d H l hi hq hd hl short => ?_, fun q r s l zones low ratio hs fits short => ?_⟩
  · rw [h.rho_eq, h.lam_eq]
    have := h.two_le_c
    have := h.two_le_xi
    linarith only [Nat.le_mul_of_pos_right (c ^ 3 * ξ ^ 6) (show 0 < c * ξ ^ 2 by positivity), Nat.zero_le (c ^ 3 * ξ ^ 6)]
  · have root := h.sqrt_le (n := l) (by omega)
    exact Pad.mono (h.familyPad (g := q₀ + q₀) ⟨q₀, rfl⟩ (by omega) (by linarith only [hd])
      (by linarith only [hl, short, (lam * d).zero_le]) hl (by omega)) (h.loss_le (by omega))
      (two_pow_le (le_of_eq (by ring))) (compression_mono two_pow_le two_pow_le)
  · exact (h.shortForm _ (by omega) hd hl (by omega) (by omega)).mono (h.loss_mul_le (by omega)) le_rfl le_rfl
  · exact h.twoSidedForm (mul_comm r q) (by rw [hs]; ring) zones (by omega) ratio fits (by omega)

/-- **Lemma 21.9.** Pads on single matrices and hinting circuits meet the hypotheses of Proposition 10.1. -/
theorem canDecompose (h : 𝒟.PadsAndHints ε ξ c ρ lam N q₀ M) {A F ν z d : ℕ} (hF : 2 ≤ F) (hA : 0 < A) (hν : ν ≤ N)
    (width : F * ν ≤ A * N) (hd : 4 * ρ * q₀ ≤ d) (large : 50 * (lam * F * (A * d)) ≤ z)
    (small : 2 ^ 23 * c * F ^ 2 * lam ^ 2 * ρ ^ 2 * z ≤ ν) (loss : (2 ^ (3 * (A * N) + 4 * N) : ℕ) * ε ≤ ε') :
    𝒟.CanDecompose ε' ρ lam c M F ν z := by
  have unit := h.unit_le
  have hundred := h.unit_large
  have h₁ := Nat.le_mul_of_pos_left d hA
  have h₂ := Nat.le_mul_of_pos_left (A * d) (Nat.mul_pos h.lam_pos (show 0 < F by omega))
  have square : F * ν ≤ A * d * (A * d) := width.trans <| (mul_assoc A d _).ge.trans' <| Nat.mul_le_mul_left A <|
    le_trans (by linarith only [h.large, N.zero_le]) (Nat.mul_le_mul (show q₀ ≤ d by omega) (show q₀ ≤ A * d by omega))
  refine ⟨⟨h.rho_pos, h.lam_pos, h.two_le_c, h.two_le_inputs, hF⟩, fun l d' g even hg hd' hN hl short => ?_,
    fun k two hk => (h.hints k two (hk.trans (two_pow_le hν))).imp fun _ hint => ⟨hint.1, hint.2.mono ((h.le_loss _).trans loss)⟩,
    h.fewInputs.trans two_pow_le, small, ?_⟩
  · have := Nat.mul_self_le_mul_self_iff.1 ((Nat.sqrt_le l).trans (short.trans square))
    exact Pad.mono (h.familyPad even (by omega) hd' (hN.trans hν) hl (by omega)) ((h.loss_le (by omega)).trans loss) le_rfl
      subset_rfl
  · refine le_trans ?_ (Nat.pow_le_pow_left large 2)
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ square) (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)).trans_eq (by ring)

/-- The same with the powers of `ξ` counted. For `F` up to `A ξ⁶` and `z = Z ξ¹⁴ D`, the tensor needs about `ξ⁴⁸ D` index bits. -/
theorem canDecompose_of_long (h : 𝒟.PadsAndHints ε ξ c ρ lam N q₀ M) {A Z F ν D : ℕ} (two : 2 ≤ F) (hF : F ≤ A * ξ ^ 6)
    (hZ : 50 * (2 ^ 30 * c ^ 3 * A * A) ≤ Z) (hD : 4 * ρ * q₀ ≤ D) (low : 9 * 2 ^ 91 * c ^ 9 * A ^ 3 * Z * (ξ ^ 48 * D) ≤ F * ν)
    (high : F * ν ≤ A * N) (hν : ν ≤ N) (loss : (2 ^ (3 * (A * N) + 4 * N) : ℕ) * ε ≤ ε') :
    𝒟.CanDecompose ε' ρ lam c M F ν (Z * (ξ ^ 14 * D)) := by
  have hξ := h.two_le_xi
  refine h.canDecompose two (Nat.pos_of_ne_zero (by rintro rfl; omega)) hν high hD ?_
    (Nat.le_of_mul_le_mul_left (c := F) (le_trans ?_ low) (by omega)) loss
  · calc _ ≤ 50 * (lam * (A * ξ ^ 6) * (A * D)) := by gcongr
      _ ≤ _ := Nat.le_mul_of_pos_right _ (show 0 < ξ ^ 2 by positivity)
      _ = 50 * (2 ^ 30 * c ^ 3 * A * A) * (ξ ^ 14 * D) := by rw [h.lam_eq]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ hZ
  · calc _ ≤ A * ξ ^ 6 * (2 ^ 23 * c * (A * ξ ^ 6) ^ 2 * lam ^ 2 * ρ ^ 2 * (Z * (ξ ^ 14 * D))) := by gcongr
      _ = _ := by rw [h.lam_eq, h.rho_eq]; ring

/-- **Proposition 23.2 followed by Lemma 22.2.** The planted system on `n` index bits comes from a relation with `2 ^ (3ν)`
members, on about a tenth of those bits. -/
theorem plantedSystem (h : 𝒟.PadsAndHints ε ξ c ρ lam N q₀ M) {L d ν z n : ℕ} (generator : 𝒟.ProgramGenerator ε (4 * ρ * q₀) L d)
    (hL : 3 ≤ L) (can : 𝒟.CanDecompose ε' ρ lam c M (8000 * lam) ν z) (terms : 2 ^ 38 * ρ ^ 7 * (L ^ 4 * d) * 2 ≤ z)
    (below : 1000 * (lam * ν) ≤ n) (above : n ≤ 2000 * (lam * ν)) (hn : n ≤ N) (loss : (2 ^ (14 * N) : ℕ) * ε ≤ ε') :
    𝒟.PlantedSystem ((2 ^ n : ℕ) * ε') (8 / 5) (1 / 4) n := by
  have pos : 0 < d ∧ 2 ≤ N := by have := generator.output_le; have := h.unit_le; have := h.unit_large; have := h.fits; omega
  obtain ⟨hρ, hlam, hc, -⟩ := can.valid
  have ordered : z ≤ ν ∧ ν ≤ lam * ν :=
    ⟨(Nat.le_mul_of_pos_left z (by positivity)).trans can.small, Nat.le_mul_of_pos_left ν hlam⟩
  have relation := h.supplies.plantedRelation (d₀ := 3 * ν) (H := 100 * (lam * ν)) (generator.mono (h.le_loss _)) hL pos.1 le_rfl
    (by omega) (by rw [mul_left_comm lam]; omega) (by omega)
  refine PlantedRelation.plantedSystem (Mimics.mono relation ?_) can le_rfl (by omega) (by omega) (by rw [mul_assoc 8000]; omega)
    (by rw [← pow_mul]; exact two_pow_le terms)
  refine le_trans ?_ ((h.loss_mul_le (a := N + 2 + N) (a' := 11 * N) (by omega)).trans loss)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (h.nonneg.trans (h.le_loss _))
  push_cast [pow_add]
  linarith only [show (0 : ℝ) ≤ 2 ^ N * 2 ^ N by positivity]

/-- There are a decomposition and a planted system on `n` index bits, as soon as `n` exceeds a constant times `ξ⁴⁸ L⁴ d`. -/
theorem exists_standing (c F : ℕ) (hF : 2 ≤ F) : ∃ B C, 0 < B ∧ ∀ {𝒟 : Tests} {ε ε' : ℝ} {ξ ρ lam N q₀ M L d n : ℕ},
    𝒟.PadsAndHints ε ξ c ρ lam N q₀ M → 𝒟.ProgramGenerator ε (4 * ρ * q₀) L d → 3 ≤ L → B * (ξ ^ 48 * L ^ 4 * d) ≤ n → n ≤ N →
    (2 ^ (C * N) : ℕ) * ε ≤ ε' → (∃ z, 𝒟.CanDecompose ε' ρ lam c M F n z) ∧ 𝒟.PlantedSystem ε' (8 / 5) (1 / 4) n := by
  have above (a b : ℕ) : ∃ X, a ≤ X ∧ b ≤ X ∧ 8 ≤ X := ⟨a + b + 8, by omega⟩
  obtain ⟨A, F_le, lam_le, hA⟩ := above F (8000 * (2 ^ 30 * c ^ 3))
  obtain ⟨Z, terms, hZ, -⟩ := above (2 ^ 39 * (48 * c) ^ 7) (50 * (2 ^ 30 * c ^ 3 * A * A))
  obtain ⟨B, long, wide, hB⟩ := above (9 * 2 ^ 91 * c ^ 9 * A ^ 3 * Z) (1000 * (2 ^ 30 * c ^ 3))
  refine ⟨B, 3 * A + 5, by omega, ?_⟩
  intro 𝒟 ε ε' ξ ρ lam N q₀ M L d n h generator hL enough hn loss
  rw [show (3 * A + 5) * N = 3 * (A * N) + 5 * N by ring] at loss
  rw [mul_assoc (ξ ^ 48)] at enough
  have hξ : 0 < ξ := two_pos.trans_le h.two_le_xi
  have hD : 4 * ρ * q₀ ≤ L ^ 4 * d := generator.output_le.trans (Nat.le_mul_of_pos_left d (by positivity))
  replace long := (Nat.mul_le_mul_right _ long).trans enough
  replace wide : 1000 * lam ≤ n := by
    rw [h.lam_eq, ← mul_assoc]
    exact (Nat.mul_le_mul wide ((Nat.pow_le_pow_right hξ (by omega)).trans
      (Nat.le_mul_of_pos_right _ (by have := h.unit_le; have := h.unit_large; omega)))).trans enough
  refine ⟨⟨_, h.canDecompose_of_long hF (F_le.trans (Nat.le_mul_of_pos_right A (Nat.pow_pos hξ))) hZ hD
    (long.trans (Nat.le_mul_of_pos_left n (by omega))) (Nat.mul_le_mul F_le hn) hn ((h.loss_le (by omega)).trans loss)⟩, ?_⟩
  obtain ⟨ν, below, above⟩ := exists_multiple_near (Nat.mul_pos (by omega) h.lam_pos) wide
  rw [mul_assoc] at below above
  have ordered : ν ≤ lam * ν ∧ 8000 * lam * ν = 8000 * (lam * ν) ∧ 8 * N ≤ A * N :=
    ⟨Nat.le_mul_of_pos_left ν h.lam_pos, mul_assoc _ _ _, Nat.mul_le_mul_right N hA⟩
  have can := h.canDecompose_of_long (F := 8000 * lam) (ν := ν) (by have := h.lam_pos; omega)
    (by rw [h.lam_eq, ← mul_assoc]; exact Nat.mul_le_mul_right _ lam_le) hZ hD (long.trans (by omega)) (by omega) (by omega)
    le_rfl
  refine Mimics.mono (h.plantedSystem generator hL can ?_ below (by omega) hn (h.loss_le (by omega)))
    ((h.loss_mul_le (by omega)).trans loss)
  rw [h.rho_eq]
  exact le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ terms)

end PlainMinRank.Tests.PadsAndHints
