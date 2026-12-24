import OilAndVinegar.Mosaic.Rounds
import OilAndVinegar.Statements.Steps

/-!
# The mosaic lemma (Sections 3 and 7)

One encoding (`Mosaic/OneEncoding`) is a noisy mosaic that looks random and has few colors, but its grid is much smaller
than its tiles. A constant number of rounds, each of which makes tiles out of the mosaics so far (`Mosaic/Composition`),
makes the grid large enough for Bob. The sizes are chosen in `Mosaic/Parameters` and `Mosaic/Rounds`.
-/

noncomputable section
namespace OilAndVinegar
open Complexity Cryptography Filter Mosaic

variable {F : Type} [Field F] [Fintype F] [Coded F] [Bits F] {ops : Operators F} {γ c₀ : ℝ}

/-- An encoding of a single mosaic, with the right sizes, is what the lemma asks for. -/
theorem HasEncoding.mosaics {m K : ℕ → ℕ} {δ : ℕ → ℝ} (h : HasEncoding F m K δ (fun ℓ => ℓ) fun _ => 1)
    (hm : PTime enc m) (hK : PTime enc K)
    (large_grid : ∀ᶠ ℓ : ℕ in atTop, 2 * (ℓ : ℝ) ^ 2 ≤ (m ℓ : ℝ) ^ γ ∧ m ℓ ≤ (ℓ : ℝ) ^ (3 / γ))
    (few_colors : ∀ᶠ ℓ : ℕ in atTop, K ℓ ≤ (ℓ : ℝ) ^ γ) (positive : ∀ ℓ, 0 < m ℓ)
    (low : ∀ᶠ ℓ : ℕ in atTop, 8 * δ ℓ * (ℓ * m ℓ : ℝ) ^ c₀ < 1) : ∃ M : Mosaics F, M.Suitable γ c₀ := by
  obtain ⟨pattern, noise, computable, _, shared, random⟩ := h
  refine ⟨⟨m, K, pattern, fun ℓ => (noise ℓ).map (· 0)⟩,
    { computable := ⟨hm.polyTime, hK.polyTime, computable.polyTime⟩, samplable := samplableOver_iff.2 (by polytime)
      large_grid, few_colors, low_rank := ?_, look_random := ?_ }⟩
  · filter_upwards [shared, low, eventually_gt_atTop 0] with ℓ shared low ℓ_pos _ possible
    obtain ⟨E, hE, rfl⟩ := Law.mem_support_map.1 possible
    have side : (0 : ℝ) < ℓ * m ℓ := by exact_mod_cast Nat.mul_pos ℓ_pos (positive ℓ)
    have rank : (E 0).rank ≤ 2 * (δ ℓ * (ℓ * m ℓ)) := by simpa using (shared E hE).rank_le 0
    rw [Real.rpow_sub side, Real.rpow_one, lt_div_iff₀ (by positivity)]
    calc _ ≤ 4 * (2 * (δ ℓ * (ℓ * m ℓ))) * (ℓ * m ℓ : ℝ) ^ c₀ := by gcongr
      _ = 8 * δ ℓ * (ℓ * m ℓ : ℝ) ^ c₀ * (ℓ * m ℓ) := by ring
      _ < _ := mul_lt_of_lt_one_left side low
  · refine (random.rewire (fun _ U => U 0) (fun _ => by fun_prop) fun _ => law_apply 0).congr fun ℓ => ?_
    rw [← law_apply (K := fun _ : Fin 1 => Fin (K ℓ) → Matrix (Fin ℓ) (Fin ℓ) F) 0]
    rfl

/-- **The mosaic lemma.** -/
theorem mosaic_lemma : MosaicLemma := by
  intro γ γ_pos γ_le
  obtain ⟨p⟩ := exists_parameters γ_pos γ_le
  obtain ⟨hμ, hk, hP, -⟩ := p.computable
  refine ⟨p.c₀, p.c₀_pos γ_pos, fun F _ _ _ _ _ ops suitable => ?_⟩
  -- The operators give one encoding for each round.
  have rounds := p.round γ_pos suitable
  -- Composed, the rounds give a single mosaic with a large grid, few colors and noise of low rank.
  have composed := HasEncoding.rounds hμ hk hP rounds p.T 0 rfl
  exact composed.mosaics (by polytime) (by polytime) p.large_grid p.few_colors p.grid_pos (p.total_rank_low γ_pos)

end OilAndVinegar
