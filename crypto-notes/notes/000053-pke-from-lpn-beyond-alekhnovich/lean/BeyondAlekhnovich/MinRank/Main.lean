import BeyondAlekhnovich.MinRank.Pads
import BeyondAlekhnovich.MinRank.Planted
import BeyondAlekhnovich.MinRank.Hints
import BeyondAlekhnovich.MinRank.Imported
import BeyondAlekhnovich.MinRank.Search
import BeyondAlekhnovich.Scheme.Secure
import PlainMinRank.Sanity.Easy

/-!
# One fixed scheme, and MinRank (Theorem 7.1)

LPN gives the three objects from which note 000068 on MinRank derives the hardness of uniform instances.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared MinRank

/-- The hypothesis of Theorem 17.1. -/
theorem primitives_from_lpn (hard : Assumption) : PlainMinRank.PrimitivesExist .classical .polynomial := by
  obtain ⟨ρ, hρ, κ, hκ, pads⟩ := common_support_pads hard
  obtain ⟨μ, γ, above, below, hγ, planted⟩ := planted_systems hard
  refine ⟨⟨ρ, κ, 6, μ, γ, hρ, hκ, by omega, above, below, hγ⟩, fun B hB => OnLogScale.polynomially
    (((pads B hB).and ((planted.comparable B).and (hinting_circuits hard hB))).imp (.of_forall fun N S ε h => ?_))⟩
  exact ⟨h.1, fun l hl _ => h.2.1 l ((Nat.lt_mul_div_succ N hB).le.trans (Nat.mul_le_mul_left B (Nat.succ_le_succ hl))), h.2.2⟩

/-- Two-sided MinRank is condition (2.2) for uniform border noise. The other note draws the factors in a different
order. -/
theorem hidesSecret_of_twoSided {N J K u v S : ℕ} {ε : ℝ}
    (h : PlainMinRank.Circuits.classical.LooksUniform (PlainMinRank.twoSidedMinRank N N J K u v) S ε) :
    HidesSecret (uniformBorder J N u v) K S ε := by
  have same : noisy (unif (Fin K → Fin J → Mat N)) (uniformBorder J N u v) = PlainMinRank.twoSidedMinRank N N J K u v := by
    refine Law.ext' fun φ => ?_
    simp only [noisy, uniformBorder, PlainMinRank.twoSidedMinRank, Law.bind_eq, Law.pure_eq, Law.ex_bind, Law.ex_map,
      Law.ex_pure, PlainMinRank.codeword, combine]
    refine Law.ex_congr _ fun T => Law.ex_congr _ fun s => Law.ex_congr _ fun P₁ => ?_
    rw [Law.ex_comm]
    refine Law.ex_congr _ fun Q₁ => ?_
    rw [Law.ex_comm]
  rw [← same] at h
  exact h

/-- Condition (2.2) holds for uniform noise with `J = N`, whether or not `N` is a power of two. -/
theorem square_noise_hides (hard : Assumption) :
    Polynomially fun N => HidesSecret (uniformBorder (N + 1) N (N / 32) (N / 32)) N := by
  refine ((imported (primitives_from_lpn hard)).1 2 (1 / 2) (by norm_num)).imp ?_
  filter_upwards [eventually_ge_atTop 64, (by growth : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 / 2 : ℝ) * 64 ≤ N)]
    with N large root S ε h
  have square : N + 1 ≤ N ^ 2 := (pow_one N).ge.trans_lt (Nat.pow_lt_pow_right (by omega) one_lt_two)
  have wide : ((N + 1 : ℕ) : ℝ) ≤ 64 * (N / 32 : ℕ) := by exact_mod_cast (by omega : N + 1 ≤ 64 * (N / 32))
  have arm : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N / 32 : ℕ) := by rw [Nat.cast_succ] at wide; linarith
  refine hidesSecret_of_twoSided <| h.twoSided N N (N + 1) N (N / 32) (by omega) (by omega) square (by omega) arm (by omega)
    ((mul_le_mul_of_nonneg_left (max_le (by norm_num) ?_) (Real.rpow_nonneg N.cast_nonneg _)).trans root)
    ((mul_comm ..).trans_le (mul_le_mul_of_nonneg_left arm N.cast_nonneg))
  exact (div_le_iff₀ (Nat.cast_pos.2 (by omega))).2 wide

theorem square_scheme_secure : SquareSchemeSecure := fun δ pos hard =>
  secure_if_noise_hides (fun N => N) (fun N => N) _ .id .id (square_noise_hides ⟨δ, pos, hard⟩)

theorem minrank_from_lpn : MinRankFromLPN := fun δ pos hard x y hx hy hy' region =>
  (imported (primitives_from_lpn ⟨δ, pos, hard⟩)).2 x y ⟨hx, hy, hy', region⟩

/-- The conclusion is false below the line `x + y = 1`, where linearization tells instances from uniform matrices. -/
theorem minrank_easy_below {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (below : x + y < 1) :
    ¬Polynomially fun N => HidesSecret (uniformLowRank N ⌈(N : ℝ) ^ y⌉₊) ⌈(N : ℝ) ^ x⌉₊ :=
  PlainMinRank.Sanity.easy_with_very_few_matrices hx hy below .polynomial

/-- The region is open, so a slightly smaller exponent `x'` already gives a pseudorandom instance. -/
theorem search_minrank_from_lpn : SearchMinRankFromLPN := by
  intro δ pos hard x y hx hy hy' region
  obtain ⟨x', above, below⟩ := exists_between (show 2 - 2 * y < x by linarith)
  have hx' : 0 < x' := by linarith
  obtain ⟨b, hb⟩ := exists_nat_gt x
  obtain ⟨c, hc⟩ := exists_nat_gt (1 / x')
  rw [div_lt_iff₀ hx'] at hc
  have twice : ∀ᶠ N : ℕ in atTop, 2 * ⌈(N : ℝ) ^ x'⌉₊ ≤ ⌈(N : ℝ) ^ x⌉₊ := by growth
  have long : ∀ᶠ N : ℕ in atTop, N ≤ ⌈(N : ℝ) ^ x'⌉₊ ^ c := by growth
  refine hard_to_find_of_longer (c := c) (minrank_from_lpn δ pos hard x' y hx' hy hy' (by linarith))
    (polyBounded_iff_eventually.2 ⟨b, by growth⟩) ?_
  filter_upwards [twice, long] with N twice long
  exact ⟨by omega, long.trans (Nat.pow_le_pow_left (by omega) c)⟩

end BeyondAlekhnovich
