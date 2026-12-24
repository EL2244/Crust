import AffineExtractors.Election.AlmostIndependent
import AffineExtractors.Election.Jumps
import Shared.LinearAlgebra.Numerical

/-!
# The winner is good, and is chosen in low degree

Lemmas 9.7 and 9.8. Almost always every bin gets a good candidate. The bad candidates may well decide which bin wins,
but they gain nothing by it. And all candidates, good or bad, jump by rules of low degree.
-/

noncomputable section

namespace AffineExtractors.Election.Fits

open Finset Module

variable {E : Election} {n : ℕ} (fits : E.Fits n) {U : Submodule 𝔽₂ (BitString n)}
include fits

/-! ## An election that is useless to rig -/

theorem half_are_good (large : E.e ≤ finrank 𝔽₂ U) :
    ∃ G : Finset E.Candidate, 2 * #G = 2 ^ E.χ ∧ ∀ z ∈ G, E.Good U z := by
  classical
  have even : 2 ∣ 2 ^ E.χ := dvd_pow_self 2 fits.χ_pos.ne'
  have few : 2 * n ^ 2 ≤ 2 ^ E.χ :=
    calc _ ≤ n ^ 4 * n ^ 2 := Nat.mul_le_mul_right _ (le_trans fits.one_lt_n (Nat.le_self_pow (by norm_num) n))
      _ ≤ _ := by rw [← pow_add]; exact fits.many_candidates
  have bad : #{z | ¬E.Good U z} ≤ n ^ 2 := by
    have := fits.pr_bad_le large
    rw [pr_unif, card_bitString, Nat.cast_pow, Nat.cast_ofNat, div_le_div_iff_of_pos_right (by positivity)] at this
    exact_mod_cast this
  have all : #{z | E.Good U z} + #{z | ¬E.Good U z} = 2 ^ E.χ := by rw [card_filter_add_card_filter_not]; simp
  obtain ⟨G, subset, card⟩ := exists_subset_card_eq (s := {z | E.Good U z}) (n := 2 ^ E.χ / 2) (by omega)
  exact ⟨G, by omega, fun z h => (mem_filter.1 (subset h)).2⟩

/-- A given bin rarely misses all the good candidates. -/
theorem pr_bin_bad_le (large : E.m ^ 28 ≤ finrank 𝔽₂ U) (x₀ : BitString n) (β : E.Bin) :
    ((affineSource x₀ U).pr fun x => ∀ z ∈ E.bin x β, ¬E.Good U z) ≤ 3 * 0.61 ^ E.L := by
  obtain ⟨G, half, good⟩ := fits.half_are_good (le_trans (Nat.pow_le_pow_right fits.m_pos (by norm_num)) large)
  have L_pos : 0 < E.L := by linarith [fits.le_L]
  have almost_independent (I) (subset : I ⊆ G) (few : #I ≤ 2 * E.L) :
      |((affineSource x₀ U).pr fun x => ∀ z ∈ I, E.jump z x = β) - (2⁻¹ ^ E.binBits) ^ #I| ≤ E.η ^ 4 := by
    simpa only [Subtype.forall, Fintype.card_coe] using pr_forall_eq_of_bias (pow_pos E.η_pos 4).le
      (fits.bias_jumps_le large x₀ few fun z h => good z (subset h)) β
  have mean : (#G * 2⁻¹ ^ E.binBits : ℝ) = E.L / 2 := by
    have : (2 * #G : ℝ) = 2 ^ E.binBits * E.L := mod_cast half.trans fits.card_bins.symm
    rw [inv_pow]
    field_simp
    linarith
  have independent : Real.exp (-(E.L / 2)) ≤ 0.61 ^ E.L :=
    calc _ = Real.exp (-1 / 2) ^ E.L := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by numerical) _
  have truncation : (E.L / 2 : ℝ) ^ (2 * E.L) / (2 * E.L).factorial ≤ 0.61 ^ E.L :=
    calc _ ≤ (E.L / 2 : ℝ) ^ (2 * E.L) / ((2 * E.L : ℕ) / Real.exp 1) ^ (2 * E.L) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (Nat.div_exp_one_pow_le_factorial _)
      _ = ((Real.exp 1 / 4) ^ 2) ^ E.L := by rw [← div_pow, ← pow_mul]; congr 1; push_cast; field_simp; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by numerical) _
  have dependence : (#G + 1) ^ (2 * E.L) * E.η ^ 4 ≤ 0.61 ^ E.L :=
    calc _ ≤ (2 ^ E.χ) ^ (2 * E.L) * E.η ^ 4 := by
          gcongr
          exact_mod_cast (by have := Nat.two_pow_pos E.χ; omega : #G + 1 ≤ 2 ^ E.χ)
      _ = E.η ^ 2 := by rw [← E.two_pow_mul_η_pow 2 2]; ring
      _ ≤ 2⁻¹ ^ E.L := by linarith [fits.three_mul_η_pow_le 2 1, fits.η_le, E.η_pos]
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have none := pr_none_le (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) almost_independent
  rw [mean] at none
  exact (Law.pr_mono _ fun x bad z h jumps => bad z (mem_filter.2 ⟨mem_univ z, jumps⟩) (good z h)).trans
    (none.trans (by linarith))

/-- The bins have `L` members on average, so one of them wins. -/
theorem exists_winner (x : BitString n) : ∃ β, #(E.bin x β) ≤ E.L ∧ E.winner x = E.bin x β := by
  refine exists_firstLight ((card_eq_sum_card_fiberwise fun _ _ => mem_univ _).ge.trans ?_)
  rw [card_univ, card_bitString, card_bitString, fits.card_bins]

/-- **Lemma 9.7.** Almost always every bin contains a good candidate, so the winner is a good seed. -/
theorem winner_good (large : E.m ^ 28 ≤ finrank 𝔽₂ U) (x₀ : BitString n) :
    ((affineSource x₀ U).pr fun x => ¬E.GoodSeed U (E.list (E.winner x))) ≤ 3 * 0.671 ^ E.L := by
  have bins : (Fintype.card E.Bin : ℝ) ≤ 1.1 ^ E.L :=
    calc _ ≤ (2 : ℝ) ^ E.χ := mod_cast (card_bitString _).trans_le (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _))
      _ ≤ (1.1 ^ 8) ^ E.χ := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) fits.large_bins
  calc _ ≤ (affineSource x₀ U).pr fun x => ∃ β, ∀ z ∈ E.bin x β, ¬E.Good U z := Law.pr_mono _ fun x bad => by
        obtain ⟨β, light, wins⟩ := fits.exists_winner x
        exact ⟨β, fun z mem good => bad (wins ▸ goodSeed_list light ⟨z, mem, good⟩)⟩
    _ ≤ Fintype.card E.Bin * (3 * 0.61 ^ E.L) := Law.pr_exists_le_card_mul_const _ (fits.pr_bin_bad_le large x₀)
    _ ≤ 1.1 ^ E.L * (3 * 0.61 ^ E.L) := mul_le_mul_of_nonneg_right bins (by positivity)
    _ = 3 * 0.671 ^ E.L := by rw [mul_left_comm, ← mul_pow]; norm_num

/-! ## The degree of the election -/

/-- A term picks one of the maps `B` by a seed of `m` bits, so a jump has degree `O(m³)`. -/
theorem jump_degree (z : E.Candidate) : MapDegreeLE (E.jump (n := n) z) (1200 * E.m ^ 3) := by
  refine MapDegreeLE.sum fun p mem i => ?_
  have range : E.R₀ + p ≤ E.R₁ := by have := lt_of_mem_slots mem; unfold R₁; omega
  have fixed {b R} (low : E.R₀ ≤ R) (high : R ≤ E.R₁) (ζ) : MapDegreeLE (E.B (n := n) b R ζ) (600 * E.m ^ 2) :=
    (fits.B_degree low ζ).mono (le_trans (by omega) fits.degree_le)
  refine ((fixed (b := E.m) le_self_add range fun _ => z).select
    fun v => fixed (R := E.R₁ - p) (by omega) (by omega) (E.split v) i).mono ?_
  rw [Fintype.card_fin]
  linarith [fits.absorb 1 2 3]

/-- **Lemma 9.8.** Except with probability `2 ^ (-5m/8)`, the winner is given by a choice with `2 ^ m` outcomes, each of
which is described by equations of degree at most `m⁵`. -/
theorem winner_lowDegree (X : Law (BitString n)) :
    ∃ (Part : Type) (part : BitString n → Part) (members : Part → Finset E.Candidate),
      LowDegreeChoice (E.m ^ 5) (2 ^ E.m) part ∧ (X.pr fun x => E.winner x ≠ members (part x)) ≤ E.η ^ 5 := by
  have membership (β z) :
      HasDegreeLE (fun x : BitString n => if z ∈ E.bin x β then 1 else 0) (E.χ * (1200 * E.m ^ 3)) :=
    (((fits.jump_degree z).select (d' := 0) fun v => .const (if v = β then 1 else 0)).mono
      (by rw [Fintype.card_fin]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _))).congr fun x => by simp [bin]
  have pairs : Fintype.card E.Bin * (Fintype.card E.Candidate + 1) ^ E.L < 2 ^ (E.L * E.χ * 3) := by
    have := fits.χ_pos
    have := fits.le_L
    rw [card_bitString, card_bitString]
    calc _ < 2 ^ (E.L * E.χ) * (2 ^ (2 * E.χ)) ^ E.L := Nat.mul_lt_mul_of_lt_of_le
          (Nat.pow_lt_pow_right one_lt_two ((Nat.sub_le _ _).trans_lt (lt_mul_left (by omega) (by omega))))
          (Nat.pow_le_pow_left (Nat.pow_lt_pow_right one_lt_two (by omega)) _) (by positivity)
      _ = _ := by ring
  obtain ⟨Part, part, members, choice, correct⟩ := firstLight_lowDegree membership X E.m pairs
  refine ⟨Part, part, members, choice.mono ?degree ?outcomes, correct.trans_eq ?error⟩
  case degree =>
    calc _ = 1200 * E.χ * E.m ^ 4 := by ring
      _ ≤ E.m * E.m ^ 4 := Nat.mul_le_mul_right _ (by have := fits.mul_χ_le; omega)
      _ = _ := by ring
  case outcomes => exact Nat.pow_le_pow_right two_pos (by rw [m, mul_assoc 8]; omega)
  case error => rw [← E.two_pow_mul_η_pow 3 5, η, m]; push_cast; ring

end AffineExtractors.Election.Fits
