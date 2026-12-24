import FeistelBeyondBirthday.Middle.SmallBias
import FeistelBeyondBirthday.Middle.ManyCollisions
import Shared.LinearAlgebra.GrowthTactic

/-! # Each plaintext gains a fixed power of `B` in `O(1 / ε)` rounds (Proposition 12.1)

The subnetwork is a spreading part (`Outer`), followed by a shifting part (`Middle`) of about `24 / ε` rounds. Write the tables
of the shifting part as `g + ψ`, where `ψ` takes few values. Bad keys `g` are discarded, and `ψ` stays random. Then split by who collides
in each round:

* if there are few collisions, many plaintexts get shifts of their own, which erase the test (`energy_term_le`);
* if there are many, the pattern is unlikely, because the rounds are an expander (`energy_outer_term_le`). -/

noncomputable section
namespace FeistelBeyondBirthday
open Equiv Filter Finset Function

open Middle

theorem andThen_bind {Key V : Type} (μ : Law (Perm V)) (keys : Law Key) (ν : Key → Law (Perm V)) :
    andThen μ (keys.bind ν) = keys.bind fun g => andThen μ (ν g) := Law.ext' fun _ => μ.ex_comm keys _

theorem BiasAtMost.bind {Key V : Type} [Fintype V] {keys : Law Key} {ν : Key → Law (Perm V)} {t : ℕ} {β : ℝ}
    (h : ∀ g ∈ keys.support, BiasAtMost (ν g) t β) : BiasAtMost (keys.bind ν) t β := fun φ hφ =>
  calc _ ≤ ∑ X, keys.ex fun g => transition (ν g) φ X ^ 2 := sum_le_sum fun _ _ => keys.ex_sq_le _
    _ ≤ _ := by rw [← Law.ex_sum]; exact keys.ex_le_const_support fun g hg => h g hg φ hφ

section
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {s n t : ℕ}

/-- A key of the shifting part is good, or *robust*, if it is list recoverable after adding any constant from `U` to each table. -/
def IsGoodMiddle (U : Law G) (Δ : ℝ) (g : Fin s → G → G) : Prop :=
  ∀ u ∈ Fintype.piFinset fun _ : Fin s => U.support, ListRecoverable (g + fun h _ => u h) Δ

/-- If each of the `2 ^ (s t)` patterns has a small norm, then the bias is small. -/
theorem biasAtMost_of_patterns {μ : Law (Perm (G × G))} {U : Law G} {g : Fin s → G → G} {γ : ℝ}
    (h : ∀ C φ, energy (fun X : Fin t → G × G => if Injective X then transition μ (term U g C φ) X else 0) ≤ γ ^ t * energy φ) :
    BiasAtMost (andThen μ (shifted U g)) t ((4 ^ s * γ) ^ t) := fun φ hφ => by
  let part (C) (X : Fin t → G × G) := if Injective X then transition μ (term U g C φ) X else 0
  have split (X) : transition (andThen μ (shifted U g)) φ X = ∑ C, part C X := by
    by_cases hX : Injective X
    · rw [transition_andThen, transition_shifted_eq_sum U g hφ]
      simp only [part, ite_eq_left hX, transition, Law.ex_sum]
    · simp only [part, ite_eq_right hX, (hφ.transition _).eq_zero X hX, sum_const_zero]
  have patterns : (#(univ : Finset (Fin s → Finset (Fin t))) : ℝ) = (2 ^ t) ^ s := by simp
  have : energy (transition (andThen μ (shifted U g)) φ) ≤ (4 ^ s * γ) ^ t * energy φ :=
    calc _ ≤ (unif _).ex fun X => (2 ^ t) ^ s * ∑ C, part C X ^ 2 :=
          Law.ex_mono _ fun X => by rw [split, ← patterns]; exact sq_sum_le_card_mul_sum_sq
      _ ≤ (2 ^ t) ^ s * ∑ _C : Fin s → Finset (Fin t), γ ^ t * energy φ := by
          rw [Law.ex_const_mul, Law.ex_sum]
          exact mul_le_mul_of_nonneg_left (sum_le_sum fun C _ => h C φ) (by positivity)
      _ = _ := by
          rw [sum_const, nsmul_eq_mul, patterns, show (4 : ℝ) = 2 * 2 by norm_num]
          simp only [mul_pow]; ring
  rw [sum_eq_card_mul_ex_unif, sum_eq_card_mul_ex_unif fun X => φ X ^ 2, mul_left_comm]
  exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)

/-- The two cases together. With `s = 4n` rounds and about `R` shifts, each plaintext gains `R ^ n`, up to a loss `K`. The line between
few and many is at `n` collisions for each plaintext. -/
theorem biasAtMost_outer_middle {μ : Law (Perm (G × G))} {U : Law G} {g : Fin s → G → G} {Δ R κ K : ℝ} (hs : s = 4 * n)
    (hμ : Spreads μ t Δ) (hg : IsGoodMiddle U Δ g) (hΔ : 1 ≤ Δ)
    (few_shifts : #U.support ≤ 4 * R) (smooths : Smooths U (κ / R)) (hκ : 0 ≤ κ) (hR : 1 ≤ R) (hκR : 2 * κ ≤ R)
    (hRs : (R ^ 10) ^ s ≤ Fintype.card G) (hRt : (R ^ 10) ^ 24 * t ≤ Fintype.card G)
    (loss_few : (2 * κ) ^ n ≤ K) (loss_many : 4 ^ s * 4 ^ s * (2 ^ s) ^ (s + 1) * Δ ^ (s + 2) ≤ K) :
    BiasAtMost (andThen μ (shifted U g)) t ((4 ^ s * (K / R ^ n)) ^ t) := by
  have R_pos : 0 < R := by linarith
  have Δ_pos : 0 < Δ := by linarith
  refine biasAtMost_of_patterns fun C φ => ?_
  have := energy_nonneg φ
  rcases le_total (∑ h, #(C h)) (n * t) with few | many
  · have small : 2 * (κ / R) ≤ 1 := by rwa [← mul_div_assoc, div_le_one R_pos]
    calc _ ≤ energy (transition μ (term U g C φ)) := Law.ex_mono _ fun X => by
          dsimp only; split_ifs; exacts [le_rfl, by simpa using sq_nonneg _]
      _ ≤ energy (term U g C φ) := energy_ex_le μ (e := fun π (X : Fin t → G × G) => π ∘ X) (fun π => π.injective.comp_left) _
      _ ≤ (2 * (κ / R)) ^ (2 * n * t - ∑ h, #(C h)) * energy φ := energy_term_le φ smooths (by positivity) small (by omega) g C
      _ ≤ (2 * (κ / R)) ^ (n * t) * energy φ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) small (by rw [mul_assoc]; omega)) this
      _ ≤ _ := by rw [pow_mul, ← mul_div_assoc, div_pow (2 * κ)]; gcongr
  · have hz : 1 ≤ R ^ 10 := one_le_pow₀ hR
    have unlikely := ex_potential_le (t := t) U (by positivity) (by positivity) le_rfl fun ψ hψ =>
      rarelyHits_walk hψ hz (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hΔ) fun u hu =>
        rarelyHits_of_listRecoverable (hg u hu) hΔ hz hRs hRt
    rw [pow_mul R 5 2] at unlikely
    refine (energy_outer_term_le U hμ Δ_pos.le (one_le_pow₀ hR) unlikely (by positivity) C φ).trans
      (mul_le_mul_of_nonneg_right ?_ this)
    calc _ ≤ (4 ^ s * Δ * ((4 * R) ^ s * (2 ^ s * Δ) ^ (s + 1))) ^ t / (R ^ 5) ^ (n * t) := by gcongr; exact one_le_pow₀ hR
      _ = (4 ^ s * 4 ^ s * (2 ^ s) ^ (s + 1) * Δ ^ (s + 2) / R ^ n) ^ t := by
          rw [pow_mul (R ^ 5), ← div_pow, show (R ^ 5) ^ n = R ^ s * R ^ n by rw [hs]; ring, mul_pow 4, mul_pow (2 ^ s)]
          congr 1; field_simp; ring
      _ ≤ _ := by gcongr

end

/-- Adding the shifts to a uniform key gives a uniform key. -/
theorem bind_shifted {b : ℕ} (s : ℕ) (U : Law (Word b)) : (unif (Fin s → Word b → Word b)).bind (shifted U) = balanced b s :=
  Law.ext' fun φ => ex_ex_injective _ (fun _ => add_left_injective _) fun key => φ (network feistelRound key)

theorem pr_not_isGoodMiddle {b : ℕ} (s : ℕ) (U : Law (Word b)) (Δ : ℝ) :
    ((unif (Fin s → Word b → Word b)).pr fun g => ¬IsGoodMiddle U Δ g) ≤
      #U.support ^ s * (unif (Fin s → Word b → Word b)).pr fun key => ¬ListRecoverable key Δ := by
  simp only [IsGoodMiddle, not_forall, exists_prop]
  refine (Law.pr_exists_mem_le_card_mul _ _ fun u _ =>
    (pr_unif_comp (law_add_right fun h _ => u h) fun key : Fin s → Word b → Word b => ¬ListRecoverable key Δ).le).trans_eq ?_
  simp

/-- **The shifting part.** Apart from a few bad keys, `28 / ε` rounds after any cipher that spreads the plaintexts give each plaintext a
factor `B ^ (-1 / 50)`. We take `R = B ^ ρ` with `R ^ n = B ^ (1 / 40)`, and the loss is below `B ^ (1 / 200)`. -/
theorem middle_part {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ s : ℕ, s ≤ 28 / ε ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ b : ℕ in atTop,
    ∃ ν, Close (1 / ((2 : ℝ) ^ b) ^ 3) (balanced b s) ν ∧ ∀ μ, ∀ t : ℕ, t ≤ ((2 : ℝ) ^ b) ^ (1 - ε) →
      Spreads μ t (((2 : ℝ) ^ b) ^ δ) → BiasAtMost (andThen μ ν) t ((((2 : ℝ) ^ b) ^ (-1 / 50 : ℝ)) ^ t) := by
  obtain ⟨n, n_large, n_small⟩ : ∃ n : ℕ, 6 / ε ≤ n ∧ n - 1 < 6 / ε :=
    ⟨_, Nat.le_ceil _, sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (by positivity))⟩
  have n_pos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) n_large
  rw [div_le_iff₀ hε] at n_large
  rw [lt_div_iff₀ hε] at n_small
  obtain ⟨s, hs⟩ : ∃ s, s = 4 * n := ⟨_, rfl⟩
  have s_eq : (s : ℝ) = 4 * n := by exact_mod_cast hs
  obtain ⟨δ, δ_pos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (s + 2 : ℕ) = 1 / 400 :=
    ⟨1 / 400 / (s + 2 : ℕ), by positivity, div_mul_cancel₀ _ (by positivity)⟩
  obtain ⟨ρ, ρ_pos, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ * n = 1 / 40 := ⟨1 / 40 / n, by positivity, div_mul_cancel₀ _ n_pos.ne'⟩
  refine ⟨s, (le_div_iff₀ hε).2 (by rw [s_eq]; linarith), δ, δ_pos, ?_⟩
  have large (c : ℝ) (k : ℕ) {x y : ℝ} (h : x < y) : ∀ᶠ b : ℕ in atTop, c * (b : ℝ) ^ k * ((2 : ℝ) ^ b) ^ x ≤ ((2 : ℝ) ^ b) ^ y := by
    obtain ⟨d, hd, rfl⟩ := exists_pos_add_of_lt' h
    filter_upwards [show ∀ᶠ b : ℕ in atTop, c * (b : ℝ) ^ k ≤ ((2 : ℝ) ^ b) ^ d by growth] with b hb
    rw [Real.rpow_add (by positivity), mul_comm]
    gcongr
  filter_upwards [most_keys_listRecoverable_rpow s 4 δ_pos, eventually_ne_atTop 0, large 2 2 ρ_pos,
    large (4 ^ s) 0 (by norm_num : (1 / 10 : ℝ) < 1), large (4 ^ s * 2 ^ n) (2 * n) (by norm_num : (0 : ℝ) < 1 / 200),
    large (4 ^ s * (4 ^ s * 4 ^ s * (2 ^ s) ^ (s + 1))) 0 (by norm_num : (1 / 400 : ℝ) < 1 / 200)]
    with b recoverable hb smooth_enough few_keys loss_few loss_many
  simp only [Real.rpow_zero, Real.rpow_one, pow_zero, mul_one] at smooth_enough few_keys loss_few loss_many
  have card : (Fintype.card (Word b) : ℝ) = 2 ^ b := by simp
  have B_large : (1 : ℝ) < 2 ^ b := one_lt_pow₀ one_lt_two hb
  generalize (2 : ℝ) ^ b = B at *
  have B_pos : 0 < B := by linarith
  have power (x : ℝ) (k : ℕ) : (B ^ x) ^ k = B ^ (x * k) := (Real.rpow_mul_natCast B_pos.le x k).symm
  have R_large : 1 ≤ B ^ ρ := Real.one_le_rpow B_large.le ρ_pos.le
  have R_pow : (B ^ ρ) ^ s = B ^ (1 / 10 : ℝ) := by rw [power, s_eq]; congr 1; linarith
  obtain ⟨U, few_shifts, smooths⟩ := exists_shifts b R_large
  let keys := unif (Fin s → Word b → Word b)
  have rarely_bad : (keys.pr fun g => ¬IsGoodMiddle U (B ^ δ) g) ≤ 1 / B ^ 3 := by
    have : (#U.support : ℝ) ^ s ≤ B := (pow_le_pow_left₀ (by positivity) few_shifts s).trans (by rwa [mul_pow, R_pow])
    exact (pr_not_isGoodMiddle s U _).trans ((mul_le_mul this recoverable (Law.pr_nonneg ..) B_pos.le).trans_eq (by field_simp))
  have some_good : 0 < keys.pr (IsGoodMiddle U (B ^ δ)) := by
    have : 1 / B ^ 3 < 1 := (div_lt_one (by positivity)).2 (one_lt_pow₀ B_large three_ne_zero)
    linarith [keys.pr_not (IsGoodMiddle U (B ^ δ))]
  refine ⟨(keys.cond (IsGoodMiddle U (B ^ δ))).bind (shifted U),
    bind_shifted s U ▸ ((close_cond keys _).mono rarely_bad).bind_left _, fun μ t ht spreads => ?_⟩
  rw [andThen_bind]
  refine BiasAtMost.bind fun g hg => ?_
  have gain : 4 ^ s * (B ^ (1 / 200 : ℝ) / 4 ^ s / (B ^ ρ) ^ n) = B ^ (-1 / 50 : ℝ) := by
    rw [div_right_comm, mul_div_cancel₀ _ (by positivity), power, hρ, ← Real.rpow_sub B_pos]; norm_num
  rw [← gain]
  refine biasAtMost_outer_middle hs spreads ((Law.mem_support_cond some_good).1 hg).2 (Real.one_le_rpow B_large.le δ_pos.le)
    few_shifts smooths (by positivity) R_large smooth_enough ?_ ?_ ?_ ?_
  · rw [card, pow_right_comm, R_pow, power]; norm_num
  · have : ((B ^ ρ) ^ 10) ^ 24 ≤ B ^ ε := by
      rw [← pow_mul, power]
      exact Real.rpow_le_rpow_of_exponent_le B_large.le (by push_cast; nlinarith)
    refine (mul_le_mul this ht t.cast_nonneg (by positivity)).trans_eq ?_
    rw [← Real.rpow_add B_pos, add_sub_cancel, Real.rpow_one, card]
  · rwa [le_div_iff₀' (by positivity), mul_pow, ← pow_mul, ← mul_assoc]
  · rwa [le_div_iff₀' (by positivity), power, hδ, ← mul_assoc]

end FeistelBeyondBirthday
