import RandomWiring.Algorithms.PseudorandomFormulas
import RandomWiring.Algorithms.WithPredictor
import RandomWiring.Algorithms.WithSolver
import Shared.LinearAlgebra.GrowthTactic

/-!
# Noticing the fault

The attacker sees only the ciphertexts of the faulty cipher, and has nothing to compare them with. Either of two
general-purpose algorithms makes up for that (Sections 3, 8 and 14.1).

* A natural property gives a *predictor*. The attacker switches the fault on at one point, and predicts the fault-free
  ciphertext there from all the others.
* If there is no natural property, then some formulas look random. Switching the fault by such a formula puts noise on
  exactly the wrong guesses, and a *solver* for the hint problem sorts the signal from the noise.

This file chooses the parameters. The arguments are in the folder `Algorithms`. The paper's procedures fail with
probability `2 ^ (-√μ)`, and here any fixed `δ > 0` takes its place.
-/

namespace RandomWiring
open Complexity Cryptography Filter

/-- **Fact 8.11(a).** If there are no natural properties, then pseudorandom formulas exist. -/
theorem pseudorandom_formulas (none : ¬NaturalPropertiesExist) (c : ℕ) :
    ∃ d, ∀ᶠ μ in atTop, PseudorandomFormulas μ (d * Nat.log 2 μ) (2 ^ μ ^ c) := by
  obtain ⟨d, none⟩ := not_forall.1 none
  obtain ⟨μ₀, none⟩ := eventually_atTop.1 (not_frequently.1 none)
  refine ⟨(2 * d + 1) * (2 * (c + 2)), eventually_atTop.2 ⟨μ₀ + 60, fun μ large => ?_⟩⟩
  -- Use that there is no natural property on `60 t` bits, for `t = μ ^ (c + 1)`. Its logarithm is at most `k`.
  have μ_le : μ ≤ μ ^ (c + 1) := Nat.le_self_pow (by omega) μ
  have log_pos : 1 ≤ Nat.log 2 μ := Nat.le_log_of_pow_le one_lt_two (by omega)
  have short : μ ^ (c + 1) * 60 ≤ 2 ^ (2 * (c + 2) * Nat.log 2 μ) :=
    (Nat.mul_le_mul_left _ (by omega : 60 ≤ μ)).trans (pow_le_two_pow_mul_log (C := c + 2) le_rfl log_pos)
  have k_pos : 0 < 2 * (c + 2) * Nat.log 2 μ := Nat.mul_pos (by omega) log_pos
  rw [mul_assoc (2 * d + 1)]
  generalize 2 * (c + 2) * Nat.log 2 μ = k at short k_pos
  have log_le : Nat.log 2 (μ ^ (c + 1) * 60) ≤ k := (Nat.log_mono_right short).trans (Nat.log_pow one_lt_two k).le
  exact (pseudorandom_of_no_property (k := k) (none (μ ^ (c + 1) * 60) (by omega)) μ_le (by omega) (by omega)).mono
    (by nlinarith) (by positivity) (Nat.pow_le_pow_right Nat.two_pos (Nat.pow_le_pow_right (by omega) c.le_succ))

/-- **Lemma 14.2.** A natural property gives a recovery procedure. -/
theorem recovery_of_natural_property (F : Type) [Words F] {δ : ℝ} (δ_pos : 0 < δ) :
    ∀ᶠ n in atTop, ∀ μ d Z, Nat.log 2 n ^ 2 ≤ μ → μ ≤ n → NaturalProperty μ (d + 3 * Nat.log 2 n) (2 ^ μ) →
      HasRecoveryProcedure F n (2 * μ) (3 * Nat.log 2 μ) d Z δ := by
  have room (N w : ℕ) : ∀ᶠ n : ℕ in atTop, 32 ≤ n ∧ 40 + N + w ≤ Nat.log 2 n ^ 2 ∧ 4 * n ≤ 2 ^ Nat.log 2 n ^ 2 ∧
      (n : ℝ) ^ 2 * N * Real.exp (-((Nat.log 2 n : ℝ) ^ 2 / 8)) ≤ δ := by growth
  filter_upwards [room (Fintype.card F) (width F)] with n ⟨large, long, short, rare⟩ μ d Z μ_ge μ_le property
  intro X Q Aux _ _ _ _ _ _ _ block words _
  replace short : 4 * n ≤ 2 ^ μ := short.trans (Nat.pow_le_pow_right Nat.two_pos μ_ge)
  have copies : 4 * n * μ ≤ 2 ^ (3 * Nat.log 2 n) := by
    have below := Nat.lt_pow_succ_log_self one_lt_two n
    rw [Nat.pow_succ] at below
    rw [pow_mul']
    generalize 2 ^ Nat.log 2 n = B at below
    calc 4 * n * μ ≤ 4 * (B * 2) * (B * 2) := by gcongr <;> omega
      _ = 16 * B ^ 2 := by ring
      _ ≤ B * B ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = B ^ 3 := by ring
  -- The predictor errs on one of the `n` bits of a ciphertext with probability at most 1/4.
  obtain ⟨predictors, good⟩ := property.predictable (by omega) short copies
  have accurate : len X * (1 / (4 * n : ℕ) : ℝ) ≤ 1 / 4 := by
    have : (0 : ℝ) < n := by positivity
    rw [block]
    exact le_of_eq (by push_cast; field_simp)
  refine ⟨{
    Coins := _
    coins := predictors.iid (Fin μ)
    switch := WithPredictor.switch
    depth_switch := fun P => WithPredictor.depth_switch P (by omega)
    recover := fun P _ input => WithPredictor.recover P input.2.2
    size_recover := fun P _ _ => ((WithPredictor.size_recover P).comp_proj IsProj.id.snd.snd).mono ?size
    recovers := fun E _ σ V faulty x tests =>
      (WithPredictor.pr_recover_ne (by omega) good accurate tests).trans ?error }⟩
  case size =>
    rw [show (2 * μ) ^ 2 = μ * (4 * μ) by ring, pow_mul 2 μ, block]
    refine le_trans ?_ (Nat.pow_le_pow_right (by positivity) (by omega : 40 ≤ 4 * μ))
    have μ_lt : μ < 2 ^ μ := Nat.lt_two_pow_self
    generalize 2 ^ μ = B at short μ_lt
    obtain ⟨B_large, _, n_le, _, _⟩ : 8 ≤ B ∧ μ ≤ B ∧ n ≤ B ∧ Fintype.card F ≤ B ∧ width F ≤ B := by omega
    replace words := words.trans (Nat.pow_le_pow_left n_le 2)
    monomial_bound B_large
  case error =>
    have μ_ge' : (Nat.log 2 n : ℝ) ^ 2 ≤ μ := by exact_mod_cast μ_ge
    have words' : (Fintype.card Q : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast words
    rw [Fintype.card_prod, Nat.cast_mul]
    exact le_trans (by gcongr) rare

/-- **Lemma 14.3.** Pseudorandom formulas and a solver give a recovery procedure. -/
theorem recovery_of_solver (F : Type) [Words F] {δ : ℝ} (δ_pos : 0 < δ) :
    ∃ C, ∀ᶠ n in atTop, ∀ μ e d l Z, μ ≤ n → n ^ C ≤ l → l ≤ Z → Z ^ 6 ≤ 2 ^ μ →
      PseudorandomFormulas μ e (2 ^ μ ^ 2) → HintSolved l Z → HasRecoveryProcedure F n μ e d l δ := by
  have room (N : ℕ) : ∀ᶠ n : ℕ in atTop, 2 ^ 17 ≤ n ∧ N ≤ n ∧ 3 / (n : ℝ) ≤ δ := by growth
  refine ⟨5, ?_⟩
  filter_upwards [room (Fintype.card F * width F)] with n ⟨large, guesses, error⟩
  intro μ e d l Z μ_le long l_le points formulas solved X Q Aux _ _ _ _ _ _ _ block words aux
  have n_le : n ≤ 2 ^ μ :=
    (Nat.le_self_pow (by omega) n).trans (long.trans (l_le.trans ((Nat.le_self_pow (by omega) Z).trans points)))
  exact WithSolver.nonempty_procedure d ⟨block, words, aux, by omega, guesses, long, l_le, points, μ_le⟩
    ((Nat.pow_le_pow_iff_right one_lt_two).1 (large.trans n_le)) formulas solved error

end RandomWiring
