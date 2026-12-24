import Forrelation.LowerBounds.Advantage
import Forrelation.LowerBounds.ProbabilisticDegree
import Forrelation.Statements
import Shared.LinearAlgebra.GrowthTactic

/-!
# Lower bounds on degree and size (Theorems 1.3 and 1.1)

A probabilistic polynomial for Forrelation contains one polynomial that tells `μ_N` from the uniform distribution with
constant advantage. By Theorem 6.6 its degree is a power of `N`. By the approximation of Razborov and Smolensky, a circuit of
constant depth then has exponential size.
-/

namespace Forrelation
open Complexity Filter Real

/-- **Theorem 6.6.** -/
theorem forrelated_distribution : ForrelatedDistribution := by
  obtain ⟨C, -, polynomial⟩ := advantage_polynomial_le
  refine ⟨max C (1600 ^ 2), fun k => ⟨forrelated k, lt_ex_forr k, fun K _ d hd => ⟨fun P hP => ?_, fun f hf => ?_⟩⟩⟩
  · exact (polynomial K k d P hd hP).trans (by gcongr; exact le_max_left ..)
  · have := logb_nonneg one_lt_two (Nat.one_le_cast.2 hd)
    have : 0 ≤ Ξ d := by unfold Ξ; positivity
    exact (advantage_boolean_le hd hf).trans (by gcongr; exact le_max_right ..)

/-! ## Probabilistic degree -/

/-- A polynomial that computes Forrelation accepts about one in twenty forrelated inputs, and almost no uniform ones. -/
theorem ProbDegreeLE.exists_distinguisher {K : Type} [Field K] {k d : ℕ} (h : ProbDegreeLE K (forrelation k) d)
    (hk : 21 ≤ k) : 1 ≤ d ∧ ∃ P : Input k → K, HasCubeDegreeLE P (100 * d) ∧ 0.03 ≤ advantage (P · ≠ 0) := by
  obtain ⟨ν, degree, yes, no⟩ := h.amplify
  have often : 0.99 / 20 ≤ (forrelated k).ex fun z => ν.pr (· z ≠ 0) := by
    have markov := (forrelated k).pr_ge_le (fun z => ν.pr_nonneg (· z ≠ 0)) (c := 0.99) (by norm_num)
    have accepted := (forrelated k).pr_mono (E := (· ∈ (forrelation k).yes)) fun z hz =>
      (yes z hz).trans (ν.pr_mono (E' := (· z ≠ 0)) fun P one => one ▸ one_ne_zero)
    rw [le_div_iff₀ (by norm_num)] at markov
    linarith [le_pr_forrelated_yes k]
  have rarely : ((unif (Input k)).ex fun z => ν.pr (· z ≠ 0)) ≤ 0.01 + 10 ^ 4 / 2 ^ 21 := by
    refine (Law.ex_le_add_pr _ (bad := (· ∉ (forrelation k).no)) (c := 0.01) (by norm_num) (fun z => ν.pr_le_one _)
      fun z hz => ?_).trans (add_le_add le_rfl ((pr_unif_not_no k).trans (by gcongr; norm_num)))
    linarith [no z (not_not.1 hz), ν.pr_not (· z = 0)]
  -- Some polynomial does at least as well as the average.
  obtain ⟨P, hP, best⟩ := ν.exists_mem_ex_le fun P => (forrelated k).pr (P · ≠ 0) - (unif (Input k)).pr (P · ≠ 0)
  have exchange (μ : Law (Input k)) : (ν.ex fun P => μ.pr (P · ≠ 0)) = μ.ex fun z => ν.pr (· z ≠ 0) := ν.ex_comm μ _
  rw [Law.ex_sub, exchange, exchange] at best
  have gap : 0.03 ≤ advantage (P · ≠ 0) := le_trans (by linarith) (le_abs_self _)
  refine ⟨Nat.pos_of_ne_zero ?_, P, degree P hP, gap⟩
  rintro rfl
  obtain ⟨a, constant⟩ := hasDegreeLEIn_zero_iff.1 (degree P hP)
  by_cases zero : a = 0 <;> norm_num [advantage, constant, zero] at gap

/-- Taking the `n`th root of an inequality, without letting the constant depend on `n`. -/
private theorem root_le {x y C : ℝ} {n : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hn : n ≠ 0) (h : x ≤ C * y ^ n) :
    x ^ (1 / n : ℝ) ≤ max 1 C * y := by
  rw [one_div, rpow_inv_le_iff_of_pos hx (by positivity) (by positivity), rpow_natCast, mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_self_pow₀ (le_max_left ..) hn)) (by positivity))

/-- **Theorem 1.3, first part.** Theorem 6.6(a) gives `d⁴ = Ω(√N)`. -/
theorem degree_over_every_field : DegreeOverEveryField := by
  obtain ⟨C, hC, fooled⟩ := advantage_polynomial_le
  let B := (C / 0.03) ^ 5 * 100 ^ 4
  refine ⟨(max 1 (B ^ 2))⁻¹, by positivity, (eventually_ge_atTop 21).mono fun k hk K _ d h => ?_⟩
  obtain ⟨hd, P, degree, gap⟩ := h.exists_distinguisher hk
  have key : √(2 ^ k) ≤ B * d ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) (gap.trans (fooled K k _ P (by omega) degree)) 5
    rw [mul_pow, ← rpow_natCast (_ ^ (1 / 5 : ℝ)), ← rpow_mul (by positivity), show (1 / 5 * (5 : ℕ) : ℝ) = 1 by norm_num,
      rpow_one, ← mul_div_assoc, le_div_iff₀ (by positivity)] at this
    push_cast at this
    linear_combination this / 0.03 ^ 5
  rw [inv_mul_le_iff₀ (by positivity)]
  exact root_le (n := 8) (by positivity) d.cast_nonneg (by norm_num) ((sqrt_le_iff.1 key).2.trans_eq (by ring))

/-- Modulo a prime, the power `P ^ (p - 1)` is Boolean, and Theorem 6.6(b) gives `d³ log N = Ω(√N)`. -/
theorem le_degree_modulo_prime (p : ℕ) [Fact p.Prime] : ∃ C : ℝ, 0 < C ∧ ∀ k d : ℕ, 21 ≤ k →
    ProbDegreeLE (ZMod p) (forrelation k) d → (2 ^ k / k ^ 2 : ℝ) ^ (1 / 6 : ℝ) ≤ C * d := by
  refine ⟨max 1 ((10 ^ 17) ^ 2) * (p * 100), by have := (Fact.out : p.Prime).pos; positivity, fun k d hk h => ?_⟩
  obtain ⟨hd, P, degree, gap⟩ := h.exists_distinguisher hk
  obtain ⟨e, he⟩ : ∃ e, e = p * (100 * d) := ⟨_, rfl⟩
  have pos : 1 ≤ e := he ▸ Nat.mul_pos (Fact.out : p.Prime).pos (by omega)
  have boolean : HasCubeDegreeLE (fun z => ((decide (P z ≠ 0)).toNat : ZMod p)) e :=
    ((degree.pow (p - 1)).mono (he ▸ Nat.mul_le_mul_right _ (p.sub_le 1))).congr fun z => by
      simp [ZMod.pow_card_sub_one, Bool.toNat, Bool.cond_eq_ite]
  have fooled := advantage_boolean_le pos boolean
  simp only [decide_eq_true_eq] at fooled
  have hk' : (1 : ℝ) ≤ k := mod_cast by omega
  have pos' : (1 : ℝ) ≤ e := mod_cast pos
  have key : √(2 ^ k) ≤ 10 ^ 17 * e ^ 3 * k := by
    rcases le_total (e : ℝ) (2 ^ k) with small | large
    · have log : 4 + logb 2 e ≤ 5 * k := by linarith [(logb_le_iff_le_pow one_lt_two (by positivity)).2 small]
      have bound : Ξ e ≤ 2 * 10 ^ 8 * e ^ 3 * (5 * k) := mul_le_mul_of_nonneg_left log (by positivity)
      linarith [(le_div_iff₀ (by positivity)).1 (gap.trans fooled), sqrt_nonneg (2 ^ k)]
    · calc √(2 ^ k) ≤ 1 * e ^ 1 * 1 :=
            sqrt_le_iff.2 ⟨by positivity, large.trans (by simpa using le_self_pow₀ pos' two_ne_zero)⟩
        _ ≤ _ := by gcongr <;> norm_num
  refine (root_le (n := 6) (C := (10 ^ 17) ^ 2) (by positivity) e.cast_nonneg (by norm_num) ?_).trans_eq
    (by push_cast [he]; ring)
  exact (div_le_iff₀ (by positivity)).2 ((sqrt_le_iff.1 key).2.trans_eq (by ring))

/-- **Theorem 1.3, second part.** -/
theorem degree_modulo_prime : DegreeModuloPrime := by
  intro p _
  obtain ⟨C, hC, bound⟩ := le_degree_modulo_prime p
  refine ⟨C⁻¹, by positivity, (eventually_ge_atTop 21).mono fun k hk d h => ?_⟩
  rw [mul_div_assoc, inv_mul_le_iff₀ hC]
  refine le_of_eq_of_le ?_ (bound k d hk h)
  rw [div_rpow (by positivity) (by positivity), ← rpow_natCast k 2, ← rpow_mul k.cast_nonneg]
  norm_num

/-! ## Circuits -/

/-- **Theorem 1.1.** The circuit has probabilistic degree `O(p log s) ^ h`. -/
theorem circuit_lower_bound : CircuitLowerBound := by
  intro p hp
  have := Fact.mk hp
  obtain ⟨C, -, bound⟩ := le_degree_modulo_prime p
  refine ⟨max (2 ^ 21) (max 1 C * p * 3), by positivity, fun k h s f hk hh hs circuit solves => ?_⟩
  have degree := bound k _ ((pow_le_pow_iff_right₀ one_lt_two).1 ((le_max_left ..).trans hk))
    (probDegreeLE_of_circuit circuit solves)
  rw [Nat.cast_pow] at degree
  have two : 2 ≤ logb 2 s := (le_logb_iff_pow_le (k := 2) one_lt_two (by positivity)).2 (mod_cast hs)
  rw [div_le_iff₀' (by positivity)]
  calc (2 ^ k / k ^ 2 : ℝ) ^ (1 / (6 * h) : ℝ) = ((2 ^ k / k ^ 2 : ℝ) ^ (1 / 6 : ℝ)) ^ (1 / h : ℝ) := by
        rw [← rpow_mul (by positivity), div_mul_div_comm, one_mul]
    _ ≤ max 1 C * ((p - 1) * (Nat.log 2 s + 3) : ℕ) := root_le (by positivity) (Nat.cast_nonneg _) (by omega) degree
    _ ≤ max 1 C * (p * (3 * logb 2 s)) := by
        push_cast
        gcongr
        exacts [p.sub_le 1, by linarith [natLog_two_le_logb s]]
    _ ≤ _ := by
        simp only [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right ..) (by linarith)

/-- **Forrelation is not in AC⁰[p].** -/
theorem exponential_size : ExponentialSize := by
  intro p h hp
  obtain ⟨C, hC, bound⟩ := circuit_lower_bound p hp
  obtain ⟨δ, pos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ 1 / (6 * (h + 1 : ℕ)) = δ := ⟨_, by positivity, rfl⟩
  have large : ∀ᶠ k : ℕ in atTop, C ≤ 2 ^ k ∧ (2 ^ k : ℝ) ^ (δ / 2) + 2 ≤ (2 ^ k / k ^ 2 : ℝ) ^ δ / C := by growth
  refine ⟨δ / 2, by positivity, large.mono fun k ⟨hk, room⟩ s f circuit solves => ?_⟩
  have size := room.trans <| hδ ▸ bound k (h + 1) (max s 4) f hk (by omega) (le_max_right ..)
    (circuit.mono (le_max_left ..) h.le_succ) solves
  have one : (1 : ℝ) < 2 ^ (2 ^ k : ℝ) ^ (δ / 2) := one_lt_rpow one_lt_two (by positivity)
  rw [le_logb_iff_rpow_le one_lt_two (by positivity), rpow_add two_pos, rpow_two, Nat.cast_max, le_max_iff] at size
  rcases size with size | size <;> push_cast at size <;> linarith

end Forrelation
