import AC0OfParities.ExplicitBounds
import AC0OfParities.Asymptotics

/-!
# The advantage is exponentially small

Parts (b) and (c) of Theorem 1.2 and the ranges of degrees in Section 4 are choices of parameters in Theorems 6.1 and 7.1. The
discriminator lemma then rules out a majority vote.
-/

namespace AC0OfParities

open Filter Finset

/-- **Theorem 1.2(b).** Take `ℓ = m ^ (1 / (4h + 1)) / 100`, rounded down. -/
theorem exponential_size_advantage : ExponentialSizeAdvantage := by
  refine fun h => ⟨1 / 200, by norm_num, ?_⟩
  have pos : (0 : ℝ) < 1 / (4 * h + 1) := by positivity
  filter_upwards [((tendsto_rpow_atTop pos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 100, eventually_ge_atTop 1]
    with m (large : 100 ≤ (m : ℝ) ^ (1 / (4 * h + 1) : ℝ)) hm
  have root : ((m : ℝ) ^ (1 / (4 * h + 1) : ℝ)) ^ (4 * h + 1) = m := by
    simpa using Real.rpow_inv_natCast_pow m.cast_nonneg (4 * h).succ_ne_zero
  generalize (m : ℝ) ^ (1 / (4 * h + 1) : ℝ) = x at large root
  obtain ⟨ℓ, hℓ, below, above⟩ : ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ x / 100 ∧ x / 100 < ℓ + 1 :=
    ⟨⌊x / 100⌋₊, Nat.le_floor (by push_cast; linarith), Nat.floor_le (by linarith), Nat.lt_floor_add_one _⟩
  refine ⟨ℓ, by linarith [(Nat.one_le_cast.2 hℓ : (1 : ℝ) ≤ ℓ)], fun C => (hard_for_parities m hm).advantage_le hℓ ?_⟩
  calc 100 * (10 * (ℓ : ℝ) ^ 2) ^ (2 * h) * ℓ ≤ 100 * (100 ^ 2 * (ℓ : ℝ) ^ 2) ^ (2 * h) * ℓ := by gcongr; norm_num
    _ = (100 * ℓ : ℝ) ^ (4 * h + 1) := by rw [← mul_pow, ← pow_mul, show 2 * (2 * h) = 4 * h by omega, pow_succ]; ring
    _ ≤ x ^ (4 * h + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ 2 * m := by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]

/-- **Theorem 1.2(c).** -/
theorem polynomial_size_advantage : PolynomialSizeAdvantage := by
  intro h k β hβ
  filter_upwards [eventually_advantage_le h k one_pos hβ, eventually_ge_atTop 1] with m small hm
  exact small (hard_for_parities m hm) (by rw [Real.rpow_one]; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])

/-! ## Inputs of higher degree -/

theorem logarithmic_degree : LogarithmicDegree := by
  refine fun ε hε => ⟨ε / 7, by linarith, fun h k => ?_⟩
  have large : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ (ε / 2) ≤ m / ((m : ℝ) ^ (1 - ε) * (Nat.log 2 m : ℝ) ^ 2) := by growth
  filter_upwards [eventually_advantage_le h k (half_pos hε) (by linarith : ε / 7 < ε / 2 / 3), large, eventually_ge_atTop 1]
    with m small large hm D hD le
  have : (2 : ℝ) ^ D ≤ m :=
    le.trans ((Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hm) (by linarith)).trans_eq (Real.rpow_one _))
  have log : D ≤ Nat.log 2 m := Nat.le_log_of_pow_le one_lt_two (by exact_mod_cast this)
  have pos : (0 : ℝ) < D := Nat.cast_pos.2 hD
  exact small (hard_for_polynomials m D hm hD) (large.trans (by gcongr))

theorem square_root_degree : SquareRootDegree := by
  refine fun ε hε => ⟨ε / 4, by linarith, fun h k => ?_⟩
  have large : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ ε ≤ 2 * m / ((m : ℝ) ^ (1 / 2 - ε)) ^ 2 := by growth
  filter_upwards [eventually_advantage_le h k hε (by linarith : ε / 4 < ε / 3), large, eventually_ge_atTop 1]
    with m small large hm D hD le
  have pos : (0 : ℝ) < D := Nat.cast_pos.2 hD
  exact small (hard_for_split_polynomials m D hm hD) (large.trans (by gcongr))

/-! ## A majority vote -/

/-- The sum of the signs of the votes, with a half added to break ties, has the sign of the majority. -/
theorem half_le_margin {t : ℕ} {v : Fin t → ZMod 2} {b : ZMod 2} (majority : b = 1 ↔ t < 2 * #{i | v i = 1}) :
    1 / 2 ≤ (∑ i, bitSign (v i) + 1 / 2) * bitSign b := by
  have sign (i) : bitSign (v i) = 1 - 2 * if v i = 1 then 1 else 0 := by rw [bitSign_zmod]; split_ifs <;> norm_num
  have sum : ∑ i, bitSign (v i) = t - 2 * #{i | v i = 1} := by
    simp only [sign, sum_sub_distrib, ← mul_sum, sum_boole]
    simp
  rw [sum, bitSign_zmod]
  generalize #{i | v i = 1} = n at majority
  split_ifs with hb
  · have : (t + 1 : ℝ) ≤ 2 * n := by exact_mod_cast majority.1 hb
    linarith
  · have : (2 * n : ℝ) ≤ t := by exact_mod_cast not_lt.1 (mt majority.2 hb)
    linarith

/-- **The discriminator lemma.** If `f` is the majority of `t` functions, then one of them, or a constant, has advantage
at least `1 / (4t + 2)` for it. -/
theorem discriminator {Ω : Type} [Finite Ω] [Nonempty Ω] {t : ℕ} {C : Fin t → Ω → ZMod 2} {f : Ω → ZMod 2} {ε : ℝ}
    (majority : ∀ z, f z = 1 ↔ t < 2 * #{i | C i z = 1}) (voters : ∀ i, advantage (C i) f ≤ ε)
    (constant : advantage (fun _ => 0) f ≤ ε) : 1 ≤ (4 * t + 2) * ε := by
  have correlation {g : Ω → ZMod 2} (hg : advantage g f ≤ ε) : ((unif Ω).ex fun z => bitSign (g z) * bitSign (f z)) ≤ 2 * ε := by
    rw [advantage_eq] at hg
    exact (le_abs_self _).trans (by linarith)
  have margin := (unif Ω).ex_mono fun z => half_le_margin (majority z)
  have votes := sum_le_sum (s := univ) fun i _ => correlation (voters i)
  have bias := correlation constant
  simp only [add_mul, sum_mul, Law.ex_add, Law.ex_sum, Law.ex_const_mul, Law.ex_const] at margin
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at votes
  simp only [bitSign_zero, one_mul] at bias
  linarith

theorem no_majority_vote : NoMajorityVote := by
  intro h k
  have negligible : ∀ᶠ m : ℕ in atTop, (4 * ((m ^ k : ℕ) : ℝ) + 2) * 2 ^ (-(m : ℝ) ^ (1 / 4 : ℝ)) < 1 := by growth
  filter_upwards [polynomial_size_advantage h k (1 / 4) (by norm_num), negligible] with m small negligible t ht C hC majority
  exact negligible.not_ge ((discriminator majority (fun i => small _ (hC i)) (small _ (.const 0))).trans (by gcongr))

end AC0OfParities
