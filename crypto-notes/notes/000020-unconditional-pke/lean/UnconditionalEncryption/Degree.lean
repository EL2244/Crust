import UnconditionalEncryption.Statements.Construction
import UnconditionalEncryption.Degree.IdealExecution
import UnconditionalEncryption.Degree.ComputedTable

/-!
# Predicting the key requires high degree (Section 12)

A circuit makes no queries, so Fourier degree takes their place. The family `keyBias` says what the messages reveal about the
key, as a function of the table, and almost all of it lies in high degree.

| File | Step |
|-|-|
| `Degree/Slope` | a bounded polynomial cannot be steep (Lemma 12.2) |
| `Degree/Planting` | so low degrees hardly notice one planted solution (Lemma 12.3) |
| `Degree/TwoLevels` | degrees multiply when the outer system is placed on top of the inner one |
| `Degree/Flags`, `Degree/IdealExecution` | but for the rare flags, the protocol is these two levels |
| `Degree/ComputedTable` | whoever guesses a key of high degree guesses a parity of many cells |
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Finset Cube

variable {P : Protocol} {h : ℕ}

/-- With the parameters (11.2), the errors of the column and of all the rows compound to less than 1/20. -/
theorem Protocol.IsStandard.errors_small (std : P.IsStandard h) :
    (1 + 24 * P.H ^ 3 / 2 ^ P.outer.m : ℝ) * (1 + 24 * P.H ^ 3 / 2 ^ P.inner.m) ^ Fintype.card P.Row - 1 ≤ 1 / 20 := by
  have column : (24 * P.H ^ 3 / 2 ^ P.outer.m : ℝ) = 3 / 256 := by
    rw [std.outer_m, std.H_eq, div_eq_iff (by positivity)]
    push_cast
    ring
  have rows : (Fintype.card P.Row * (24 * P.H ^ 3 / 2 ^ P.inner.m) : ℝ) = 3 / 256 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, std.outer_blocks, std.outer_m, std.inner_m, std.H_eq,
      ← mul_div_assoc, div_eq_iff (by positivity)]
    push_cast
    ring
  have compound := Real.one_add_pow_le_exp_mul (x := 24 * P.H ^ 3 / 2 ^ P.inner.m)
    (le_trans (b := 0) (by norm_num) (by positivity)) (Fintype.card P.Row)
  rw [rows] at compound
  rw [column]
  linarith [Real.exp_le_one_add_add_sq (x := 3 / 256) (by norm_num)]

/-- **Theorem 12.1.** Up to an error of norm 1/16, what the messages reveal about the key has no Fourier coefficient on fewer
than 1/256 of the cells. -/
theorem key_needs_high_degree (std : P.IsStandard h) : NeedsDegree (keyBias P.transcript P.key) (1 / 16) (P.N / 256) := by
  -- In the ideal execution, replace each planted density by a function that looks uniform to low degrees.
  have pos : 0 < P.H := (Nat.two_pow_pos h).trans_eq std.H_eq.symm
  choose column column_uniform column_close using fun v => std.outer_good.planted_looksUniform v pos
  choose row row_uniform row_close using fun v => std.inner_good.planted_looksUniform v pos
  refine ⟨P.biasOf (P.joint column row), ?close, fun t ξ low => P.coeffAt_biasOf (fun y v v' => ?blind) t⟩
  case close =>
    have replaced : familyNorm (keyBias P.idealTranscript P.idealKey - P.biasOf (P.joint column row)) ≤ 1 / 20 := by
      rw [P.keyBias_ideal]
      exact P.biasOf_close fun y v => (twoLevels_close (std.outer_good.isDensity_planted v)
        (fun _ _ => std.inner_good.isDensity_planted _) (column_close v) (by positivity) fun _ _ => row_close _).trans
        std.errors_small
    exact (familyNorm_sub_le _ _ _).trans ((add_le_add std.close_to_ideal replaced).trans (by norm_num))
  case blind =>
    -- A low degree does not see Bob's solution at all.
    rw [← P.card_cell, Fintype.card_prod, Nat.cast_mul] at low
    have blind (v) := coeffAt_twoLevels (column_uniform v) (fun u η => row_uniform (withHidden (y u) η)) low
    exact (blind v).trans (blind v').symm

/-- A polynomial of low degree is orthogonal to all but the error. -/
theorem key_defeats_low_degree : KeyDefeatsLowDegree := by
  intro P h d std low A bounded degree
  obtain ⟨ψ, close, high⟩ := key_needs_high_degree std
  have orthogonal : |pairing A ψ| ≤ 2 ^ Fintype.card P.Cell * 0 * familyNorm ψ := abs_pairing_le le_rfl fun t ξ nonzero => by
    have heavy : (P.N : ℝ) ≤ 256 * hammingNorm ξ := by linarith [not_lt.1 (mt (high t ξ) nonzero)]
    replace heavy : P.N ≤ 256 * hammingNorm ξ := by exact_mod_cast heavy
    rw [coeffAt_eq_coeff, degree t _ (by rw [card_ones]; omega), abs_zero]
  rw [mul_zero, zero_mul] at orthogonal
  have small := (abs_pairing_sub_le bounded _ ψ).trans close
  rw [abs_eq_zero.1 (orthogonal.antisymm (abs_nonneg _)), sub_zero, pairing, ← Law.ex_sum] at small
  rw [ex_unif_pair]
  simpa only [sum_mul_keyBias] using small

/-- **Proposition 12.4.** Run the protocol once on the table `o + F x`. If `E` guesses the key with probability above 3/5, then
with the offsets and the messages fixed it is correlated with a parity of 1/256 of the outputs of `F`. -/
theorem one_execution_to_parity {X : Type} [Finite X] [Nonempty X] (std : P.IsStandard h) (F : X → P.Table)
    (E : X → P.Table → P.Transcript → F2)
    (guesses : 3 / 5 < (unif (X × P.Table × P.Coins)).pr fun (x, o, ω) =>
      E x o (P.transcript (o + F x) ω) = P.key (o + F x) ω) :
    ∃ o t ξ, (P.N / 256 : ℝ) ≤ hammingNorm ξ ∧ 1 / 2 ^ (P.N + 4) ≤ |(unif X).ex fun x => bitSign (E x o t + ξ ⬝ᵥ F x)| := by
  have correlated : 1 / 16 + 1 / 8 ≤ |keyCorrelation F P.transcript P.key fun x o t => bitSign (E x o t)| := by
    have twice := (unif (X × P.Table × P.Coins)).ex_bitSign_mul
      (fun p => E p.1 p.2.1 (P.transcript (p.2.1 + F p.1) p.2.2)) fun p => P.key (p.2.1 + F p.1) p.2.2
    rw [ex_unif_pair, Law.ex_congr _ fun x => ex_unif_pair _] at twice
    refine le_trans ?_ ((le_abs_self _).trans' twice.ge)
    linarith
  obtain ⟨o, t, ξ, high, large⟩ := exists_correlated_parity (key_needs_high_degree std) (by norm_num) (by norm_num)
    (fun x o t => (abs_bitSign _).le) correlated
  refine ⟨o, t, ξ, high, ?_⟩
  simp only [bitSign_add]
  refine le_trans (le_of_eq ?_) large
  rw [P.card_cell, div_div]
  exact congrArg _ (by ring)

end UnconditionalEncryption
