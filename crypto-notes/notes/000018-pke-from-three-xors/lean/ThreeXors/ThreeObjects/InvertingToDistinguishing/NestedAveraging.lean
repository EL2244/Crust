import ThreeXors.Background.Probability.AveragingAndRepetition

/-! # Separating the samples from the coins

This file has the averaging arguments of Section 15.6. A distinguisher with advantage δ keeps advantage δ/2 on a
fraction δ/2 of the keys (`advantage_on_many_keys`).

One attempt to find the key draws coins and samples in turn, and each stage succeeds with some probability given the
earlier ones. The inverter has to try many strings of coins on the same samples, so it needs the quantifiers in another
order: for many samples, many coins succeed (`often_through_stages`). The lemmas of arithmetic at the end match the
parameters of the stages. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace Prediction
open Pke KeySearch Classical

/-! ## Averaging -/

/-- If the probability of accepting differs from `P` by δ for a random key in `K`, then it differs by δ/2 for a fraction
δ/2 of the fixed keys. This is the first condition on a good block in Section 15.6. -/
theorem advantage_on_many_keys {X K : Type} [Finite X] [Nonempty X] [Finite K] [Nonempty K] (E : X × K → Prop)
    {P δ : ℝ} (P_nonneg : 0 ≤ P) (P_le_one : P ≤ 1) (δ_pos : 0 < δ) (far : δ ≤ |(unif (X × K)).pr E - P|) :
    δ / 2 ≤ (unif K).pr fun x => δ / 2 ≤ |((unif X).pr fun W => E (W, x)) - P| := by
  let advantage (x : K) : ℝ := |((unif X).pr fun W => E (W, x)) - P|
  have le_one (x : K) : advantage x ≤ 1 :=
    abs_sub_le_of_nonneg_of_le (Law.pr_nonneg ..) (Law.pr_le_one ..) P_nonneg P_le_one
  have often : δ ≤ δ / 2 + 1 * (unif K).pr fun x => δ / 2 ≤ advantage x :=
    calc δ ≤ |((unif K).ex fun x => (unif X).pr fun W => E (W, x)) - (unif K).ex fun _ => P| := by
          rwa [Law.ex_const, ← pr_pair_eq_ex_snd]
      _ ≤ (unif K).ex advantage := Law.abs_ex_sub_le _ fun _ => le_rfl
      _ ≤ _ := ex_le_add_mul_pr _ (by positivity) le_one
  linarith

/-- Let a fraction `q` of the earlier coins `C` win with probability 3/4 over the samples `Y` and the later coins `D`.
Then for a quarter of the samples, a fraction q/8 of all the coins wins. -/
theorem often_after_last_stage {C Y D : Type} [Finite C] [Nonempty C] [Finite Y] [Nonempty Y] [Finite D] [Nonempty D]
    (win : C → Y → D → Prop) {q : ℝ} (q_pos : 0 < q)
    (many : q ≤ (unif C).pr fun c => 3 / 4 ≤ (unif (Y × D)).pr fun w => win c w.1 w.2) :
    1 / 4 ≤ (unif Y).pr fun y => q / 4 * (1 / 2) ≤ (unif (C × D)).pr fun co => win co.1 y co.2 := by
  -- For such earlier coins, half of the samples win with half of the later coins.
  have halves (c : C) (likely : 3 / 4 ≤ (unif (Y × D)).pr fun w => win c w.1 w.2) :
      1 / 2 ≤ (unif Y).pr fun y => 1 / 2 ≤ (unif D).pr (win c y) := by
    have markov := ex_le_add_mul_pr (unif Y) (f := fun y => (unif D).pr (win c y) - 1 / 2) (b := 1 / 2) le_rfl
      fun y => by linarith [(unif D).pr_le_one (win c y)]
    simp only [Law.ex_sub, Law.ex_const, sub_nonneg] at markov
    rw [pr_unif_prod] at likely
    linarith
  -- Now draw the samples before the earlier coins.
  calc (1 / 4 : ℝ) = 1 / 2 / 2 := by norm_num
    _ ≤ (unif Y).pr fun y => q * (1 / 2) / 2 ≤ (unif C).pr fun c => 1 / 2 ≤ (unif D).pr (win c y) :=
        often_likely_swap _ _ q_pos (by norm_num) many halves
    _ ≤ _ := Law.pr_mono _ fun y useful =>
        mul_le_pr_pair (by norm_num) (le_trans (by linarith) useful) fun _ half => half

/-- **The success probability of one attempt,** in abstract form, once the samples of the first predictor are fixed.

1. A fraction `q1` of the coins `D1` gives a good predictor for sums (`G1`).
2. From each of these, the lists `Y2` and the coins `D2` give a good predictor for one output (`G2`) (p2, q2)-often.
3. For each of those, a fraction `q3` of the guesses `D3` wins with probability 3/4 over the voting samples `Y3` and
   their coins `D4`.

Then for a fraction p2/8 of all the samples, a fraction q1 p2 q2 q3/16 of all the coins wins. -/
theorem often_through_stages {Y2 Y3 D1 D2 D3 D4 : Type} [Finite Y2] [Nonempty Y2] [Finite Y3] [Nonempty Y3]
    [Finite D1] [Nonempty D1] [Finite D2] [Nonempty D2] [Finite D3] [Nonempty D3] [Finite D4] [Nonempty D4]
    (G1 : D1 → Prop) (G2 : D1 → Y2 → D2 → Prop) (win : Y2 × Y3 → D1 × D2 × D3 × D4 → Prop)
    {q1 q2 q3 p2 : ℝ} (q1_pos : 0 < q1) (q2_pos : 0 < q2) (q3_pos : 0 < q3) (p2_pos : 0 < p2)
    (sums : q1 ≤ (unif D1).pr G1)
    (output : ∀ a, G1 a → p2 ≤ (unif Y2).pr fun y => q2 ≤ (unif D2).pr (G2 a y))
    (votes : ∀ a y b, G2 a y b →
      q3 ≤ (unif D3).pr fun g => 3 / 4 ≤ (unif (Y3 × D4)).pr fun w => win (y, w.1) (a, b, g, w.2)) :
    p2 / 2 * (1 / 4) ≤ (unif (Y2 × Y3)).pr fun y =>
      q1 * p2 / 2 * (q2 * q3) / 4 * (1 / 2) ≤ (unif (D1 × D2 × D3 × D4)).pr (win y) := by
  -- Draw the lists before the first coins. A fraction p2/2 of the lists suits many of those coins.
  have lists : p2 / 2 ≤ (unif Y2).pr fun y => q1 * p2 / 2 ≤ (unif D1).pr fun a => q2 ≤ (unif D2).pr (G2 a y) :=
    often_likely_swap G1 _ q1_pos p2_pos.le sums output
  refine mul_le_pr_pair (by norm_num) lists fun y useful => ?_
  -- For such lists, the fractions of the first three kinds of coins multiply.
  have ready : q1 * p2 / 2 * (q2 * q3) ≤ (unif (D1 × D2 × D3)).pr fun c =>
      3 / 4 ≤ (unif (Y3 × D4)).pr fun w => win (y, w.1) (c.1, c.2.1, c.2.2, w.2) :=
    mul_le_pr_pair (by positivity) useful fun a many => mul_le_pr_pair q3_pos.le many (votes a y)
  -- Draw the voting samples before all of these, and regroup the coins.
  refine (often_after_last_stage (fun (c : D1 × D2 × D3) z d => win (y, z) (c.1, c.2.1, c.2.2, d))
    (by positivity) ready).trans (Law.pr_mono _ fun z wins => ?_)
  let join : (D1 × D2 × D3) × D4 ≃ D1 × D2 × D3 × D4 :=
    { toFun := fun ((a, b, g), d) => (a, b, g, d), invFun := fun (a, b, g, d) => ((a, b, g), d) }
  rw [← law_bijective join.bijective]
  exact wins

/-! ## Matching the parameters of the stages

Here `La` is the paper's Λ, and the distinguisher has advantage δ/2 on the key at hand. -/

/-- The fraction δ/(256Λ) of useful batches is the product of δ/4, for the samples of the first predictor, and 1/(64Λ),
for the other samples. -/
theorem useful_batch_fraction_eq {δ La : ℝ} (La_pos : 0 < La) :
    δ / (256 * La) = δ / 2 / 2 * (1 / (8 * La) / 2 * (1 / 4)) := by
  field

/-- The fraction of useful coins, multiplied out from those of the two predictors and of the guess for `xorVote`. Here
`T` stands for 2^c. -/
theorem useful_xor_coin_fraction_eq {δ La m T c E : ℝ}
    (La_pos : 0 < La) (m_pos : 0 < m) (T_pos : 0 < T) (c_pos : 0 < c) (E_pos : 0 < E) :
    δ ^ 3 / (2 ^ 30 * m ^ 4 * La ^ 4 * T * c * E) =
      δ / 2 / (4 * m ^ 2) * (1 / (8 * La)) / 2 *
        ((δ / 2 / (2 * m)) ^ 2 / (16 * La * T * c * E) * ((1 / (32 * La)) ^ 2 / 4)) / 4 * (1 / 2) := by
  field

/-- The condition of `XorVotesRecoverKey` on the number n of votes, for the correlation κ = 1/(32Λ) that the XOR lemma
gives. -/
theorem enough_xor_votes {a La n : ℝ} (La_pos : 0 < La) (h : 2 ^ 20 * a * La ^ 4 ≤ n) :
    a ≤ n * (1 / (32 * La)) ^ 4 :=
  calc a = 2 ^ 20 * a * La ^ 4 * (1 / (32 * La)) ^ 4 := by field
    _ ≤ _ := by gcongr

/-- The condition 8Λ ≤ ε² 4^E of the XOR lemma on the number of scales, for the correlation ε = δ/(4m) of the first
predictor. Here `F` stands for 4^E. -/
theorem enough_rounding_scales {δ La m F : ℝ} (m_pos : 0 < m) (h : 128 * La * m ^ 2 ≤ δ ^ 2 * F) :
    8 * La ≤ (δ / 2 / (2 * m)) ^ 2 * F :=
  calc 8 * La = 128 * La * m ^ 2 / (16 * m ^ 2) := by field
    _ ≤ δ ^ 2 * F / (16 * m ^ 2) := by gcongr ?_ / _
    _ = _ := by ring

end Prediction
