import ThreeXors.Background.Probability.AveragingAndRepetition
import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey
import ThreeXors.ThreeObjects.HintProblem.HiddenBitsOfKey
import ThreeXors.ThreeObjects.InvertingToDistinguishing.PredictorsAndVotes

/-! # From a distinguisher to a predictor (Lemma 15.13)

Yao's hybrid argument turns a distinguisher with advantage δ on m outputs into a predictor with advantage δ/m on average
over the samples, but it may be that only a fraction δ/m of the lists of samples are of any use. A stopping-time
argument shows that a fraction δ/2 are useful, if the index of the hybrid is guessed after the samples have been drawn.

Let Φ_i(W) be the probability that the distinguisher accepts the first i samples of W followed by random ones. As the
samples are revealed one by one, its mean moves by δ in all. So with probability δ/2 there is a step at which the
expected move, given the samples so far, exceeds δ/(2m) (`stopping_time_bound`). Twice that move is the mean correlation
of the predictor at this index (`correlation_eq_increment`). -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace Prediction
open Pke Classical
open Function (update)

/-- Drawing one part of a uniform element again does not change a mean. -/
theorem ex_resample_part {Ω Y : Type} [Finite Ω] [Nonempty Ω] [Finite Y] [Nonempty Y] {get : Ω → Y} {set : Ω → Y → Ω}
    (part : IsPart get set) (f : Ω → ℝ) : (unif Ω).ex f = (unif Ω).ex fun ω => (unif Y).ex fun a => f (set ω a) :=
  congrArg (·.ex f) (part.law_eq id)

variable {Y : Type} [Finite Y] [Nonempty Y] {m : ℕ}

/-! ## The stopping-time argument -/

/-- `Φ i` takes values in [0, 1] and depends only on the first i entries of the list. -/
structure IsRevealedGradually (Φ : ℕ → (Fin m → Y) → ℝ) : Prop where
  eq_of_agree : ∀ (i : ℕ) W W', (∀ j : Fin m, j.1 < i → W j = W' j) → Φ i W = Φ i W'
  nonneg : ∀ i W, 0 ≤ Φ i W
  le_one : ∀ i W, Φ i W ≤ 1

/-- The paper's D_i: the expected change of `Φ` when the entry at `i` is revealed, given the entries of `W` before it.
Indices start at 0 here, so this is the step from `Φ i` to `Φ (i + 1)`. -/
def expectedIncrement (Φ : ℕ → (Fin m → Y) → ℝ) (i : Fin m) (W : Fin m → Y) : ℝ :=
  ((unif Y).ex fun a => Φ (i + 1) (update W i a)) - Φ i W

/-- None of the first `i` expected increments exceeds γ. The paper's χ_i is the indicator of this event. -/
def SmallIncrements (Φ : ℕ → (Fin m → Y) → ℝ) (γ : ℝ) (i : ℕ) (W : Fin m → Y) : Prop :=
  ∀ j : Fin m, j < i → expectedIncrement Φ j W ≤ γ

/-- The product χ_i Φ_i, which follows `Φ` until an expected increment exceeds γ, and then drops to 0. -/
def untilLargeIncrement (Φ : ℕ → (Fin m → Y) → ℝ) (γ : ℝ) (i : ℕ) (W : Fin m → Y) : ℝ :=
  if SmallIncrements Φ γ i W then Φ i W else 0

section
variable {Φ : ℕ → (Fin m → Y) → ℝ} {γ : ℝ}

/-- An expected increment is known before its step is taken. -/
theorem expectedIncrement_update (hΦ : IsRevealedGradually Φ) {i j : Fin m} (hji : j ≤ i) (W : Fin m → Y) (a : Y) :
    expectedIncrement Φ j (update W i a) = expectedIncrement Φ j W := by
  have before : Φ j (update W i a) = Φ j W := hΦ.eq_of_agree _ _ _ fun t ht => by grind
  have after (b : Y) : Φ (j + 1) (update (update W i a) j b) = Φ (j + 1) (update W j b) :=
    hΦ.eq_of_agree _ _ _ fun t ht => by grind
  simp only [expectedIncrement, before, after]

/-- So the mean of χ_i Φ_i gains at most γ in a step. -/
theorem ex_untilLargeIncrement_succ (hΦ : IsRevealedGradually Φ) (γ_nonneg : 0 ≤ γ) (i : Fin m) :
    (unif (Fin m → Y)).ex (untilLargeIncrement Φ γ (i + 1)) ≤
      (unif (Fin m → Y)).ex (untilLargeIncrement Φ γ i) + γ := by
  -- This holds even with all entries but the one at i fixed.
  have given (W : Fin m → Y) :
      ((unif Y).ex fun a => untilLargeIncrement Φ γ (i + 1) (update W i a)) ≤ untilLargeIncrement Φ γ i W + γ := by
    have decided (a : Y) : SmallIncrements Φ γ (i + 1) (update W i a) ↔ SmallIncrements Φ γ (i + 1) W :=
      forall₂_congr fun j hj => by rw [expectedIncrement_update hΦ (by omega)]
    simp only [untilLargeIncrement, decided]
    by_cases small : SmallIncrements Φ γ (i + 1) W
    · have earlier : SmallIncrements Φ γ i W := fun j hj => small j (by omega)
      simp only [ite_eq_left small, ite_eq_left earlier]
      exact sub_le_iff_le_add'.1 (small i (by omega))
    · simp only [ite_eq_right small, Law.ex_const]
      split_ifs <;> linarith [hΦ.nonneg i W]
  rw [ex_resample_part (isPart_update i)]
  exact (Law.ex_mono _ given).trans_eq (by rw [Law.ex_add, Law.ex_const])

/-- **The stopping-time argument.** The mean of `Φ` gains at most mγ in all, plus the probability that some expected
increment exceeds γ. -/
theorem stopping_time_bound (hΦ : IsRevealedGradually Φ) (γ_nonneg : 0 ≤ γ) :
    (unif (Fin m → Y)).ex (Φ m) ≤ (unif (Fin m → Y)).ex (Φ 0) + m * γ +
      (unif (Fin m → Y)).pr fun W => ∃ i, γ < expectedIncrement Φ i W := by
  have slow (i : ℕ) (hi : i ≤ m) :
      (unif (Fin m → Y)).ex (untilLargeIncrement Φ γ i) ≤ (unif (Fin m → Y)).ex (Φ 0) + i * γ := by
    induction i with
    | zero =>
      rw [Nat.cast_zero, zero_mul, add_zero]
      exact Law.ex_mono _ fun W => by simp [untilLargeIncrement, SmallIncrements]
    | succ i ih =>
      push_cast
      linarith [ih (by omega), ex_untilLargeIncrement_succ hΦ γ_nonneg ⟨i, hi⟩]
  -- Dropping to 0 loses at most 1.
  have loss (W : Fin m → Y) :
      Φ m W ≤ untilLargeIncrement Φ γ m W + if ∃ i, γ < expectedIncrement Φ i W then 1 else 0 := by
    have small_iff : SmallIncrements Φ γ m W ↔ ¬∃ i, γ < expectedIncrement Φ i W := by simp [SmallIncrements]
    simp only [untilLargeIncrement, small_iff]
    split_ifs <;> linarith [hΦ.le_one m W]
  have mean_loss := (unif (Fin m → Y)).ex_mono loss
  rw [Law.ex_add, ← Law.pr_eq] at mean_loss
  linarith [slow m le_rfl]

/-- If the mean of `Φ` moves by δ in either direction, then with probability δ - mγ some expected increment exceeds γ in
absolute value. -/
theorem pr_large_increment (hΦ : IsRevealedGradually Φ) (γ_nonneg : 0 ≤ γ) {δ : ℝ}
    (moves : δ ≤ |(unif (Fin m → Y)).ex (Φ m) - (unif (Fin m → Y)).ex (Φ 0)|) :
    δ - m * γ ≤ (unif (Fin m → Y)).pr fun W => ∃ i, γ < |expectedIncrement Φ i W| := by
  obtain rises | falls := le_abs.1 moves
  · calc δ - m * γ ≤ (unif (Fin m → Y)).pr fun W => ∃ i, γ < expectedIncrement Φ i W := by
          linarith [stopping_time_bound hΦ γ_nonneg]
      _ ≤ _ := Law.pr_mono _ fun W ⟨i, large⟩ => ⟨i, large.trans_le (le_abs_self _)⟩
  · -- Then 1 - Φ rises, and it has the opposite increments.
    have flipped : IsRevealedGradually fun i W => 1 - Φ i W :=
      ⟨fun i W W' agree => by rw [hΦ.eq_of_agree i W W' agree],
        fun i W => sub_nonneg.2 (hΦ.le_one i W), fun i W => sub_le_self _ (hΦ.nonneg i W)⟩
    have opposite (i W) : expectedIncrement (fun i W => 1 - Φ i W) i W = -expectedIncrement Φ i W := by
      simp only [expectedIncrement, Law.ex_sub, Law.ex_const]
      ring
    have bound := stopping_time_bound flipped γ_nonneg
    simp only [opposite, Law.ex_sub, Law.ex_const] at bound
    calc δ - m * γ ≤ (unif (Fin m → Y)).pr fun W => ∃ i, γ < -expectedIncrement Φ i W := by linarith
      _ ≤ _ := Law.pr_mono _ fun W ⟨i, large⟩ => ⟨i, large.trans_le (neg_le_abs _)⟩

end

/-! ## The hybrids

From here on, `l` gives the output at each hyperedge, and `A` is the distinguisher. -/

/-- The answer of a distinguisher as a real number, so that its mean is the probability of accepting. -/
def acceptIndicator (b : F2) : ℝ := if b = 1 then 1 else 0

/-- Yao's identity for a single bit `y`. Show the test `B` a random bit b, and guess `B b + b + σ`. Up to its sign, the
correlation of this guess with `y` is twice the advantage of `B` in telling `y` from a random bit. -/
theorem ex_sg_guess_from_test (B : F2 → F2) (σ y : F2) :
    ((unif F2).ex fun b => sg (B b + b + σ + y)) =
      -(2 * sg σ) * (acceptIndicator (B y) - (unif F2).ex fun b => acceptIndicator (B b)) := by
  rw [ex_unif_F2, ex_unif_F2]
  obtain rfl | rfl := F2.eq_zero_or_one y <;> obtain rfl | rfl := F2.eq_zero_or_one σ <;>
    obtain h₀ | h₀ := F2.eq_zero_or_one (B 0) <;> obtain h₁ | h₁ := F2.eq_zero_or_one (B 1) <;>
    simp only [h₀, h₁, sg_add] <;> norm_num [sg, acceptIndicator]

section
variable (l : Y → F2) (A : (Fin m → Y) × V m → F2)

/-- The paper's Φ_i(W): the probability that `A` accepts the first i hyperedges of `W` with their true outputs, followed
by fresh hyperedges with random bits. -/
def hybridAcceptance (i : ℕ) (W : Fin m → Y) : ℝ :=
  (unif ((Fin m → Y) × V m)).ex fun r =>
    acceptIndicator (A (fun j => if j.1 < i then W j else r.1 j, fun j => if j.1 < i then l (W j) else r.2 j))

theorem hybridAcceptance_isRevealedGradually : IsRevealedGradually (hybridAcceptance l A) where
  eq_of_agree i W W' agree := by simp +contextual only [hybridAcceptance, agree]
  nonneg i W := Law.const_le_ex _ fun r => ite_nonneg zero_le_one le_rfl
  le_one i W := Law.ex_le_const _ fun r => ite_le_one le_rfl zero_le_one

/-- The first hybrid has only random bits. -/
theorem ex_hybridAcceptance_first :
    (unif (Fin m → Y)).ex (hybridAcceptance l A 0) = (unif ((Fin m → Y) × V m)).pr fun ω => A ω = 1 := by
  unfold hybridAcceptance
  simp [Law.pr_eq, acceptIndicator]

/-- The last hybrid has only true outputs. -/
theorem ex_hybridAcceptance_last :
    (unif (Fin m → Y)).ex (hybridAcceptance l A m) = (unif (Fin m → Y)).pr fun W => A (W, fun j => l (W j)) = 1 := by
  unfold hybridAcceptance
  simp [Law.pr_eq, acceptIndicator]

variable (i : Fin m) (W : Fin m → Y)

/-- The answer of `A` when it is shown the true samples of `W` before the index `i`, the hyperedge `a` with the bit `b`
at `i`, and the hyperedges and bits of `r` after it. -/
def hybridAnswer (r : (Fin m → Y) × V m) (a : Y) (b : F2) : F2 :=
  A (fun j => if j < i then W j else if j = i then a else r.1 j,
     fun j => if j < i then l (W j) else if j = i then b else r.2 j)

/-- In the hybrid after the step at `i`, the bit there is the true output. -/
theorem hybridAcceptance_after_step :
    ((unif Y).ex fun a => hybridAcceptance l A (i + 1) (update W i a)) =
      (unif ((Fin m → Y) × V m)).ex fun r => (unif Y).ex fun a => acceptIndicator (hybridAnswer l A i W r a (l a)) := by
  unfold hybridAcceptance hybridAnswer
  rw [Law.ex_comm]
  congr 1 with r
  congr 1 with a
  congr 3 <;> funext j <;> grind

/-- In the hybrid before that step, it is a random bit. -/
theorem hybridAcceptance_before_step :
    hybridAcceptance l A i W = (unif ((Fin m → Y) × V m)).ex fun r => (unif Y).ex fun a =>
      (unif F2).ex fun b => acceptIndicator (hybridAnswer l A i W r a b) := by
  unfold hybridAcceptance hybridAnswer
  -- Draw the fresh bit and the fresh hyperedge at i again.
  rw [ex_resample_part (isPart_update i).snd, ex_resample_part (isPart_update i).fst]
  congr 1 with r
  congr 1 with a
  congr 1 with b
  congr 3 <;> funext j <;> grind

/-- The predictor also shows `A` a random bit at `i`, and adds that bit and σ to the answer. -/
theorem ex_sg_hybridPredictor (σ : F2) :
    ((unif ((Fin m → Y) × V m)).ex fun r => (unif Y).ex fun a =>
      sg (hybridPredictor A W (fun j => l (W j)) (i, r.1, r.2, σ) a + l a)) =
    (unif ((Fin m → Y) × V m)).ex fun r => (unif Y).ex fun a =>
      (unif F2).ex fun b => sg (hybridAnswer l A i W r a b + b + σ + l a) := by
  rw [ex_resample_part (isPart_update i).snd]
  congr 1 with r
  rw [Law.ex_comm]
  simp only [hybridPredictor, hybridAnswer, Function.update_apply, ite_true]

/-- **Yao's identity, for fixed samples.** Averaged over the fresh hyperedges and bits, the correlation of the predictor
at the index `i` is twice the expected increment there, with a sign that σ controls. -/
theorem correlation_eq_increment (σ : F2) :
    ((unif ((Fin m → Y) × V m)).ex fun r => (unif Y).ex fun a =>
      sg (hybridPredictor A W (fun j => l (W j)) (i, r.1, r.2, σ) a + l a)) =
      -(2 * sg σ) * expectedIncrement (hybridAcceptance l A) i W := by
  rw [ex_sg_hybridPredictor, expectedIncrement, hybridAcceptance_after_step, hybridAcceptance_before_step]
  simp only [ex_sg_guess_from_test, Law.ex_const_mul, Law.ex_sub]

/-- If the expected increment at some index exceeds γ in absolute value, then a fraction γ/(2m) of the coins gives the
predictor correlation γ. -/
theorem many_coins_predict [NeZero m] {γ : ℝ} (γ_nonneg : 0 ≤ γ)
    (large : γ < |expectedIncrement (hybridAcceptance l A) i W|) :
    γ / (m * 2) ≤ (unif (HybridCoins Y m)).pr fun co =>
      γ ≤ (unif Y).ex fun a => sg (hybridPredictor A W (fun j => l (W j)) co a + l a) := by
  let correlation (co : HybridCoins Y m) : ℝ :=
    (unif Y).ex fun a => sg (hybridPredictor A W (fun j => l (W j)) co a + l a)
  -- With the right σ, the mean correlation is at least 2γ.
  obtain ⟨σ, mean⟩ : ∃ σ, 2 * γ ≤ (unif ((Fin m → Y) × V m)).ex fun r => correlation (i, r.1, r.2, σ) := by
    simp only [correlation, correlation_eq_increment]
    obtain rises | falls := lt_abs.1 large
    · exact ⟨1, by norm_num [sg]; linarith⟩
    · exact ⟨0, by norm_num [sg]; linarith⟩
  -- So it is at least γ for a fraction γ of the fresh hyperedges and bits.
  have often : γ ≤ (unif ((Fin m → Y) × V m)).pr fun r => γ ≤ correlation (i, r.1, r.2, σ) := by
    have le_one (r : (Fin m → Y) × V m) : correlation (i, r.1, r.2, σ) ≤ 1 := Law.ex_le_const _ fun _ => sg_le_one _
    linarith [ex_le_add_mul_pr (unif _) γ_nonneg le_one]
  -- The index and σ are guessed.
  let join : ((Fin m → Y) × V m) × (Fin m × F2) ≃ HybridCoins Y m :=
    { toFun := fun ((W', z), i, σ) => (i, W', z, σ), invFun := fun (i, W', z, σ) => ((W', z), i, σ) }
  calc γ / (m * 2) = γ / Fintype.card (Fin m × F2) := by simp
    _ ≤ _ := pr_good_by_guessing join (often.trans (Law.pr_mono _ fun r good => ⟨(i, σ), good⟩))

end

/-- **Proof of Lemma 15.13.** For a fraction δ/2 of the lists of samples, some expected increment of the probability of
accepting exceeds γ = δ/(2m) in absolute value, and then many coins give a good predictor. -/
theorem distinguisher_gives_predictor : DistinguisherGivesPredictor := by
  intro Y _ _ m _ l A δ δ_pos distinguishes
  have m_pos : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have γ_nonneg : 0 ≤ δ / (2 * m) := by positivity
  rw [← ex_hybridAcceptance_last, ← ex_hybridAcceptance_first l] at distinguishes
  rw [show δ / (4 * m ^ 2) = δ / (2 * m) / (m * 2) by ring]
  calc δ / 2 = δ - m * (δ / (2 * m)) := by field
    _ ≤ (unif (Fin m → Y)).pr fun W => ∃ i, δ / (2 * m) < |expectedIncrement (hybridAcceptance l A) i W| :=
        pr_large_increment (hybridAcceptance_isRevealedGradually l A) γ_nonneg distinguishes
    _ ≤ _ := Law.pr_mono _ fun W ⟨i, large⟩ => many_coins_predict l A i W γ_nonneg large

end Prediction
