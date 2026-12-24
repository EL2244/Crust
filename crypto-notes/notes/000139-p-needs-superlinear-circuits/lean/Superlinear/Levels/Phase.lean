import Superlinear.Levels.Masks

/-! # Masking the input of a predictor (Lemma 18.7, Step 1)

A predictor `e(Y, Z)` guesses the sign of the inner product of `Z` with the permuted list `Y`. It is right only on
average over `Y` and `Z`, and with an advantage that may be exponentially small.

So we add masks to both lists before we ask it, and correct its answer for the masks. The correction needs the masks to
be permuted, but not the lists. With uniform masks, the mean result would be exactly the true sign times the
correlation. With the signed measure of Lemma 18.1, it is the true sign times an amplitude that is close to the
correlation for most `Y` and `Z`.

A list has a word in `ω` at each position in `ι`. The word that arrives at `p` comes from `σ p`, so `σ` is the inverse
of the paper's π. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
variable {ι ω : Type} [Fintype ι] [DecidableEq ι] [Strings ω] [Fintype ω]

/-- The guess `e`, times the true sign. -/
def score (e : (ι → ω) → (ι → ω) → ℝ) (σ : ι → ι) (Y Z : ι → ω) : ℝ := e Y Z * character (fun p => Y (σ p)) Z

/-- The correlation of `e` with the true sign, for one permutation. -/
def correlation (e : (ι → ω) → (ι → ω) → ℝ) (σ : ι → ι) : ℝ :=
  (unif (ι → ω)).ex fun Y => (unif (ι → ω)).ex fun Z => score e σ Y Z

section OnePermutation
variable {e : (ι → ω) → (ι → ω) → ℝ}

omit [DecidableEq ι] [Fintype ω] in
theorem abs_score_le (bounded : ∀ Y Z, |e Y Z| ≤ 1) (σ : ι → ι) (Y Z : ι → ω) : |score e σ Y Z| ≤ 1 := by
  rw [score, abs_mul, abs_character, mul_one]
  exact bounded Y Z

theorem abs_correlation_le (bounded : ∀ Y Z, |e Y Z| ≤ 1) (σ : ι → ι) : |correlation e σ| ≤ 1 :=
  Law.abs_ex_le_const _ fun Y => Law.abs_ex_le_const _ (abs_score_le bounded σ Y)

theorem correlation_eq_zero (silent : ∀ Y Z, e Y Z = 0) (σ : ι → ι) : correlation e σ = 0 := by
  simp only [correlation, score, silent, zero_mul, Law.ex_const]

variable [AddCommGroup ω] [LinearBits ω] {Seed : Type} [Strings Seed] [Fintype Seed] {G : Seed → ω × ω} {t : ℕ}

/-- The score on masked lists. Item `i` has a pair `Δ i` of masks: one for its own word in `Y`, and one for the word at
its destination in `Z`. -/
def maskedScore (e : (ι → ω) → (ι → ω) → ℝ) (σ : ι → ι) (Y Z : ι → ω) (Δ : ι → ω × ω) : ℝ :=
  score e σ (fun i => Y i + (Δ i).1) fun p => Z p + (Δ (σ p)).2

/-- The paper's `u`: the masked score, integrated against the signed measure. -/
def amplitude (t : ℕ) (G : Seed → ω × ω) (e : (ι → ω) → (ι → ω) → ℝ) (σ : ι → ι) (Y Z : ι → ω) : ℝ :=
  ∑ Δ, nearlyUniform t G Δ * maskedScore e σ Y Z Δ

/-- The paper's `Ψ`: the true sign, times the amplitude. -/
def phase (t : ℕ) (G : Seed → ω × ω) (e : (ι → ω) → (ι → ω) → ℝ) (σ : ι → ι) (Y Z : ι → ω) : ℝ :=
  character (fun p => Y (σ p)) Z * amplitude t G e σ Y Z

omit [LinearBits ω] in
/-- The amplitude is at most the total mass of the signed measure. -/
theorem abs_amplitude_le (bounded : ∀ Y Z, |e Y Z| ≤ 1) (σ : ι → ι) (Y Z : ι → ω) :
    |amplitude t G e σ Y Z| ≤ 2 ^ (2 * Fintype.card ι) := by
  have each (Δ : ι → ω × ω) : |nearlyUniform t G Δ * maskedScore e σ Y Z Δ| ≤ |nearlyUniform t G Δ| :=
    (abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg _) (abs_score_le bounded σ _ _))
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun Δ _ => each Δ).trans (sum_abs_nearlyUniform _))

/-- In the mean square, the amplitude is close to the correlation. -/
theorem amplitude_close {δ : ℝ} (bias : SmallBias G δ) (δ1 : δ ≤ 1) (bounded : ∀ Y Z, |e Y Z| ≤ 1) (σ : ι ≃ ι) :
    (unif (ι → ω)).ex (fun Y => (unif (ι → ω)).ex fun Z => (amplitude t G e σ Y Z - correlation e σ) ^ 2) ≤
      (2 ^ Fintype.card ι * δ ^ t) ^ 2 := by
  -- Give each item its own word of `Y` and the word of `Z` at its destination. Then masking is adding `Δ`.
  let byItems : (ι → ω) × (ι → ω) ≃ (ι → ω × ω) :=
    { toFun lists i := (lists.1 i, lists.2 (σ.symm i))
      invFun items := (fun i => (items i).1, fun p => (items (σ p)).2)
      left_inv _ := by simp
      right_inv _ := by simp }
  have regroup (f : (ι → ω × ω) → ℝ) :
      (unif _).ex f = (unif (ι → ω)).ex fun Y => (unif (ι → ω)).ex fun Z => f fun i => (Y i, Z (σ.symm i)) :=
    (ex_unif_equiv byItems f).symm.trans (ex_unif_pair _)
  have smooth := nearlyUniform_smooths (t := t) bias δ1
    fun items : ι → ω × ω => abs_score_le bounded σ (fun i => (items i).1) fun p => (items (σ p)).2
  simp only [regroup, Pi.add_apply, Prod.fst_add, Prod.snd_add, Equiv.symm_apply_apply] at smooth
  exact smooth

omit [DecidableEq ι] [Fintype ω] in
/-- **The correction for the masks.** We can compute neither the true sign of the lists nor that of the masked lists.
But their product needs only the masks to be permuted: on the right, `σ` is never applied to `Y` or `Z`. -/
theorem sign_mul_maskedScore (σ : ι ≃ ι) (Y Z : ι → ω) (Δ : ι → ω × ω) :
    character (fun p => Y (σ p)) Z * maskedScore e σ Y Z Δ =
      character (fun i => Y i + (Δ i).1) (fun i => (Δ i).2) * character (fun p => (Δ (σ p)).1) Z *
        e (fun i => Y i + (Δ i).1) fun p => Z p + (Δ (σ p)).2 := by
  rw [maskedScore, score, mul_left_comm, mul_comm]
  refine congrArg (· * _) ?_
  simp only [character_pi]
  rw [← σ.prod_comp fun i => character (Y i + (Δ i).1) (Δ i).2, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  rw [character_add, add_character _ _ (Z p), ← mul_assoc, ← mul_assoc, character_mul_self, one_mul, mul_comm]

end OnePermutation

/-- **Step 1.** A program computes the phase, with one run of the predictor and one movement of the masks. Now the
predictor `e` also sees the labels, and it answers 0 if they are not valid. -/
theorem runs_phase [AddCommGroup ω] [LinearBits ω] {O : Oracle} {A Seed : Type} [Strings A] [Fintype A] [Strings Seed]
    [Fintype Seed] {C : Cells ι A} {G : Seed → ω × ω} {e : (ι → A) → (ι → ω) → (ι → ω) → ℝ} {t guessCost moveCost : ℕ}
    (runs : Runs O 1 (fun (x : (ι → A) × (ι → ω) × (ι → ω)) (_ : Unit) => e x.1 x.2.1 x.2.2) guessCost)
    (invalid : ∀ α Y Z, ¬Function.Bijective (C.goal α) → e α Y Z = 0) (mover : MovesMasks O C G t moveCost) :
    Runs O 1 (fun (x : (ι → A) × (ι → ω) × (ι → ω)) (_ : Unit) => phase t G (e x.1) (origin (C.goal x.1)) x.2.1 x.2.2)
      (guessCost + moveCost + Fintype.card ι * (8 * len Seed + 23 * len ω + 2 * O.guessPrice + 20) + 10) := by
  obtain ⟨_, move, moved⟩ := mover
  -- Given the masks at both ends, ask the predictor and correct its answer. Here `z` is `((α, Y, Z), Δ, Δ ∘ σ)`.
  have ask := runs.pre (s := 2 * (Fintype.card ι * len ω))
    fun z : ((ι → A) × (ι → ω) × (ι → ω)) × (ι → ω × ω) × (ι → ω × ω) =>
      (z.1.1, fun i => z.1.2.1 i + (z.2.1 i).1, fun p => z.1.2.2 p + (z.2.2 p).2)
  have signs : IsSignedSum (fun z : ((ι → A) × (ι → ω) × (ι → ω)) × (ι → ω × ω) × (ι → ω × ω) =>
      character (fun i => z.1.2.1 i + (z.2.1 i).1) (fun i => (z.2.1 i).2) *
        character (fun p => (z.2.2 p).1) z.1.2.2) _ :=
    (isSignedSum_character (s := Fintype.card ι * len ω) (t := 0) (by gates) (by gates)).mul
      (isSignedSum_character (s := 0) (t := 0) (by gates) (by gates))
  have corrected := (Runs.of_bounded (M := 0) signs fun z => by simp [abs_mul]).mul ask
  -- One term of the signed measure first computes the masks from its exception bits and coins.
  have oneTerm :=
    (move.pre (s := 0) fun z : ((ι → A) × (ι → ω) × (ι → ω)) × (ι → Bool) × (ι → Seed × ω × ω) => (z.1.1, z.2)).bind
      (corrected.pre (s := 0) fun z => (z.1.1, z.2))
  -- Integrate it by Lemma 18.1(c).
  have integral := oneTerm.nearlyUniform t G fun x Δ _ =>
    character (fun p => x.2.1 (origin (C.goal x.1) p)) x.2.2 * maskedScore (e x.1) (origin (C.goal x.1)) x.2.1 x.2.2 Δ
  refine (integral ?term).finish (fun x _ => ?value) ?cost <;> clear integral oneTerm corrected signs ask
  case term =>
    rintro ⟨α, Y, Z⟩ exceptional coins - few
    rw [sign_mul_maskedScore]
    by_cases valid : Function.Bijective (C.goal α)
    · simp only [moved (α, exceptional, coins) ⟨valid, few⟩, sum_ind_eq]
    · simp only [invalid α _ _ valid, mul_zero, sum_const_zero]
  case value =>
    rw [phase, amplitude, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  case cost => lengths; linarith

end Superlinear.Recursion
