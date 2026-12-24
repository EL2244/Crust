import Superlinear.Levels.Phase
import Superlinear.Levels.Recovery

/-! # From a predictor to one layer (Lemma 18.7)

A weak guess of one parity of the permuted words is as good as the permuted words themselves. Masks turn the guess into
the true sign times a nearly constant amplitude (`Phase.lean`), and the Fourier transform turns the sign into the words
(`Recovery.lean`). The program never moves a word. It moves only seeds, and a few exceptional masks.

What remains of the predictor's weakness is a weight, the fourth power of its correlation. The weight depends on the
permutation but not on the words.

Here `ι` is the set of positions, `C` divides it into cells that are copies of `A`, and `ω` is the set of words. Unlike
the paper's, this predictor sees the labels, and the program that turns them into sort keys is part of it
(`Predictor.lean`). -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
variable {O : Oracle} {ι A ω : Type} [Fintype ι] [DecidableEq ι] [Strings A] [Fintype A] [Strings ω] [Fintype ω]
  {C : Cells ι A} {μ : ℕ}

/-! ## What is given, and what is wanted -/

/-- The function `e` of the labels `α` and two lists guesses the sign of the inner product of `Z` with the permuted `Y`.
On average over all labels, valid or not, its correlation is at least `1 / 2 ^ μ` in absolute value. -/
structure IsPredictor (C : Cells ι A) (e : (ι → A) → (ι → ω) → (ι → ω) → ℝ) (μ : ℕ) : Prop where
  bounded : ∀ α Y Z, |e α Y Z| ≤ 1
  invalid : ∀ α Y Z, ¬Function.Bijective (C.goal α) → e α Y Z = 0
  mean : 1 / 2 ^ μ ≤ (unif (ι → A)).ex fun α => |correlation (e α) (origin (C.goal α))|

/-- Some program of cost `c`, in batches of `N`, is such a predictor for the cells `C` and the words `ω`. -/
def Predicts (O : Oracle) (N : ℕ) (C : Cells ι A) (ω : Type) [Strings ω] [Fintype ω] (c μ : ℕ) : Prop :=
  ∃ e : (ι → A) → (ι → ω) → (ι → ω) → ℝ,
    Runs O N (fun (x : (ι → A) × (ι → ω) × (ι → ω)) (_ : Unit) => e x.1 x.2.1 x.2.2) c ∧ IsPredictor C e μ

theorem Predicts.mono {N c c' μ' : ℕ} (h : Predicts O N C ω c μ) (cost : c ≤ c') (weaker : μ ≤ μ') :
    Predicts O N C ω c' μ' := by
  obtain ⟨e, runs, predictor⟩ := h
  exact ⟨e, runs.le cost, predictor.bounded, predictor.invalid, (half_pow_le weaker).trans predictor.mean⟩

/-- The weights `η` of the arrays of labels are at most 1 in absolute value, vanish unless the labels are valid, and
have a mean of at least `1 / 2 ^ μ`. -/
structure IsWeight (C : Cells ι A) (η : (ι → A) → ℝ) (μ : ℕ) : Prop where
  bounded : ∀ α, |η α| ≤ 1
  invalid : ∀ α, ¬Function.Bijective (C.goal α) → η α = 0
  mean : 1 / 2 ^ μ ≤ (unif (ι → A)).ex η

/-- **Definition 18.6: a weighted permutation.** Up to an error `ε`, a program `F` of cost `c` permutes the words within
the cells, with a weight `η` that depends only on the labels. -/
def Weighted (O : Oracle) (C : Cells ι A) (ω : Type) [Strings ω] (c μ : ℕ) (ε : ℝ) : Prop :=
  ∃ (F : (ι → A) × (ι → ω) → (ι → ω) → ℝ) (η : (ι → A) → ℝ), Runs O 1 F c ∧ IsWeight C η μ ∧
    NormLE (fun x Y => F x Y - η x.1 * moves (C.goal x.1) x.2 Y) ε

/-! ## The layer -/

/-- The fourth power of the correlation is a weight, by convexity. -/
theorem IsPredictor.isWeight {e : (ι → A) → (ι → ω) → (ι → ω) → ℝ} (predictor : IsPredictor C e μ) :
    IsWeight C (fun α => correlation (e α) (origin (C.goal α)) ^ 4) (μ * 4) where
  bounded α := (abs_pow _ _).trans_le (pow_le_one₀ (abs_nonneg _) (abs_correlation_le (predictor.bounded α) _))
  invalid α h := by rw [correlation_eq_zero fun Y Z => predictor.invalid α Y Z h]; norm_num
  mean := (le_ex_pow predictor.mean 2).trans_eq (Law.ex_congr _ fun α => Even.pow_abs (by decide) _)

variable [AddCommGroup ω] [LinearBits ω] {Seed : Type} [Strings Seed] [Fintype Seed] {G : Seed → ω × ω} {t x E : ℕ}

/-- The kernel that is recovered from the phase permutes every list `X`, to `E` bits of accuracy. Each of the `t`
corrections gains `x` bits, where `1 / 2 ^ x` is the bias of the generator, and each item loses three bits. -/
theorem recovered_phase_close (bias : SmallBias G (1 / 2 ^ x)) (accurate : E + (3 * Fintype.card ι + 3) ≤ x * t)
    {e : (ι → ω) → (ι → ω) → ℝ} (bounded : ∀ Y Z, |e Y Z| ≤ 1) (σ : ι ≃ ι) (X : ι → ω) :
    ∑ Y, |recovered (phase t G e σ) X Y - correlation e σ ^ 4 * 𝟙[Y = fun p => X (σ p)]| ≤ 1 / 2 ^ E := by
  have error : 4 * (2 * 2 ^ (2 * Fintype.card ι) * (2 ^ Fintype.card ι * (1 / 2 ^ x) ^ t)) ≤ (1 : ℝ) / 2 ^ E :=
    calc _ = (2 : ℝ) ^ (3 * Fintype.card ι + 3) * (1 / 2 ^ (x * t)) := by rw [one_div_pow, ← pow_mul]; ring
      _ ≤ 2 ^ (3 * Fintype.card ι + 3) * (1 / 2 ^ (E + (3 * Fintype.card ι + 3))) :=
        mul_le_mul_of_nonneg_left (half_pow_le accurate) (by positivity)
      _ = 1 / 2 ^ E := two_pow_mul_half_pow _ _
  have pos : (0 : ℝ) < 1 / 2 ^ E := by positivity
  have close := recovered_close (move := fun (Y : ι → ω) p => Y (σ p)) (fun _ _ => rfl)
    (abs_amplitude_le bounded σ) (amplitude_close (t := t) bias (half_pow_le_one x) bounded σ)
    (abs_correlation_le bounded σ) (one_le_pow₀ (by norm_num)) (by positivity)
  exact (close (by linarith [half_pow_le_one E]) X).trans (by linarith)

/-- **Lemma 18.7.** A predictor for the cells gives a weighted permutation of the cells. It runs the predictor four
times and moves the masks four times. Otherwise it spends a constant number of gates on each bit, and of guessed bits on
each item. -/
theorem Predicts.weighted [Nonempty ι] {guessCost moveCost : ℕ} (predicts : Predicts O 1 C ω guessCost μ)
    (mover : MovesMasks O C G t moveCost) (bias : SmallBias G (1 / 2 ^ x))
    (accurate : E + (3 * Fintype.card ι + 3) ≤ x * t) :
    Weighted O C ω (4 * (guessCost + moveCost) + 200 * (Fintype.card ι * (len Seed + len ω + O.guessPrice + 1)))
      (μ * 4) (1 / 2 ^ E) := by
  obtain ⟨e, runs, predictor⟩ := predicts
  -- Step 1 computes the phase, and Steps 2 and 3 recover the words from it.
  have program :=
    Runs.recovered (Ψ := fun α => phase t G (e α) (origin (C.goal α))) (runs_phase runs predictor.invalid mover)
  refine ⟨_, _, program.le ?cost, predictor.isWeight, .of_sum fun ⟨α, X⟩ => ?error⟩
  case cost => lengths; nlinarith only [Fintype.card_pos (α := ι)]
  -- The weight vanishes on the labels that `moves` rejects.
  have ideal (Y : ι → ω) : correlation (e α) (origin (C.goal α)) ^ 4 * moves (C.goal α) X Y =
      correlation (e α) (origin (C.goal α)) ^ 4 * 𝟙[Y = fun p => X (origin (C.goal α) p)] := by
    by_cases valid : Function.Bijective (C.goal α)
    · rw [moves_eq, ind_pos valid, one_mul]
    · rw [predictor.isWeight.invalid α valid, zero_mul, zero_mul]
  simp only [ideal]
  exact recovered_phase_close bias accurate (predictor.bounded α) (origin (C.goal α)) X

end Superlinear.Recursion
