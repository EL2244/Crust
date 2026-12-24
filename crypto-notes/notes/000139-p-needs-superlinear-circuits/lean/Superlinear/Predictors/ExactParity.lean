import Superlinear.Statements
import Superlinear.Quantum.Closure
import Shared.Complexity.Circuit.Boolean
import Shared.Probability.Basic
import Shared.Probability.Fourier.Cube

/-! # A task that gives away the parity is hard (Section 7.2)

The proofs of Theorems 1.1 and 1.2 begin in the same way. Label each position with its address. If a right answer to
some task tells us the parity ⟨πY, Z⟩, then a circuit for the task is a predictor whose correlation is at least 1/3, so
it is large. -/

noncomputable section
namespace Superlinear
open Complexity Filter Matrix

variable {α β : Type} [Bits α] [Bits β] {task : α → β → Prop} {k t w : ℕ}

theorem NeedsMoreThan.mono {b b' : ℝ} (h : NeedsMoreThan k task b) (le : b' ≤ b) : NeedsMoreThan k task b' where
  boolean f s circuit right := le.trans_lt (h.boolean f s circuit right)
  quantum f s circuit right := le.trans_lt (h.quantum f s circuit right)

/-- The bit that a predictor has to guess. -/
def permutedParity (π : Fin t → Equiv.Perm (Word w)) (Y Z : Lists t w w) : F2 := ∑ ι, ∑ j, permute π Y ι j ⬝ᵥ Z ι j

/-- What a predictor reads: the permuted labels, `Y` and `Z`. -/
abbrev ParityInput (t w : ℕ) : Type := Lists t w (2 * w) × Lists t w w × Lists t w w

theorem len_parityInput (t w : ℕ) : len (ParityInput t w) = 4 * (t * w * 2 ^ w) := by
  simp only [len_prod, len_fun, len_F2, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  ring

/-- The label of each position is its address, padded with zeros. -/
def addressLabels (t w : ℕ) : Lists t w (2 * w) := fun _ j b => if h : b.val < w then j ⟨b, h⟩ else 0

/-- The labels without their padding. -/
def dropPadding (labels : Lists t w (2 * w)) : Lists t w w := fun ι j b => labels ι j ⟨b, by omega⟩

/-- After permuting, each position knows where its word came from. -/
theorem dropPadding_permute (π : Fin t → Equiv.Perm (Word w)) :
    dropPadding (permute π (addressLabels t w)) = fun ι j => (π ι).symm j := by
  funext ι j b
  exact dite_eq_left b.isLt

@[fun_prop] theorem isProj_dropPadding : IsProj (dropPadding : Lists t w (2 * w) → Lists t w w) := by
  unfold dropPadding
  fun_prop

/-- A guess that is always right with probability 2/3 has a mean correlation of at least 1/3. -/
theorem third_le_meanCorrelation {labels : Lists t w (2 * w)} {guess : ParityInput t w → Law F2}
    (right : ∀ π Y Z, 2 / 3 ≤ (guess (permute π labels, Y, Z)).pr (· = permutedParity π Y Z)) :
    1 / 3 ≤ meanCorrelation labels fun x => (guess x).ex bitSign := by
  have correlation (μ : Law F2) (b : F2) : μ.ex bitSign * bitSign b = 2 * μ.pr (· = b) - 1 := by
    rw [← Law.ex_mul_const, μ.ex_bitSign_mul (fun a => a) fun _ => b]
  refine Law.const_le_ex _ fun π => le_trans (Law.const_le_ex _ ?_) (le_abs_self _)
  rintro ⟨Y, Z⟩
  show 1 / 3 ≤ (guess (permute π labels, Y, Z)).ex bitSign * bitSign (permutedParity π Y Z)
  rw [correlation]
  linarith [right π Y Z]

/-- The predictor's input, suitably wired, is a question for the task, and any right answer yields the parity. The bits
of the question and the gates that finish the job are together at most `c` for each bit of `Y`. -/
def GivesParity (task : α → β → Prop) (t w c : ℕ) : Prop :=
  ∃ (question : ParityInput t w → α) (finish : ParityInput t w × β → F2) (gates : ℕ),
    IsProj question ∧ HasCirc finish gates ∧ len α + gates ≤ c * (t * w * 2 ^ w) ∧
    ∀ π Y Z answer, task (question (permute π (addressLabels t w), Y, Z)) answer →
      finish ((permute π (addressLabels t w), Y, Z), answer) = permutedParity π Y Z

/-- A circuit for such a task is a predictor, at the price of a few more gates for each bit. -/
theorem NoPredictor.needsMoreThan {κ c : ℕ} {ε : ℝ} (hard : NoPredictor (max k 3) t w κ ε) (hε : ε ≤ 1 / 3)
    (gives : GivesParity task t w c) : NeedsMoreThan k task ((κ - (c + 4)) * (t * w * 2 ^ w : ℕ)) := by
  obtain ⟨question, finish, gates, wiring, finishing, cheap, correct⟩ := gives
  have predicts (f : α → Law β) (right : ∀ x, 2 / 3 ≤ (f x).pr (task x)) :
      ε ≤ meanCorrelation (addressLabels t w) fun x => ((f (question x)).map fun y => finish (x, y)).ex bitSign :=
    hε.trans <| third_le_meanCorrelation (guess := fun x => (f (question x)).map fun y => finish (x, y)) fun π Y Z =>
      (right _).trans (Law.pr_mono _ (correct π Y Z))
  have room {s : ℕ} (small : ¬(κ - (c + 4) : ℝ) * (t * w * 2 ^ w : ℕ) < s) :
      s + len α + gates + len (ParityInput t w) ≤ κ * (t * w * 2 ^ w) := by
    rw [len_parityInput]
    generalize t * w * 2 ^ w = N at cheap small ⊢
    have : s + c * N + 4 * N ≤ κ * N := by exact_mod_cast (by linarith : (s + c * N + 4 * N : ℝ) ≤ κ * N)
    omega
  constructor
  · intro f s circuit right
    by_contra small
    have predictor := finishing.comp ((IsProj.id.hasCirc (s := 0)).prodMk (circuit.comp_proj wiring))
    refine not_le.2 (hard.boolean (addressLabels t w) _ (predictor.mono (by have := room small; omega))) ?_
    classical
    exact predicts (fun x => .pure (f x)) fun x => by rw [Law.pr_pure, ite_eq_left (right x)]; norm_num
  · intro f s circuit right
    by_contra small
    have three := le_max_right k 3
    have predictor := ((circuit.mono_arity (le_max_left k 3)).comp three (wiring.hasCirc (s := 0))).map three finishing
    exact not_le.2 (hard.quantum (addressLabels t w) _ (predictor.mono (by have := room small; omega)))
      (predicts f right)

/-- The correlation that Theorem 7.4 rules out is less than that of a circuit with bounded error. -/
theorem threshold_le_third {d : ℕ} (ht : 0 < t) (hd : 0 < d) (hw : d ≤ w) :
    (2 : ℝ) ^ (-(t * 2 ^ w / d) : ℝ) ≤ 1 / 3 := by
  have twice : 2 * d ≤ t * 2 ^ w :=
    ((Nat.mul_le_mul_left 2 hw).trans (Nat.mul_le_pow (by decide) w)).trans (Nat.le_mul_of_pos_left _ ht)
  have exponent : (2 : ℝ) ≤ t * 2 ^ w / d := (le_div_iff₀ (by exact_mod_cast hd)).2 (by exact_mod_cast twice)
  calc (2 : ℝ) ^ (-(t * 2 ^ w / d) : ℝ)
    _ ≤ 2 ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ ≤ 1 / 3 := by norm_num

/-- Below every large `p` there is a word length at which any task that gives away the parity needs about `p ^ δ` gates
for each bit. -/
theorem GuessingIsHard.exact_parity (hard : GuessingIsHard) :
    ∃ δ > (0 : ℝ), ∀ k, ∀ᶠ p : ℕ in atTop, ∃ w : ℕ, w.isPowerOfTwo ∧ (p : ℝ) ^ δ ≤ w ∧ w ≤ p ∧
      ∀ {α β : Type} [Bits α] [Bits β] {task : α → β → Prop} {t c : ℕ}, t.isPowerOfTwo → GivesParity task t w c →
        NeedsMoreThan k task (((p : ℝ) ^ δ - (c + 4)) * (t * w * 2 ^ w : ℕ)) := by
  obtain ⟨δ, hδ, hard⟩ := hard 1
  refine ⟨δ, hδ, fun k => (hard (max k 3)).mono ?_⟩
  rintro p ⟨d, w, hd, hw, large, d_le, w_le, none⟩
  refine ⟨w, hw, large.trans (by exact_mod_cast d_le), w_le, fun ht gives => ?_⟩
  have weak := threshold_le_third (Nat.pos_of_isPowerOfTwo ht) (Nat.pos_of_isPowerOfTwo hd) d_le
  refine ((none _ ht).needsMoreThan weak gives).mono (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  rw [pow_one]
  linarith

end Superlinear
