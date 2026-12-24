import NoQuantumKEM.BlackBox.SideBySide
import Shared.Probability.Concentration.Hoeffding

/-!
# The constant 2/3 is a convention

The remark after Definition 11.1. If decryption has the advantage `1 / P`, then `2 P²` repetitions with independent keys
and a majority vote are correct with probability 2/3. An advantage against the repeated scheme gives one against the
original that is smaller by the factor `2 P²`.

The paper asks for an advantage on each plaintext. We need it only for a uniform plaintext, because half of our
repetitions encrypt the opposite bit.
-/

noncomputable section
namespace NoQuantumKEM
open Matrix Finset Shared.Quantum
open scoped Kronecker ComplexOrder

/-- By Hoeffding's inequality, independent votes with the mean advantage `1 / P` usually have a correct majority. -/
theorem le_pr_majority {ι α : Type} [Fintype ι] {P : ℕ} (pos : 0 < P) (many : Fintype.card ι = 2 * P ^ 2)
    (μ : ι → Law α) (vote : ι → α → Bool) (m : Bool)
    (good : 2 * P ^ 2 * (1 / 2 + 1 / P : ℝ) ≤ ∑ i, (μ i).pr (vote i · = m)) :
    2 / 3 ≤ (Law.pi μ).pr fun x => decide (P ^ 2 < ∑ i, if vote i (x i) = true then (1 : ℝ) else 0) = m := by
  have P_pos : (0 : ℝ) < P := Nat.cast_pos.2 pos
  have rare := Law.hoeffding_lower (μ := μ) (S := univ) (X := fun i a => if vote i a = m then 1 else 0)
    (l := fun _ => 0) (u := fun _ => 1) (t := 2 * P) (fun _ _ _ _ => by split_ifs <;> norm_num) (by positivity)
  have exponent : 2 * (2 * P) ^ 2 / ∑ _ : ι, (1 - 0 : ℝ) ^ 2 = 4 := by simp [many]; field_simp; norm_num
  have small : Real.exp (-4) ≤ 1 / 3 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 4])
  rw [show 2 * P ^ 2 * (1 / 2 + 1 / P : ℝ) = P ^ 2 + 2 * P by field_simp] at good
  simp only [exponent, ← Law.pr_eq] at rare
  refine le_trans (by rw [Law.pr_not]; linarith) <| Law.pr_mono _
    (E := fun x => ¬(∑ i, if vote i (x i) = m then 1 else 0) ≤ ∑ i, (μ i).pr (vote i · = m) - 2 * P) fun x typical => ?_
  have total : (∑ i, if vote i (x i) = true then 1 else 0) + (∑ i, if vote i (x i) = false then 1 else 0) =
      (2 * P ^ 2 : ℝ) := by
    rw [← sum_add_distrib, sum_congr (g := fun _ => 1) rfl fun i _ => by cases vote i (x i) <;> simp]
    simp [many]
  cases m
  · exact decide_eq_false (not_lt.2 (by linarith [not_le.1 typical]))
  · exact decide_eq_true (by linarith [not_le.1 typical])

namespace Encryption
variable {L s P : ℕ} (E : Encryption (QueryUpTo L))

/-- The distribution of the decryption of an encryption of `m`. -/
def decryption (F : LengthPreserving) (m : Bool) : Law Bool :=
  have unitary := isUnitary_oracleOf F (L := L)
  (lawOf E.gen unitary).bind fun pk =>
    (isPOVM_proj fun b : Bool => b).law <| ((E.dec pk).isChannel_run unitary).isDensity <|
      (exists_stateWith_eq E.gen unitary pk).choose_spec.1.kronecker
        (((E.enc pk m).isChannel_run unitary).isDensity isDensity_unit)

theorem mass_decryption (F : LengthPreserving) (m b : Bool) : (E.decryption F m).mass b = ∑ pk,
    (E.dec pk).prob (oracleOf F) (stateWith E.gen (oracleOf F) pk ⊗ₖ (E.enc pk m).run (oracleOf F) 1) (· = b) := by
  simp only [decryption, Law.mass_bind, ex_lawOf, IsPOVM.mass_law]
  refine sum_congr rfl fun pk _ => ?_
  conv_rhs => rw [(exists_stateWith_eq E.gen (isUnitary_oracleOf F) pk).choose_spec.2, smul_kronecker, prob_smul]
  rfl

/-- Add `mask` to the plaintext before encrypting it. -/
abbrev masked (mask : Bool) : Encryption (QueryUpTo L) := { E with enc := fun pk m => E.enc pk (mask ^^ m) }

variable {E}

/-- Choose one of several adversaries at random, and take the mask off its answer. -/
theorem exists_unmasked {ι : Type} [Fintype ι] [Nonempty ι] {q : ℕ} (mask : ι → Bool)
    (B : ι → QueryChannel (QueryUpTo L) E.Challenge Bool) (queries : ∀ i, (B i).queries ≤ q) :
    ∃ A, (∀ F, E.advantage A F = (unif ι).ex fun i => (E.masked (mask i)).advantage (B i) F) ∧ A.queries ≤ q := by
  let unmask (b : Bool) : Bool ≃ Bool := ⟨(b ^^ ·), (b ^^ ·), fun _ => by simp, fun _ => by simp⟩
  obtain ⟨A, few, run⟩ := Costs.exists_run_eq <|
    Costs.mix (unif ι) fun i => (costs_unpadded (queries i)).map (isChannel_submatrix (unmask (mask i)))
  refine ⟨A, fun F => ?_, few⟩
  simp only [advantage, guessProb, run, unpadded_padded, expectation_averageState, Law.ex_sub, Law.ex_const]
  refine congrArg (· - _) ((Law.ex_comm ..).trans (Law.ex_congr _ fun i => ?_))
  have same (b m) : (E.masked b).challenge (oracleOf F) m = E.challenge (oracleOf F) (b ^^ m) := rfl
  simp only [ex_unif_bool, same]
  cases mask i <;> simp [expectation_proj, unmask, add_comm]

/-- **The remark after Definition 11.1.** -/
theorem exists_repeated (size : E.SizeAtMost s) (pos : 0 < P) :
    ∃ repeated : Encryption (QueryUpTo L), repeated.SizeAtMost (2 * P ^ 2 * s) ∧
      (∀ F, 1 / 2 + 1 / (P : ℝ) ≤ E.correctness (oracleOf F) → 2 / 3 ≤ repeated.correctness (oracleOf F)) ∧
      ∀ A, ∃ B, (∀ F, E.advantage B F = repeated.advantage A F / (2 * P ^ 2)) ∧
        B.queries ≤ 2 * (2 * P ^ 2 * s) + A.queries := by
  obtain ⟨index⟩ : Nonempty (Fin (2 * P ^ 2) ≃ Bool × Fin (P ^ 2)) := ⟨Fintype.equivOfCardEq (by simp)⟩
  let mask (i : Fin (2 * P ^ 2)) := (index i).1
  obtain ⟨all, size', decrypts, secure⟩ := exists_sideBySide (fun i => E.masked (mask i))
    (fun _ => ⟨size.gen, fun _ _ => size.enc _ _, size.dec, size.lengths⟩)
    (μ := fun i F m => E.decryption F (mask i ^^ m)) fun _ => ⟨E.dec, size.dec, fun F _ => E.mass_decryption F _⟩
  obtain ⟨dec, queries, majority⟩ := decrypts fun x => P ^ 2 < ∑ i, if (mask i ^^ x i) = true then (1 : ℝ) else 0
  refine ⟨{ all with dec }, ⟨size'.gen, size'.enc, queries, size'.lengths⟩, fun F correct => ?_, fun A => ?_⟩
  · refine Law.const_le_ex _ fun m => le_of_le_of_eq ?_ (majority F m m)
    refine le_pr_majority pos (Fintype.card_fin _) _ (fun i b => mask i ^^ b) m <|
      (mul_le_mul_of_nonneg_left correct (by positivity)).trans_eq ?_
    rw [index.sum_comp fun j => (E.decryption F (j.1 ^^ m)).pr fun b => (j.1 ^^ b) = m]
    simp only [correctness, ex_unif_bool, ← mass_decryption, Fintype.sum_prod_type, Law.mass_def]
    cases m <;> simp <;> ring
  · have : Nonempty (Fin (2 * P ^ 2)) := ⟨⟨0, by positivity⟩⟩
    obtain ⟨parts, sum, few⟩ := secure A
    obtain ⟨B, mean, queries⟩ := exists_unmasked (E := E) mask parts few
    exact ⟨B, fun F => by rw [mean, ex_unif, ← sum]; simp; rfl, queries⟩

end Encryption

end NoQuantumKEM
