import Superlinear.Statements
import Superlinear.Quantum.Closure
import Superlinear.Quantum.ToSignedSum
import Superlinear.Quantum.Batches
import Superlinear.Quantum.OneDigit
import Shared.LinearAlgebra.GrowthTactic

/-! # Boolean and quantum circuits (Section 20)

A quantum predictor for some lists gives a signed predictor for `q` times as many (`Quantum/ToSignedSum`). The loss in
correlation does not grow with `q`, so it is harmless once `q` exceeds a fixed power of the word length, and the number
of gates for each bit grows only by a factor O(log q). So the bound for signed sums gives the bound for quantum
circuits, and these include the Boolean ones.

| Step | In the paper | Files in `Quantum/` |
|-|-|-|
| Boolean circuits are quantum circuits, and circuits can be composed | Section 7.1 | `Gates`, `Registers`, `Closure` |
| channels are unitaries on more qubits | Lemma 20.2, Step 1 | `Dilation` |
| the bias is an expectation, and a high power forgets the advice | Steps 1 and 2 | `LocalOperators`, `Observable` |
| rounded gates give a sum over paths | Steps 3 and 4 | `Rounding`, `Paths`, `ToSignedSum` |
| many copies of the problem are one problem | Theorem 20.1 | `Batches` |
| a uniform permutation is a butterfly of one layer | Theorem 7.4 | `OneDigit` |
| the shared library's quantum circuits are a special case of ours | | `SharedModel` | -/

noncomputable section
namespace Superlinear
open Complexity Filter Superlinear.Quantum

/-- To pass from one property of the lengths to another, we may assume that `d` is large and that `w` is at most a
fixed power of it. -/
theorem AtSomeLength.mono {δ : ℝ} {Q Q' : ℕ → ℕ → Prop} (h : AtSomeLength δ Q) (hδ : 0 < δ)
    (implies : ∀ m : ℕ, ∀ᶠ d in atTop, ∀ w, d ≤ w → w ≤ d ^ m → Q d w → Q' d w) : AtSomeLength δ Q' := by
  obtain ⟨m, hm⟩ := exists_nat_ge (1 / δ)
  obtain ⟨d₀, implies⟩ := eventually_atTop.1 (implies m)
  have large : ∀ᶠ p : ℕ in atTop, (d₀ : ℝ) ≤ (p : ℝ) ^ δ :=
    ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  filter_upwards [h, large, eventually_ge_atTop 1] with p ⟨d, w, hd, hw, pd, dw, wp, property⟩ large positive
  have power : (p : ℝ) ≤ d ^ m :=
    calc (p : ℝ) = p ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ p ^ (δ * m) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast positive) ((div_le_iff₀' hδ).1 hm)
      _ = ((p : ℝ) ^ δ) ^ m := by rw [Real.rpow_mul p.cast_nonneg, Real.rpow_natCast]
      _ ≤ d ^ m := pow_le_pow_left₀ (by positivity) pd m
  exact ⟨d, w, hd, hw, pd, dw, wp,
    implies d (by exact_mod_cast large.trans pd) w dw (wp.trans (by exact_mod_cast power)) property⟩

/-- A quantum predictor would give a signed predictor for `2 ^ (j + 1)` copies, if these are enough to absorb the loss
in correlation, and few enough that the rounding costs only a factor `d` in size. -/
theorem NoSignedPredictor.quantum {k K d w j : ℕ} (noPredictor : NoSignedPredictor (K + 1) d w)
    (hk : 1 ≤ k) (hd : 1 ≤ d) (hw : 1 ≤ w)
    (enough : 4 * simulationConstant k * (d ^ K * w) ≤ 2 ^ (j + 1)) (few : 4 * simulationConstant k * (j + 1) ≤ d) :
    NoQuantumPredictor k K d w := by
  rintro T _ r u ⟨x, hT⟩ digits hu keys guess circuit
  have bits : 1 ≤ Fintype.card T * w * 2 ^ w :=
    Nat.mul_pos (Nat.mul_pos (hT ▸ Nat.two_pow_pos x) hw) (Nat.two_pow_pos w)
  have overhead := Nat.le_mul_of_pos_left (Fintype.card T * w * 2 ^ w) (Nat.pow_pos hd (n := K))
  have inputs : len (PredictorInput T r u w) = 4 * (Fintype.card T * w * 2 ^ w) := by
    subst digits
    simp [← pow_mul']
    ring
  -- Fix the signs of the correlations, and preserve the resulting linear functional.
  obtain ⟨ε, unit, linear⟩ := exists_signs keys fun x => (guess x).ex bitSign
  obtain ⟨P, signed, bounded, preserved⟩ :=
    exists_signedSum_mean (Ω := Switches T r u × Arrays T r u w) (s := 4 * (d ^ K * (Fintype.card T * w * 2 ^ w))) hk
      (circuit.mono (by omega)) (by omega) (by omega) (fun ω => question keys ω.1 ω.2)
      (fun ω => ε ω.1 * answer ω.1 ω.2) j
  rw [← linear] at preserved
  -- The signed sum is a predictor for the batch, and it is small.
  have small : simulationConstant k * (4 * (d ^ K * (Fintype.card T * w * 2 ^ w))) * 2 ^ (j + 1) * (j + 1) ≤
      d ^ (K + 1) * (Fintype.card (Fin (2 ^ (j + 1)) × T) * w * 2 ^ w) :=
    calc _ = 4 * simulationConstant k * (j + 1) * (d ^ K * (2 ^ (j + 1) * Fintype.card T * w * 2 ^ w)) := by ring
      _ ≤ d * (d ^ K * (2 ^ (j + 1) * Fintype.card T * w * 2 ^ w)) := Nat.mul_le_mul_right _ few
      _ = _ := by rw [Fintype.card_prod, Fintype.card_fin]; ring
  have weak := noPredictor (Fin (2 ^ (j + 1)) × T) r u
    ⟨j + 1 + x, by rw [Fintype.card_prod, Fintype.card_fin, hT, ← pow_add]⟩
    digits hu (batchKeys keys) (fun x => P (splitInput x))
    ((signed.comp (isProj_splitInput.hasCirc (s := 0))).mono small) fun _ => bounded _
  rw [Fintype.card_prod, Fintype.card_fin] at weak
  -- The loss is at most a factor 2 for each word of the batch.
  have loss : simulationConstant k * (4 * (d ^ K * (Fintype.card T * w * 2 ^ w))) ≤
      2 ^ (j + 1) * Fintype.card T * 2 ^ w :=
    calc _ = 4 * simulationConstant k * (d ^ K * w) * Fintype.card T * 2 ^ w := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ enough)
  refine lt_of_pow_lt_pow_left₀ (2 ^ (j + 1)) (by positivity) (preserved.trans_lt ?_)
  calc _ < (2 : ℝ) ^ (simulationConstant k * (4 * (d ^ K * (Fintype.card T * w * 2 ^ w)))) *
          (1 / 4 ^ (2 ^ (j + 1) * Fintype.card T * 2 ^ w)) :=
        mul_lt_mul_of_pos_left ((le_butterflyCorrelation_batch keys unit P).trans_lt weak) (by positivity)
    _ ≤ 2 ^ (2 ^ (j + 1) * Fintype.card T * 2 ^ w) * (1 / 4 ^ (2 ^ (j + 1) * Fintype.card T * 2 ^ w)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two loss) (by positivity)
    _ = _ := by
        rw [← one_div_pow, ← one_div_pow, ← mul_pow, ← pow_mul', Nat.mul_assoc]
        norm_num

/-- There is room for the number of copies: its logarithm can be small next to `d`, while it exceeds any power of
`d`. -/
theorem eventually_exists_copies (c n : ℕ) (hc : 0 < c) :
    ∀ᶠ d in atTop, ∃ j, c * d ^ n ≤ 2 ^ (j + 1) ∧ c * (j + 1) ≤ d := by
  have outgrows : ∀ᶠ j : ℕ in atTop, c * (c * (j + 2)) ^ n ≤ 2 ^ (j + 1) := by growth
  obtain ⟨j₀, outgrows⟩ := eventually_atTop.1 outgrows
  filter_upwards [eventually_ge_atTop ((j₀ + 1) * c)] with d large
  have quotient : j₀ + 1 ≤ d / c := (Nat.le_div_iff_mul_le hc).2 large
  obtain ⟨j, hj⟩ : ∃ j, d / c = j + 1 := ⟨d / c - 1, by omega⟩
  have below : d ≤ c * (j + 2) := (hj ▸ Nat.lt_mul_div_succ d hc).le
  exact ⟨j, (Nat.mul_le_mul_left c (Nat.pow_le_pow_left below n)).trans (outgrows j (by omega)),
    hj ▸ Nat.mul_div_le d c⟩

/-- **Theorem 20.1** follows from Theorem 16.2. -/
theorem quantumPredictorBound_of_signed (signed : SignedPredictorBound) : QuantumPredictorBound := fun K => by
  obtain ⟨δ, hδ, lengths⟩ := signed (K + 1)
  refine ⟨δ, hδ, fun k => lengths.mono hδ fun m => ?_⟩
  filter_upwards [eventually_exists_copies (4 * simulationConstant (k + 1)) (K + m) (by rw [simulationConstant]; omega),
    eventually_ge_atTop 1] with d ⟨j, enough, few⟩ hd w dw wd noPredictor T _ r u hT digits hu keys guess circuit
  refine noPredictor.quantum k.succ_pos hd (hd.trans dw) (le_trans ?_ enough) few T r u hT digits hu keys guess
    (circuit.mono_arity k.le_succ)
  rw [pow_add]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ wd)

/-- **Theorem 7.4** is the case of one digit. One more factor `d` pays for giving the circuit a copy of its input. -/
theorem guessingIsHard_of_quantum (bound : QuantumPredictorBound) : GuessingIsHard := fun K => by
  obtain ⟨δ, hδ, lengths⟩ := bound (K + 1)
  refine ⟨δ, hδ, fun k => (lengths (k + 3)).mono hδ fun _ => ?_⟩
  filter_upwards [eventually_ge_atTop 5] with d hd w _ _ noPredictor t ht
  have quantum (labels : Lists t w (2 * w)) (guess : _ → Law F2)
      (circuit : HasQuantumCirc (k + 3) guess (d ^ K * (t * w * 2 ^ w))) :
      meanCorrelation labels (fun x => (guess x).ex bitSign) < 2 ^ (-(t * 2 ^ w / d) : ℝ) := by
    rw [meanCorrelation_eq]
    refine (noPredictor (Fin t) 1 w (by rwa [Fintype.card_fin]) (one_mul w) (.inl rfl) _ _
      ((circuit.comp (by omega) (isProj_inputAsLists.hasCirc (s := 0))).mono ?_)).trans_le ?_
    · have inputs : len (Lists t w (2 * w) × Lists t w w × Lists t w w) = 4 * (t * w * 2 ^ w) := by simp; ring
      have overhead := Nat.le_mul_of_pos_left (t * w * 2 ^ w) (Nat.pow_pos (a := d) (n := K) (by omega))
      have room := Nat.mul_le_mul_right (d ^ K * (t * w * 2 ^ w)) hd
      rw [inputs, Fintype.card_fin, pow_succ', Nat.mul_assoc d]
      omega
    · rw [Fintype.card_fin, one_div, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg ?_)
      push_cast
      exact div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ d))
  exact ⟨fun labels guess circuit => quantum labels _ (.of_hasCirc (by omega) circuit),
    fun labels guess circuit => quantum labels guess (circuit.mono_arity (by omega))⟩

end Superlinear
