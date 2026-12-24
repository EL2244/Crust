import SuperlinearShares.Dependence.Design
import SuperlinearShares.Dependence.Model

/-!
# Weakly dependent shares compress the table

This is Lemma 10.8. For most sets `J` of the design, one record of about `2^{O(κ)} √N` bits gives the advantages of
most of the `N` coalitions in `J`. The way to decode a record is fixed before the scheme, and neither the record nor
its decoder knows anything about the length of the shares.

The paper goes on to cut the decoded function into level sets, which have values in `{0, 1}`. We keep it as it is,
with values up to the largest weight `B`; the counting has room for that.
-/

noncomputable section

namespace SuperlinearShares

open Finset Real
open scoped BigOperators

variable {T M U L : Type} [DecidableEq T] [Fintype M] [DecidableEq M] [Fintype L] {d : ℕ}

/-- A record lists verdicts of tests on the other sets `k'` of the design. There is one for each value of the secret,
each pair of samples, and each choice of the parties that the test can see. -/
abbrev Record (D : Design T M d) (k : M) (U L : Type) :=
  Bool × L × L × (Σ k' : {k' // k' ≠ k}, (D.blocks k ∩ D.blocks k' : Finset T) → U) → Bool

variable {D : Design T M d} {k : M} {η κ B : ℝ}

/-- Since each test sees at most half of the coalition, a record has at most `2 L² M √N` bits. -/
theorem Record.card_le [Fintype U] [Nonempty U] {R : ℝ} (hR : 0 ≤ R) (root : (Fintype.card U : ℝ) ^ d ≤ R ^ 2) :
    Nat.card (Record D k U L) ≤ exp (2 * Fintype.card L ^ 2 * (Fintype.card M * R)) := by
  classical
  have half (k' : {k' // k' ≠ k}) : (Fintype.card U : ℝ) ^ #(D.blocks k ∩ D.blocks k') ≤ R := by
    refine le_of_pow_le_pow_left₀ two_ne_zero hR (le_trans ?_ root)
    rw [← pow_mul']
    exact pow_le_pow_right₀ (Nat.one_le_cast.2 Fintype.card_pos) (D.overlap k k' k'.2)
  have tests : ∑ k' : {k' // k' ≠ k}, (Fintype.card U : ℝ) ^ #(D.blocks k ∩ D.blocks k') ≤ Fintype.card M * R := by
    refine (sum_le_sum fun k' _ => half k').trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Fintype.card_subtype_le _)) hR
  have two_pow (n : ℕ) : ((2 ^ n : ℕ) : ℝ) ≤ exp n := by
    rw [← mul_one (n : ℝ), exp_nat_mul]
    push_cast
    exact pow_le_pow_left₀ zero_le_two (by linarith [add_one_le_exp 1]) n
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool]
  refine (two_pow _).trans (exp_le_exp.2 ?_)
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma, Fintype.card_fun, Fintype.card_coe]
  push_cast
  linarith [mul_le_mul_of_nonneg_left tests (sq_nonneg (Fintype.card L : ℝ))]

variable [Nonempty L]

/-- The estimate of the advantage of the coalition `i` that a record gives. The weight of a sample depends only on how
many tests accept it. -/
def Record.decode (η B : ℝ) (r : Record D k U L) (i : D.blocks k → U) : ℝ :=
  𝔼 a : L, |𝔼 b : L, 𝔼 s : Bool,
    sign s * min B (exp (4 * η * #{k' | r (s, a, b, ⟨k', fun t => i ⟨t, (mem_inter.1 t.2).1⟩⟩)}))|

theorem Record.abs_decode_le (hB : 0 ≤ B) (r : Record D k U L) (i : D.blocks k → U) : |r.decode η B i| ≤ B :=
  abs_expect_le_const fun _ => (abs_abs _).trans_le <| abs_expect_le_const fun _ => abs_expect_le_const fun _ => by
    rw [abs_mul, abs_sign, one_mul, abs_of_nonneg (le_min hB (exp_pos _).le)]
    exact min_le_left _ _

variable {Ω V : Type}

/-- We record the verdicts of the tests on the samples `z` and `w`, and discard the samples. -/
def Record.ofSamples (corrected : Finset M) (test : ∀ k', Outcome (D.blocks k') U V → Bool)
    (z : L → D.blocks k → U → V) (w : L → T → U × V) : Record D k U L :=
  fun (s, a, b, ⟨k', i⟩) => k'.val ∈ corrected && test k' (s, fun t =>
    if h : t.val ∈ D.blocks k then
      let name := i ⟨t, mem_inter.2 ⟨h, t.2⟩⟩
      (name, z a ⟨t, h⟩ name)
    else w b t)

variable [Fintype T] [Fintype U] [Nonempty U]

/-- **Compression** (Lemma 10.8). If the dependence is at most `κ - 1`, then for all but `κ / 2η²` sets of the design,
the advantages of the coalitions are described by one record, up to a common factor `c`. The error is `4η`, where
the paper has `3η`. -/
theorem compression (D : Design T M d) (hη : 0 < η) (weights : exp (2 * κ / η) ≤ B)
    (samples : B ^ 2 ≤ η ^ 2 * Fintype.card L) (μ : Law Ω) (S : Ω → Bool) (X : T → U → Ω → V)
    (weak : dependence μ X + 1 ≤ κ) :
    ∃ exceptions : Finset M, 2 * η ^ 2 * #exceptions ≤ κ ∧
      ∀ k ∉ exceptions, ∃ r : Record D k U L, ∃ c ∈ Set.Icc (0 : ℝ) 1,
        𝔼 i : D.blocks k → U, |advantage μ S (chosenShares X i) - c * r.decode η B i| ≤ 4 * η := by
  -- Few corrections make the model right about all other sets of the design.
  obtain ⟨corrected, test, few, passes⟩ :=
    boosting (fun k => Outcome.seenBy (D.blocks k)) hη.le ((truth_close_firstModel μ S X).mono weak)
  refine ⟨corrected, few, fun k hk => ?_⟩
  set f : Outcome T U V → ℝ := fun o => 4 * η * #{k' ∈ corrected | test k' (Outcome.seenBy (D.blocks k') o)}
  have predicted := advantage_near_prediction μ S X f (passes k hk)
  -- The weights lie between `1` and `B`.
  have heavy : 1 ≤ (firstModel μ X).ex fun o => exp (f o) :=
    Law.const_le_ex _ fun o => one_le_exp (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  have light (o) : exp (f o) ≤ B := by
    refine (exp_le_exp.2 ?_).trans weights
    have : f o ≤ 4 * η * #corrected := mul_le_mul_of_nonneg_left (Nat.cast_le.2 (card_filter_le _ _)) (by linarith)
    exact this.trans ((le_div_iff₀ hη).2 (by linarith))
  set c := ((firstModel μ X).ex fun o => exp (f o))⁻¹
  have hc : c ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.2 (by linarith), inv_le_one_of_one_le₀ heavy⟩
  -- So few samples estimate the prediction.
  obtain ⟨z, w, sampled⟩ := exists_samples (L := L) (unif (D.blocks k → U)) (everyShare μ X (D.blocks k))
    (.pi (oneBlock μ X)) (ψ := fun i z w => imbalance f (fill i (fun t => z t (i t)) w))
    (fun _ _ _ => abs_expect_le_const fun s => by
      rw [abs_mul, abs_sign, one_mul, abs_of_pos (exp_pos _)]; exact light _) hη.le samples
  -- The estimate can be read off the verdicts.
  let r : Record D k U L := .ofSamples corrected test z w
  have verdicts (i : D.blocks k → U) (s a b) :
      4 * η * #{k' | r (s, a, b, ⟨k', fun t => i ⟨t, (mem_inter.1 t.2).1⟩⟩)} =
        f (s, fill i (fun t => z a t (i t)) (w b)) := by
    refine congrArg (fun n : ℕ => 4 * η * n) ?_
    rw [← card_image_of_injective _ Subtype.val_injective]
    congr 1
    ext k'
    simp only [mem_image, mem_filter, mem_univ, true_and, r, Record.ofSamples, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by rintro ⟨k', h, rfl⟩; exact h, fun h => ⟨⟨k', ne_of_mem_of_not_mem h.1 hk⟩, h, rfl⟩⟩
  have decoded : 𝔼 i : D.blocks k → U, |prediction μ X f i - r.decode η B i| ≤ 2 * η := by
    simp only [Record.decode, verdicts, min_eq_right (light _)]
    exact (expect_eq_ex_unif _).trans_le sampled
  refine ⟨r, c, hc, ?_⟩
  calc _ ≤ 𝔼 i : D.blocks k → U, (|advantage μ S (chosenShares X i) - c * prediction μ X f i| +
          |prediction μ X f i - r.decode η B i|) := by
        refine expect_le_expect fun i _ => (abs_sub_le _ (c * prediction μ X f i) _).trans (add_le_add le_rfl ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg hc.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hc.2
    _ ≤ 4 * η := by rw [expect_add_distrib]; linarith

end SuperlinearShares
