import ShannonKEM.Correctness.FailureRates
import ShannonKEM.Statements.Classical
/-!
# Sender and recipient almost always agree

The key and the rows do not depend on the masks or on the sender's randomness, so those can be drawn
last.
-/
noncomputable section
namespace ShannonKEM.KEM.Correctness
open Classical Params
variable {P : Params} {δ δ' : ℝ}

theorem pr_withMasksAndCoins (E : P.Hash → Prop) :
    (unif P.Hash).pr E = (unif P.Hash).ex fun H => (unif P.Hash).ex fun G =>
      (unif P.Hash).pr fun G' => E (withUse 5 G' (withUse 2 G H)) :=
  (ex_withUse 5 _).trans (ex_withUse 2 _)

theorem agree_withMasksAndCoins (use : ℕ) (G G' H : P.Hash) (h : use ≠ 2 ∧ use ≠ 5 := by decide) :
    Agree use (withUse 5 G' (withUse 2 G H)) H :=
  (agree_withUse use 5 _ _ h.2).trans (agree_withUse use 2 _ _ h.1)

theorem agrees_of_decrypt (X : P.Implementation) (sk : P.SecretKey) (x : P.Point) (H : P.Hash)
    (h : X.decrypt H sk (encrypt H (publicKey H sk) x) = x ∘ .inr) : X.Agrees H sk x :=
  ⟨h, decaps_of_decrypt X H sk x h⟩

/-- **Theorem 4.1**, from the bound for the message code. Every key that passes the overlap test can come
out of the sampler, so that bound applies to it. -/
theorem everyKeyRarelyFails (fits : Fits P) (rates : KeyRates P δ δ')
    (onto : ∀ e : Fin P.ℓA → P.SecretVector, (∀ i, P.HasWeight (e i)) →
      ∃ b, Slots.sampleVectors P.k P.ℓA P.t b = e) {bound : ℝ} (le : δ' ≤ bound) :
    P.EveryKeyRarelyFails bound := by
  intro X sk H₀ x weight passes
  have rate : keyRate sk.vectors ≤ bound := by
    obtain ⟨b, hb⟩ := onto _ weight
    have sampled : Slots.sampleKey P.k P.overlap (fun _ => b) = sk.vectors := by
      rw [Slots.sampleKey, hb, Scheme.firstPassing, ite_eq_left passes]
    have := rates.passing fun _ => b
    rw [sampled] at this
    exact (this passes).trans le
  have possible := pr_unif_pos (E := fun H : P.Hash => row H sk.seed = row H₀ sk.seed) ⟨H₀, rfl⟩
  rw [Law.pr_cond possible, div_le_iff₀ possible, pr_withMasksAndCoins,
    Law.pr_eq _ (fun H => row H sk.seed = row H₀ sk.seed), ← Law.ex_const_mul]
  refine Law.ex_mono _ fun H => ?_
  simp only [fun G G' => row_congr (agree_withMasksAndCoins 1 G G' H)]
  by_cases rows : row H sk.seed = row H₀ sk.seed
  · simp only [rows, true_and, ite_true, mul_one]
    exact (ex_disagreement_le fits X H sk x (X.Agrees · sk x) (agrees_of_decrypt X sk x)).trans rate
  · simp only [rows, false_and, ite_false, mul_zero, Law.pr_false, Law.ex_const, le_refl]

/-- The key that a master seed gives is distributed as if its block were a constant. -/
theorem ex_keyVectors (fits : Fits P) (s₀ : MasterSeed) (φ : (Fin P.ℓA → P.SecretVector) → ℝ) :
    (unif P.Hash).ex (fun H => φ (expand H (H (masterInput s₀))).vectors) =
      (unif (Slots.Samples P.ℓA P.t)).ex fun x => φ (Slots.sampleKey P.k P.overlap x) := by
  rw [ex_withUse 4]
  refine (Law.ex_congr _ fun H => ?_).trans (Law.ex_const _ _)
  simp only [fun G => expand_congr (agree_withUse_self 4 G H),
    fun G => agree_withUse 3 4 G H (by decide) _ (useOf_masterInput s₀)]
  exact (ex_expand fits.key _ fun sk => φ sk.vectors).trans (by simp only [Law.ex_const])

theorem rarelyFails (fits : Fits P) (rates : KeyRates P δ δ') {bound : ℝ}
    (le : δ + 1 / 2 ^ 384 ≤ bound) : P.RarelyFails bound := by
  intro X s₀ x
  have mean := ex_keyVectors fits s₀ fun e =>
    keyRate e + if ¬ Slots.PassesOverlapTest P.overlap e then 1 else 0
  rw [Law.ex_add (unif (Slots.Samples P.ℓA P.t)), ← Law.pr_eq] at mean
  refine le_trans ?_ (mean.trans_le ((add_le_add rates.mean rates.rejection).trans le))
  rw [pr_withMasksAndCoins]
  refine Law.ex_mono _ fun H => ?_
  simp only [fun G G' => keyGen_congr (agree_withMasksAndCoins 3 G G' H)
    (agree_withMasksAndCoins 4 G G' H)]
  rw [keyGen_eq]
  generalize expand H (H (masterInput s₀)) = sk
  by_cases passes : Slots.PassesOverlapTest P.overlap sk.vectors
  · simp only [passes, ite_true, Option.some.injEq, exists_eq_left', not_true, ite_false, add_zero]
    exact ex_disagreement_le fits X H sk x (X.Agrees · sk x) (agrees_of_decrypt X sk x)
  · rw [ite_eq_left passes]
    exact Law.ex_le_const _ fun _ => (Law.pr_le_one _ _).trans
      (le_add_of_nonneg_left (keyRate_nonneg _))

end ShannonKEM.KEM.Correctness
