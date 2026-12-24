import CipherToDecoding.Cipher.Family
import CipherToDecoding.Statements
import Shared.Complexity.Circuit.Boolean
import Shared.Probability.Measure.Measurable
import Shared.Probability.Part

/-!
# From random matrices to almost all fixed matrices

The argument for Theorem 7.6. If key recovery is not hard for random matrices, then at infinitely many lengths a circuit
finds the key almost always. By Markov's inequality it does so for all but a small fraction of the matrices, as small as
we like. So the matrices for which key recovery is hard form a null set. The exponents in the assumptions can be lowered
a little, so that it suffices to treat the rational ones.
-/

namespace CipherToDecoding
open Complexity Cryptography Filter MeasureTheory

/-- Fewer pairs and smaller circuits do not help. -/
theorem KeyRecoveryHard.mono {E : ℕ → Cipher} {q B q' B' : ℕ → ℕ} {matrices : ∀ i, Law (E i).Matrices}
    (h : KeyRecoveryHard E q B matrices) (fewer : ∀ i, q' (E i).n ≤ q (E i).n) (smaller : ∀ i, B' (E i).n ≤ B (E i).n) :
    KeyRecoveryHard E q' B' matrices := by
  obtain ⟨δ, pos, h⟩ := h
  refine ⟨δ, pos, h.mono fun i h A hA => le_of_eq_of_le ?_
    (h (fun v => A (v.1, fun j => v.2 (j.castLE (fewer i)))) ((hA.mono (smaller i)).comp_proj (by fun_prop)))⟩
  simp only [Cipher.keyRecovery, Cipher.knownPairs, examples, Law.pr_bind, Law.pr_map, pr_law]
  exact Law.ex_congr _ fun ω => (pr_unif_comp (law_restrict (Fin.castLE_injective (fewer i))) _).symm

/-- A circuit that fails with probability below `ε δ` for random matrices fails with probability below `δ` for all but a
fraction `ε` of the fixed matrices. -/
theorem Cipher.pr_unpredictable_le (E : Cipher) {q B : ℕ} {ε δ : ℝ} (pos : 0 < δ)
    (broken : ¬Unpredictable (E.keyRecovery (unif _) q) B (1 - ε * δ)) :
    ((unif _).pr fun L => Unpredictable (E.keyRecovery (.pure L) q) B (1 - δ)) ≤ ε := by
  simp only [Unpredictable, not_forall, not_le] at broken
  obtain ⟨A, hA, success⟩ := broken
  let failure (L : E.Matrices) := 1 - (E.keyRecovery (.pure L) q).pr fun p => A p.1 = p.2
  have mean : (unif _).ex failure = 1 - (E.keyRecovery (unif _) q).pr fun p => A p.1 = p.2 := by
    simp only [failure, Law.ex_sub, Law.ex_const, Cipher.keyRecovery, Law.pr_bind, Law.ex_prod', Law.ex_pure]
  refine le_trans (Law.pr_mono _ fun L safe => le_sub_comm.1 (safe A hA))
    ((Law.pr_ge_le _ (φ := failure) (fun _ => sub_nonneg.2 (Law.pr_le_one _ _)) pos).trans ?_)
  rw [mean, div_le_iff₀ pos]
  linarith

/-- A strict bound on `c / z` survives when `z` is lowered to a suitable rational number. -/
theorem exists_rat_div_lt {c z bound : ℝ} (c_pos : 0 < c) (z_pos : 0 < z) (h : c / z < bound) :
    ∃ r : ℚ, (0 : ℝ) < r ∧ r < z ∧ c / r < bound := by
  have pos := (div_pos c_pos z_pos).trans h
  obtain ⟨r, above, below⟩ := exists_rat_btwn ((div_lt_comm₀ z_pos pos).1 h)
  have r_pos := (div_pos c_pos pos).trans above
  exact ⟨r, r_pos, below, (div_lt_comm₀ pos r_pos).1 above⟩

namespace Family
variable {y : ℝ} (E : Family y)

/-- At each block length the matrices are uniform. -/
theorem drawMatrices_real_eval (i : ℕ) (P : (E.member i).Matrices → Prop) :
    E.drawMatrices.real {L | P (L i)} = (unif _).pr P := by
  classical
  have : MeasurableSingletonClass (GL (ZMod (E.member i).n) F2) :=
    ⟨fun A => ⟨{A.val}, .singleton _, Set.ext fun _ => Units.val_inj⟩⟩
  have uniform : MeasurePreserving (Function.eval i) E.drawMatrices (ProbabilityTheory.uniformOn .univ) :=
    measurePreserving_eval_infinitePi _ i
  refine (uniform.measureReal_preimage (s := {L | P L}) MeasurableSet.of_discrete.nullMeasurableSet).trans ?_
  rw [Measure.real, ProbabilityTheory.uniformOn_univ, ← Finset.coe_filter_univ, Measure.count_apply_finset, pr_unif]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]

/-- For almost all fixed matrices, key recovery is hard only if it is hard for random matrices. -/
theorem ae_hard_for_random (q B : ℕ → ℕ) :
    ∀ᵐ L ∂E.drawMatrices, KeyRecoveryHard E.member q B (fun i => .pure (L i)) → KeyRecoveryHard E.member q B := by
  by_cases hard : KeyRecoveryHard E.member q B
  · exact .of_forall fun _ _ => hard
  let Safe (δ : ℝ) (i) (L : (E.member i).Matrices) :=
    Unpredictable ((E.member i).keyRecovery (.pure L) (q (E.member i).n)) (B (E.member i).n) (1 - δ)
  have null (j i₀ : ℕ) : ∀ᵐ L ∂E.drawMatrices, L ∉ {L | ∀ i ≥ i₀, Safe (1 / (j + 1)) i (L i)} := by
    have small : (0 : ℝ) < 1 / (j + 1) := by positivity
    rw [← measure_eq_zero_iff_ae_notMem, ← measureReal_eq_zero_iff]
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε pos => ?_) measureReal_nonneg
    obtain ⟨i, late, broken⟩ := frequently_atTop.1 (not_eventually.1 fun h => hard ⟨_, mul_pos pos small, h⟩) i₀
    have rare := (E.drawMatrices_real_eval i _).trans_le ((E.member i).pr_unpredictable_le small broken)
    refine le_trans (measureReal_mono ?_) rare
    exact fun _ safe => safe i late
  filter_upwards [ae_all_iff.2 fun j => ae_all_iff.2 (null j)] with L broken ⟨δ, pos, safe⟩
  obtain ⟨i₀, safe⟩ := eventually_atTop.1 safe
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt pos
  exact (broken j i₀ fun i late A hA => (safe i late A hA).trans (by linarith)).elim

/-- For almost all fixed matrices, each of the two assumptions implies its counterpart for random matrices. -/
theorem ae_assumptions : ∀ᵐ L ∂E.drawMatrices,
    (E.HardAtOneExponent (fun i => .pure (L i)) → E.HardAtOneExponent fun _ => unif _) ∧
    (E.HardAtTwoExponents (fun i => .pure (L i)) → E.HardAtTwoExponents fun _ => unif _) := by
  filter_upwards [ae_all_iff.2 fun r : ℚ => E.ae_hard_for_random (subexp r) (subexp r),
    ae_all_iff.2 fun r : ℚ => E.ae_hard_for_random (· / 4) (subexp r)] with L from_many from_few
  have le {α β : ℝ} (h : α < β) (i) := subexp_mono h.le (E.member i).n
  constructor
  · rintro ⟨hy, γ, hγ, hard⟩
    obtain ⟨r, above, below⟩ := exists_rat_btwn hγ.1
    exact ⟨hy, r, ⟨above, below.trans hγ.2⟩, from_many r (hard.mono (le below) (le below))⟩
  · rintro ⟨y_pos, α, hα, β, hβ, budget, many, few⟩
    obtain ⟨a, α_pos, α_lt, budget⟩ := exists_rat_div_lt y_pos hα.1 (lt_sub_iff_add_lt'.2 budget)
    obtain ⟨b, β_pos, β_lt, budget⟩ := exists_rat_div_lt one_pos hβ.1 (lt_sub_comm.1 budget)
    exact ⟨y_pos, a, ⟨α_pos, α_lt.trans hα.2⟩, b, ⟨β_pos, β_lt.trans hβ.2⟩, lt_sub_iff_add_lt.1 budget,
      from_many a (many.mono (le α_lt) (le α_lt)), from_few b (few.mono (fun _ => le_rfl) (le β_lt))⟩

end Family
end CipherToDecoding
