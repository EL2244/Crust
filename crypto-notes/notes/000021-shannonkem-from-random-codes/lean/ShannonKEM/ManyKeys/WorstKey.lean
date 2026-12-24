import ShannonKEM.ManyKeys.MasterSeeds
import ShannonKEM.ManyKeys.SquareRoots
/-!
# The worst of many keys

Very few keys fail much more often than the average one. So among 2^32 keys there is almost never such a
key, and if there is, the bound for every key applies.
-/
noncomputable section
namespace ShannonKEM.KEM.ManyKeys
open Classical Params Correctness Bridge
variable {P : Params}

theorem keyFailure_le (fits : Fits P) (X : P.Implementation) (sk : P.SecretKey) :
    X.keyFailure sk ≤ keyRate sk.vectors := by
  refine ciSup_le fun H₀ => ciSup_le fun x => ?_
  have possible := pr_unif_pos (E := fun H : P.Hash => row H sk.seed = row H₀ sk.seed) ⟨H₀, rfl⟩
  rw [Law.pr_cond possible, div_le_iff₀ possible, pr_withMasksAndCoins,
    Law.pr_eq _ (fun H => row H sk.seed = row H₀ sk.seed), ← Law.ex_const_mul]
  refine Law.ex_mono _ fun H => ?_
  simp only [fun G G' => row_congr (agree_withMasksAndCoins 1 G G' H)]
  by_cases rows : row H sk.seed = row H₀ sk.seed
  · simp only [rows, true_and, ite_true, mul_one]
    exact ex_disagreement_le fits X H sk x (X.Agrees · sk x) (agrees_of_decrypt X sk x)
  · simp only [rows, false_and, ite_false, mul_zero, Law.pr_false, Law.ex_const, le_refl]

/-- The greatest failure probability is at most a threshold, plus the excess of all keys over it. -/
theorem worst_le (fits : Fits P) (X : P.Implementation) (U : ℕ) {θ ε : ℝ} (hθ : 0 ≤ θ)
    (excess : (Fin P.ℓA → P.SecretVector) → ℝ) (nonneg : ∀ e, 0 ≤ excess e)
    (le : ∀ x : Slots.Samples P.ℓA P.t, let e := Slots.sampleKey P.k P.overlap x
      Slots.PassesOverlapTest P.overlap e → keyRate e ≤ θ + excess e)
    (mean : (unif (Slots.Samples P.ℓA P.t)).ex (fun x => excess (Slots.sampleKey P.k P.overlap x)) ≤ ε) :
    withKeys (fun _ _ sk => ⨆ u : Fin U, X.keyFailure (sk u)) ≤ θ + U * ε := by
  rw [withKeys_eq]
  refine Law.ex_le_const _ fun s₀ => ?_
  calc _ ≤ (unif P.Hash).ex fun H => θ + ∑ u, excess (keysOf H s₀ u).vectors :=
        Law.ex_mono _ fun H => ?_
    _ ≤ θ + ∑ _ : Fin U, ε := by
      rw [Law.ex_add, Law.ex_const, Law.ex_sum]
      exact add_le_add le_rfl
        (Finset.sum_le_sum fun u _ => (ex_keyVectors fits (s₀ u) excess).trans_le mean)
    _ = _ := by simp
  have positive : 0 ≤ θ + ∑ u, excess (keysOf H s₀ u).vectors :=
    add_nonneg hθ (Finset.sum_nonneg fun _ _ => nonneg _)
  split_ifs with error
  · exact positive
  · refine Real.iSup_le (fun u => (keyFailure_le fits X _).trans ?_) positive
    obtain ⟨x, sampled⟩ : ∃ x : Slots.Samples P.ℓA P.t,
      Slots.sampleKey P.k P.overlap x = (keysOf H s₀ u).vectors := by
      unfold keysOf expand
      exact ⟨_, by with_reducible rfl⟩
    have := le x
    rw [sampled] at this
    exact (this (not_exists_not.1 error u)).trans (add_le_add le_rfl
      (Finset.single_le_sum (fun u _ => nonneg (keysOf H s₀ u).vectors) (Finset.mem_univ u)))

theorem worstKeyRarelyFails {L : ManyKeyLevel} {Y : ParameterSet} (proved : Proved L Y)
    (numbers : 0 ≤ Y.usualFailure ∧ 0 ≤ Y.unusualKeys ∧
      Y.usualFailure + 2 ^ 32 * (1 / 2 ^ L.fAll * Y.unusualKeys) ≤ 1 / 2 ^ L.f₃₂) :
    L.WorstKeyRarelyFails := by
  intro X U
  have bounds : L.params.code.FailureBounds L.params.k L.params.t L.params.t L.params.m L.params.overlap
      (1 / 2 ^ L.f₁) (1 / 2 ^ L.fAll) Y.usualFailure Y.unusualKeys := by
    rw [← proved.failures.1, ← proved.failures.2.2]
    exact proved.theorems.messages_are_decodable
  have rates := KeyRates.of_bounds bounds
  push_cast at rates
  unfold ManyKeyLevel.δ
  split_ifs with one few
  · refine (worst_le proved.fits X U le_rfl keyRate keyRate_nonneg (fun _ _ => (zero_add _).ge)
      rates.mean).trans ?_
    rw [zero_add]
    exact mul_le_of_le_one_left (by positivity) (mod_cast one)
  · obtain ⟨usual, unusual, sum⟩ := numbers
    obtain ⟨d, bound, -, -, rare, -⟩ := bounds
    have le (x : Slots.Samples L.params.ℓA L.params.t) :
        keyRate (Slots.sampleKey L.params.k L.params.overlap x) ≤ d x :=
      ciSup_le fun p => by rw [← cast_failureProb]; exact Rat.cast_le.2 (bound x p.1 p.2)
    refine (worst_le proved.fits X U (Rat.cast_nonneg.2 usual) (ε := 1 / 2 ^ L.fAll * Y.unusualKeys)
      (fun e => 1 / 2 ^ L.fAll * if Y.usualFailure < keyRate e then 1 else 0) (fun _ => by positivity)
      (fun x passes => ?_) ?_).trans (le_trans ?_ (((Rat.cast_le (K := ℝ)).2 sum).trans_eq (by simp)))
    · split_ifs with above
      · exact le_add_of_nonneg_of_le (by positivity) (by simpa using rates.passing x passes)
      · simpa using above
    · rw [Law.ex_const_mul, ← Law.pr_eq]
      gcongr
      exact (Law.pr_mono _ fun x above => Rat.cast_lt.1 (above.trans_le (le x))).trans
        ((cast_Pr _).ge.trans (Rat.cast_le.2 rare))
    · simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one]
      gcongr
      exact_mod_cast few
  · simpa using worst_le proved.fits X U (θ := 1 / 2 ^ L.fAll) (by positivity) (fun _ => 0)
      (fun _ => le_rfl) (fun x passes => (rates.passing x passes).trans (add_zero _).ge)
      (Law.ex_const _ _).le

end ShannonKEM.KEM.ManyKeys
