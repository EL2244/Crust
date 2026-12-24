import NoQuantumKEM.Statements
import NoQuantumKEM.Background.Outputs
import NoQuantumKEM.Walk.Approximate
import NoQuantumKEM.Walk.Equilibrium
import NoQuantumKEM.Walk.Parameters
import NoQuantumKEM.Walk.Stable

/-!
# The walk

Section 7 of the paper. Eve invents an oracle and a key that works for it. She then replaces the invented values by the
real ones, one block at a time, and undoes each replacement that breaks her key. The steps are in the folder `Walk`:

* `Spectral` and `Threshold`: which keys count as working;
* `Stable`: few blocks are dangerous for a key that works with a margin;
* `Amplify` and `Measure`: how Eve measures whether her key works;
* `Move`, `Alternation` and `Approximate`: how she carries her key to a new oracle, or repairs it if that fails;
* `Metropolis`, `Rounds` and `Equilibrium`: the walk itself, and why her key does not wear down;
* `Parameters`: the number of queries.
-/

namespace NoQuantumKEM
open Matrix Finset Shared.Quantum
open scoped ComplexOrder

/-- **Step 3 of the proof.** The dangers of all the blocks add up to at most `4 n² / ξ²` for each key that works with
the margin `ξ`, and to at most `J` for each of the others. -/
theorem IsTest.sum_danger_le {X Y W : Register} [AddCommGroup Y] {V : (X → Y) → Op W} {n J : ℕ} (test : IsTest V n)
    (block : X → Fin J) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∑ j, danger block (fun G => working t (V G)) j ≤
      4 * n ^ 2 / ξ ^ 2 * meanDim V t + J * (meanDim V t - meanDim V (t + ξ)) := by
  have hV (G : X → Y) := (test.isEffect G).posSemidef.isHermitian
  have higher : t ≤ t + ξ := by linarith
  have each (p : OraclePair X Y) : ∑ j, expectation (1 - working t (V (swapBlock block j p).1)) (working t (V p.1)) ≤
      4 * n ^ 2 / ξ ^ 2 * workingDim t (V p.1) + J * (workingDim t (V p.1) - workingDim (t + ξ) (V p.1)) := by
    have robust := (test.stable t hξ block (G := p.1) (G' := fun j => (swapBlock block j p).1)
      fun _ _ elsewhere => (ite_eq_right elsewhere).symm).trans
        (mul_le_mul_of_nonneg_left (antitone_workingDim (hV p.1) higher) (by positivity))
    have fragile := sum_le_sum fun j (_ : j ∈ univ) =>
      (isEffect_of_isProjection (isProjection_working (hV (swapBlock block j p).1) t)).one_sub.expectation_le_trace
        (posSemidef_working_sub (hV p.1) higher)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, trace_sub, Complex.sub_re] at fragile
    simp only [expectation_sub_right, sum_sub_distrib, workingDim] at fragile robust ⊢
    linarith
  simpa only [danger, meanDim, Law.ex_sum, Law.ex_add, Law.ex_sub, Law.ex_const_mul, ex_unif_pair, Law.ex_const] using
    (unif (OraclePair X Y)).ex_mono each

/-- **Proposition 7.1.** -/
theorem walk : Walk := by
  intro X Y W _ test n k J ε v block hn queries hk short hε hε2 hJ good
  obtain ⟨V, isTest, accepts⟩ := ((costs_run test).mono queries).exists_test (· = true)
  simp only [QueryChannel.prob, accepts] at good ⊢
  have hV (G : X → Y) := (isTest.isEffect G).posSemidef.isHermitian
  have k_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  -- Choose the threshold, build the moves, and walk through all the blocks.
  obtain ⟨R, m, r, hR, hm, errors, sharp, cost⟩ := exists_walk_parameters hn hk hε hε2 hJ
  have m_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  obtain ⟨t, high, -, pos, margin, few⟩ := exists_threshold hV hε hε2 hk hm rfl short good
  obtain ⟨moves⟩ := isTest.nonempty_moves hR (by positivity) sharp few
  have hP (G : X → Y) := isProjection_working (hV G) t
  obtain ⟨A, count, mean⟩ := moves.exists_algorithm block hP (Z := meanDim V t) rfl pos (List.finRange J)
  replace errors := mul_le_mul_of_nonneg_right errors pos.le
  refine ⟨A, count.trans (by rwa [List.length_finRange]), ?few_blocks_stay_invented, ?the_key_works⟩
  case few_blocks_stay_invented =>
    have invented := moves.mean_card_le block hP (List.nodup_finRange J)
    rw [List.length_finRange, List.toFinset_finRange] at invented
    have dangers := isTest.sum_danger_le block t (ξ := ε ^ 2 / (4 * k)) (by positivity)
    have many : 4 * n ^ 2 / (ε ^ 2 / (4 * k)) ^ 2 ≤ ε * J :=
      le_of_eq_of_le (by field_simp; ring) (mul_le_mul_of_nonneg_left hJ hε.le)
    have one_le_J : (1 : ℝ) ≤ J := Nat.one_le_cast.2 (block Classical.ofNonempty).pos
    calc _ = moves.mean block (List.finRange J) (fun I _ => (I.card : ℝ) • 1) / meanDim V t := by
          simp only [mean, expectation_smul_left, expectation_one_left, trace_stateWith, mul_comm (probOf ..)]
      _ ≤ _ := (div_le_iff₀ pos).2 <| by
          linear_combination invented + dangers + meanDim V t * many + (J : ℝ) * margin +
            (J + 1 : ℝ) / 2 * errors + ε * meanDim V t / 2 * one_le_J
  case the_key_works =>
    have atEnd := moves.le_mean_test block isTest.isEffect (List.finRange J)
    have atStart := (unif (X → Y)).ex_mono fun G => mul_workingDim_le (hV G) t
    rw [List.length_finRange] at atEnd
    rw [Law.ex_const_mul, ← meanDim] at atStart
    refine le_of_le_of_eq ((le_div_iff₀ pos).2 ?_) (mean fun _ => V)
    linarith [mul_le_mul_of_nonneg_right high pos.le, mul_pos hε pos]

end NoQuantumKEM
