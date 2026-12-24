import AlekhnovichSize.Keys.Dual
import AlekhnovichSize.Keys.Weight

/-!
# If decoding is hard, then neither party's secret can be found

These are the two reductions in the direction (ii) ⇒ (i) of Theorem 4.3. The first passes to the dual code before the reduction from
search to decision, and not after it as in the paper, because a constant loss is harmless there.
-/

noncomputable section
namespace AlekhnovichSize.UsualKey
open Complexity Cryptography Cryptography.Noise Matrix Real

variable {k t T : ℕ} {ε : ℝ}

theorem ex_transpose (φ : Matrix (Fin (2 * k)) (Fin k) F2 → ℝ) : (unif _).ex φ = (unif (Words k k)).ex fun B => φ Bᵀ :=
  (ex_unif_equiv (transposeAddEquiv _ _ F2).toEquiv φ).symm

/-- The recipient's `z` is hard to find from the key `z B + ξ`, which is an instance of `decoding` with the matrix `Bᵀ`. Any
solution of `H y = H ξ` is `ξ` plus a word of the dual code, so it can serve as such a key. -/
theorem key_hard (hard : Unpredictable (SD (2 * k) k t) (200 * ((2 * k) ^ 5 + T)) ε) :
    (decoding (2 * k) k t).SearchHard T (4 * ε + 1 / 2 ^ k) := by
  intro find small
  let χ := fixedWeight (2 * k) t
  let success (B : Words k k) := (unif _).ex fun z => χ.pr fun ξ => find (Bᵀ, z ᵥ* B + ξ) = z
  let solve (K : Words k k) (z : Str k) (p : Words k k × Str k) :=
    let B := dual p.1 K
    let y := z ᵥ* B + generalizedInverse p.1 *ᵥ p.2
    find (Bᵀ, y) ᵥ* B + y
  have solves {H K} (full : FullRank (dual H K) ∧ FullRank H) :
      success (dual H K) ≤ (unif _).ex fun z => χ.pr fun ξ => solve K z (H, H *ᵥ ξ) = ξ := by
    simp only [success, Law.pr_eq, Law.ex_comm (unif (Str k))]
    refine Law.ex_mono _ fun ξ => ?_
    obtain ⟨z₀, hz₀⟩ := exists_vecMul_dual full.2 full.1 (v := generalizedInverse H *ᵥ H *ᵥ ξ + ξ)
      (by rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, mul_generalizedInverse_mul, F2.module_add_self])
    rw [← Law.pr_eq, ← Law.pr_eq, ← pr_unif_comp (law_add_right z₀)]
    refine Law.pr_mono _ fun z found => ?_
    have key : z ᵥ* dual H K + generalizedInverse H *ᵥ H *ᵥ ξ = (z + z₀) ᵥ* dual H K + ξ := by
      rw [add_vecMul, hz₀, add_assoc, add_add_cancel_right]
    simp only [solve, key, found, add_add_cancel_left]
  calc _ = (unif _).ex success := (ex_transpose _).trans (by simp only [mulVec_transpose]; rfl)
    _ ≤ _ := ex_le_ex_dual (fun _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..)
        fun _ => Law.ex_le_const _ fun _ => Law.pr_le_one ..
    _ ≤ 4 * ((unif _).ex fun H => (unif _).ex fun K => (unif _).ex fun z => χ.pr fun ξ => solve K z (H, H *ᵥ ξ) = ξ) +
          1 / 2 ^ k := by
        gcongr with H K
        split_ifs with full
        exacts [solves full, Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..]
    _ ≤ 4 * ε + 1 / 2 ^ k := by
        gcongr
        refine (Law.ex_comm ..).trans_le (Law.ex_le_const _ fun K => (Law.ex_comm ..).trans_le (Law.ex_le_const _ fun z => ?_))
        exact hard (solve K z) (by simp only [solve, dual]; circuit [small])

/-- The sender's error is hard to find. It is uniform given its weight, and the weight almost always lies between `t` and `k`. -/
theorem error_hard (hard : Unpredictable (SD (2 * k) k t) (5 * ((2 * k) ^ 5 + T)) ε) (pos : 0 < k) (sparse : 4 * t ≤ k) :
    Unpredictable (syndromeDecoding k (bernoulliBits (Fin (2 * k)) (t / k))) T ((2 * k + 1) * ε + 2 * exp (-(t / 4))) := by
  intro find small
  have k0 : (0 : ℝ) < k := by exact_mod_cast pos
  have t0 : (0 : ℝ) ≤ t := t.cast_nonneg
  have p0 : (0 : ℝ) ≤ t / k := by positivity
  have p1 : (t / k : ℝ) ≤ 1 := (div_le_one k0).2 (by exact_mod_cast (by omega : t ≤ k))
  have ε0 : 0 ≤ ε := (Law.pr_nonneg ..).trans (hard _ (IsProj.const 0).hasCirc)
  have atypical : ((binomial (2 * k) (t / k)).pr fun w => (w : ℝ) ≤ 2 * t / 2 ∨ 2 * (2 * t) ≤ (w : ℝ)) ≤ 2 * exp (-(t / 4)) := by
    have weight := subPoisson_binomial p0 p1 (2 * k)
    rw [show ((2 * k : ℕ) * (t / k) : ℝ) = 2 * t by push_cast; field_simp] at weight
    rw [two_mul (exp _)]
    exact (Law.pr_or_le ..).trans (add_le_add ((weight.half le_rfl (by positivity)).trans (exp_le_exp.2 (by linarith)))
      ((weight.twice le_rfl (by positivity)).trans (exp_le_exp.2 (by linarith))))
  rw [← binomial_bind_fixedWeight p0 p1]
  calc _ = (binomial (2 * k) (t / k)).ex fun w => (SD (2 * k) k w).pr fun p => find p.1 = p.2 :=
        Law.ex_comm (unif (Words k k)) (binomial (2 * k) (t / k)) _
    _ ≤ _ := by
        refine (Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one ..) fun w typical => ?_).trans
          (add_le_add le_rfl atypical)
        rw [not_or, not_le, not_le] at typical
        have lower : t < w := by exact_mod_cast (by linarith [typical.1] : (t : ℝ) < w)
        have upper : w < 2 * (2 * t) := by exact_mod_cast typical.2
        exact_mod_cast hard_with_more_errors hard lower.le (by omega) (by omega) find small

end AlekhnovichSize.UsualKey
