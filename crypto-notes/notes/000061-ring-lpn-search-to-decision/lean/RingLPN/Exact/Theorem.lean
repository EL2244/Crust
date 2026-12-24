import RingLPN.Exact.Convert
import RingLPN.Exact.Distinguisher
import RingLPN.Few.Theorem
import RingLPN.Programs.Samplers

/-!
# Errors of exact weight (Theorem 8.1)

An error of exact weight does not split into independent parts. So we convert both the distinguisher and the samples
to errors of expected weight, and apply Theorem 7.1.
-/

noncomputable section
namespace RingLPN
open Complexity Cryptography Filter OracleProgram

namespace Exact

section RunningTime
variable {α : Type} {e : α → Tree} {Q : α → Type} [∀ a, Coded (Q a)] {O : ∀ a, Q a → Law F2} {n ℓ w v u : α → ℕ}
  [∀ a, NeZero (n a)] {S : ∀ a, Samples (n a) (ℓ a)}

theorem oApprox_squared {D : ∀ a, Distinguisher (n a) (ℓ a)} (hn : PTime e n) (hℓ : PTime e ℓ) (hw : PTime e w)
    (hD : OApprox (ext e fun a => Samples (n a) (ℓ a)) (fun q => D q.1 q.2) fun q => O q.1) (hS : PTime e S) :
    OApprox e (fun a => squared (D a) (w a) (S a)) O := by
  unfold squared conv vote monomialErrors
  ptime

theorem oApprox_convert (hn : PTime e n) (hℓ : PTime e ℓ) (hv : PTime e v) (hu : PTime e u) (hS : PTime e S) :
    OApprox e (fun a => convert (v a) (u a) (S a)) O := by
  unfold convert liftSample lift topUp
  ptime

end RunningTime

/-- There is no advantage without a sample. -/
theorem one_le_of_advantage {n ℓ : ℕ} [NeZero n] {D : Distinguisher n ℓ} {ψ : Law (R n)} (h : 0 < decisionAdvantage D ψ) :
    1 ≤ ℓ := Nat.pos_of_ne_zero fun none => by
  subst none
  rw [decisionAdvantage, Subsingleton.elim (Law.bind ..) (unif (Samples n 0)), advantage, sub_self, abs_zero] at h
  exact h.false

/-- With `o(√n)` errors, converting a constant number of samples seldom goes wrong. -/
theorem solveModΦ_succeeds (c : ℕ) {M : ℕ} (hM : 0 < M) : ∀ᶠ n : Nat.Primes in cofinite,
    ∀ (v u : ℕ) (A : Samples n M → Law (R n)), 2 * v + 200 * M ≤ u → 2 * u * lg n ≤ c * √n →
      Recovers A (expectedWeight n u) (3 / 4) → RecoversModΦ (solveModΦ A v u) (exactWeight n v) (7 / 10) := by
  have large : ∀ᶠ n : ℕ in atTop, 2 < n ∧ 1 ≤ lg n ∧ M * (c / lg n) ^ 2 ≤ 1 / 50 ∧ c * √n ≤ n := by growth
  filter_upwards [large.primes] with n ⟨above, log, rare, sparse⟩ v u A room light solved s
  have collisions : M * ((2 * u) ^ 2 / n : ℝ) ≤ 1 / 50 := by
    refine le_trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ cast_pos).2 ?_) M.cast_nonneg) rare
    exact sq_le_of_le_mul_sqrt (by positivity) (by rwa [div_mul_eq_mul_div, le_div_iff₀ (by linarith)])
  have outliers : M * (4 / u : ℝ) ≤ 1 / 50 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) (by norm_num)]
    exact_mod_cast (by omega : M * 4 * 50 ≤ 1 * u)
  have le : (2 * u : ℝ) ≤ n := (le_mul_of_one_le_right (by positivity) log).trans (light.trans sparse)
  exact le_trans (by linarith)
    (recovers_solveModΦ (n.2.odd_of_ne_two above.ne') (by omega) (by omega) (by exact_mod_cast le) solved s)

end Exact

open Exact in
/-- **Theorem 8.1.** -/
theorem exact_weight : ExactWeight := fun c ℓ => by
  obtain ⟨C, hC, W₀, efficient₀, solves⟩ := few_samples (2 * c + ℓ + 2)
  let M := (4 * (2 * c + ℓ + 2) + 11) * ℓ + 8
  -- top the samples up to the expected weight `2 v + 200 M`, and run `W₀` with the distinguisher of Proposition 8.4
  have implementable : Implementable fun (p : Nat.Primes × ℕ × ℕ) (D : Distinguisher p.1 ℓ) (S : Samples p.1 M) =>
      solveModΦ ((W₀ (p.1, ℓ)).run (squared D p.2.1)) p.2.2 (2 * p.2.2 + 200 * M) S := by
    intro α e Q _ O p D S hp hD hS
    unfold solveModΦ
    ptime [oApprox_convert, oApprox_squared, efficient₀.oApprox]
  obtain ⟨W, efficient, close⟩ := implementable.exists_program (by ptime) (ε := 1 / 30) (by norm_num)
  refine ⟨8 * C, M, by omega, W, efficient, ?_⟩
  have large (M : ℕ) : ∀ᶠ n : ℕ in atTop,
      ℓ ≤ n ∧ 0 < lg n ∧ 2 * lg n ^ 3 ≤ lg n ^ 4 ∧ 800 * M * (C * lg n) ≤ lg n ^ 4 := by growth
  filter_upwards [solves, advantage_squared c ℓ, solveModΦ_succeeds c (M := M) (Nat.succ_pos _), (large M).primes]
    with n solves distinguishes converts ⟨above, log, cube, room⟩ w v D low high fewer noticeable s
  have hn := cast_pos (n := n)
  have one : (1 : ℝ) ≤ C := Nat.one_le_cast.2 hC
  set u := 2 * v + 200 * M with hu
  have fits : 2 * u * (C * lg n) ≤ w := by
    rw [le_div_iff₀ (by positivity)] at fewer
    push_cast [hu] at fewer ⊢
    linarith
  -- Theorem 7.1 applies, with `w / 2` in place of `w`
  have solved : Recovers ((W₀ (n, ℓ)).run (squared D w)) (expectedWeight n u) (3 / 4) := by
    refine solves ℓ (w / 2) u _ (one_le_of_advantage (noticeable.trans_lt' (by positivity))) (by linarith) ?_
      u.cast_nonneg ((le_div_iff₀ (by positivity)).2 (by linarith))
      (le_trans ?_ (distinguishes w D low high noticeable))
    · exact (half_le_self w.cast_nonneg).trans
        (high.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (Real.sqrt_nonneg _)))
    · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_succ' _ (2 * c + ℓ + 1)]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 above) (by positivity)
  have light : 2 * u * lg n ≤ c * √n :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left log.le one) (by positivity)).trans (fits.trans high)
  linarith [converts v u _ le_rfl light solved s,
    (Close.bind (samples M (exactWeight n v) s) fun S => close (n, w, v) D (reduce S)).symm.pr_le (· = s.modΦ)]

end RingLPN
