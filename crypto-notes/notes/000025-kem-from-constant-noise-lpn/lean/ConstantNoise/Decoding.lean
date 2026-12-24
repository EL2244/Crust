import ConstantNoise.Background.Powers
import ConstantNoise.Decoding.Solver
import ConstantNoise.Experiments
import ConstantNoise.Programming.Solvers
import Shared.Complexity.Circuit.Bool

/-!
# The reduction from syndrome decoding

The sets of the scheme have 27 rows, but the solver finds 29. It guesses two of them, and it can test a guess on the
experiment: a right guess leaves the syndrome of 27 rows, and a wrong one leaves a uniform vector.

* `Hybrids`: the syndromes of the key are replaced by uniform rows, one at a time.
* `Guessing`: the rows of Σ that a hybrid makes uniform hold J guesses for one hidden row at once.
* `Merging`: for the other hidden row, 321 rows are made equal. This uses up 320 columns.
* `Variance`: another 168 columns let all runs be derived from a single instance.
* `Partitions`, `Step`: how often a guess is right, and the choice of a hybrid whose gap pays for the guessing.
* `FirstPhase`: the search for a right guess, and the reading of the cells in which the other 27 rows lie.
* `Stern`, `Lightest`, `SecondPhase`: information-set decoding within these cells.
* `TossProgram`, `Solver`: the first phase as a program, and its cost.

The solver differs from the paper's in details. Its search has a fixed length and ends in a single attempt. It finds
the merging map from all the columns, so that no partition is degenerate, and shares that work among 128 tosses. Its
second phase goes through a fixed list of iterations, and looks the patterns up in long tables in its text.
-/

noncomputable section
namespace ConstantNoise
open Finset Decoding

namespace Decoding
variable {n k L e g J m N T : ℕ} {E : (Fin (n + L) → Str k) → Law Bool}

/-- Keep each head only with probability `keep`. The solver stores its heads, so it does not want too many. -/
def thinned {X : Type} (E : X → Law Bool) (keep : ℝ) (x : X) : Law Bool := (E x).bind fun heads => (coin keep).map (heads && ·)

theorem pr_hybrid_thinned {keep : ℝ} (lo : 0 ≤ keep) (hi : keep ≤ 1) (w J : ℕ) :
    (hybrid w (thinned E keep) J).pr (· = true) = (hybrid w E J).pr (· = true) * keep := by
  show ((hybrid w E J).ex fun heads => (coin keep).pr fun kept => (heads && kept) = true) = _
  simp [ex_toss, pr_coin lo hi]

theorem procedure_thinned {c : Cost} (h : Procedure E c) (keep : ℝ) : Procedure (thinned E keep) (c + .ofTime 2001) := by
  let X := ((Fin (n + L) → Str k) × Bool) × Bool
  have both := (wires fun p : X => p.1.2).boolOp and (wires fun p : X => p.2)
  exact h.bind (((Samples.coin keep).map both.computes).mono (u := 2001) le_rfl)

/-- **The probability of success.** With ideal coins the result of the first phase is independent of the matrix, so the
second phase nearly always completes it. The real coins change little. -/
theorem phases_succeed {d blocks reads cap : ℕ} (roles : Role g J m ≃ Fin N) (cell : Fin m → Fin d) (rule : SearchRule)
    (he : e = 168) (few : reads + blocks * 128 ≤ 8 * 10 ^ 11 * 2 ^ 105) (x : Str N)
    (finish : Instance N (k + e + g) × (Role g J m → Fin N) × (Fin cap → Equation d) → Str N)
    (located : 0.501 ≤ (firstPhase roles cell rule blocks reads cap fun c =>
      idealCoin 27 E (mergedSet fun s => x (c.1 s)) c.2.1 c.2.2).pr fun result => Located cell x result.1 result.2)
    (finishes : ∀ ρ heads, Located cell x ρ heads →
      ((unif _).pr fun H => finish ((H, combine x H), ρ, heads) ≠ x) ≤ 0.00001) :
    0.5004 ≤ (unif (Fin N → Str (k + e + g))).ex fun H =>
      (firstPhase roles cell rule blocks reads cap (realCoin E (H, combine x H))).pr
        fun result => finish ((H, combine x H), result) = x := by
  have ideal := mul_le_pr_bind located (b := 0.99999) (f := fun result => law fun H => finish ((H, combine x H), result))
    (success := (· = x)) (by norm_num) fun result h => by
      have := finishes _ _ h
      rw [Law.pr_not] at this
      rw [pr_law]
      linarith only [this]
  have independent {α : Type} (μ : Law α) (f : (Fin N → Str (k + e + g)) → α → Str N) :
      (μ.bind fun a => law fun H => f H a).pr (· = x) = (unif _).ex fun H => μ.pr (f H · = x) := Law.ex_comm _ _ _
  rw [independent _ fun H result => finish ((H, combine x H), result)] at ideal
  have real := real_near_ideal E roles cell rule he few x fun H result => finish ((H, combine x H), result) = x
  linarith only [ideal, real]

/-- **The solver**, for a step from hybrid `J` to the next whose gap is affordable. -/
theorem solvable_of_step {d s z cap : ℕ} (dim : Dimensions n k L e g (J + 1) m N) (hd : d = 332) (hs : s = 24) (hz : z = 172)
    (hcap : cap = 126 * 10 ^ 9) (hE : Procedure E ⟨T, 2 ^ 170 + 2 ^ 80, 2 ^ 111, 2 ^ 143⟩) {α p p' cost : ℝ}
    (α0 : 1 / 2 ^ 105 ≤ α) (α1 : α ≤ 1) (step : Affordable (J + 1) α p p')
    (low : (hybrid 27 E (J + 1)).pr (· = true) ≤ p) (high : (hybrid 27 E J).pr (· = true) = p') (short : T ≤ 2 ^ 160 * α)
    (budget : (8 * 10 ^ 11 / α + 129) * (T + 2 * 10 ^ 11) + 95 * 10 ^ 52 ≤ cost) :
    SDSolvable N (k + e + g) 29 cost (2 ^ 144) := by
  obtain ⟨hn, hk, hL, he, hg, hN, hJ, rows⟩ := id dim
  obtain ⟨p0, gap, rule, blocks, reads, finds, enough, heads, runs⟩ := step
  have αpos : 0 < α := lt_of_lt_of_le (by positivity) α0
  have fewRuns : ((reads + blocks * 128 : ℕ) : ℝ) ≤ 8 * 10 ^ 11 * 2 ^ 105 := by
    linarith only [(mul_le_mul_of_nonneg_left α0 (Nat.cast_nonneg _)).trans runs]
  have few : reads + blocks * 128 ≤ 8 * 10 ^ 11 * 2 ^ 105 := mod_cast fewRuns
  have : NeZero m := ⟨by omega⟩
  have roles : Role g (J + 1) m ≃ Fin N := Fintype.equivOfCardEq (by simp; omega)
  obtain ⟨place⟩ : Nonempty (Fin m ↪ Fin d × Fin s × Fin z) :=
    Function.Embedding.nonempty_of_card_le (by simp [hd, hs, hz]; omega)
  obtain ⟨finish, finishing, finishes⟩ := exists_secondPhase (M := k + e + g) place hN (by omega) hg hJ hd hs hz hcap
  have solver := (procedure_firstPhase E roles (fun i => (place i).1) rule (blocks := blocks) (reads := reads) (cap := cap)
    dim hE hd (by omega) (by omega)).bind finishing
  refine solver.solvesSD (by rw [hN, hk, he, hg]; norm_num) ?time (le_trans ?cost budget) ?memory ?success
  case time =>
    unfold_costs
    rw [← Nat.cast_le (α := ℝ)]
    have := mul_le_mul_of_nonneg_left short (Nat.cast_nonneg (α := ℝ) (reads + blocks * 128))
    push_cast at this runs fewRuns ⊢
    linarith only [this, runs, fewRuns, short, α1]
  case cost =>
    unfold_costs
    have := mul_le_mul_of_nonneg_right ((le_div_iff₀ αpos).2 runs) (show (0 : ℝ) ≤ T + 2 * 10 ^ 11 by positivity)
    push_cast at this ⊢
    linarith only [this]
  case memory =>
    unfold_costs
    norm_num
  case success =>
    -- Fix the hidden set. Then the matrix is the only randomness in the instance.
    rw [Law.ex_comm]
    refine Law.const_le_ex_support _ fun x mem => ?_
    have weight : #x = 29 := card_of_mem_uniformSet (by omega) mem
    have located := firstPhase_succeeds E roles place hg hN hd (by simp [hs, hz]) (by omega) (by omega) (by omega) weight p0
      gap low high (cap := cap) finds enough (by rw [hcap]; push_cast; linarith only [heads])
    have success := phases_succeed roles _ rule he few (indicator x) finish located fun ρ heads =>
      finishes _ ρ heads (by simpa [hammingNorm, indicator_apply] using weight)
    refine le_trans (by norm_num) (success.trans (Law.ex_mono _ fun H => ?_))
    rw [indicator_combine]
    exact Law.pr_mono _ fun result right i => by rw [syndrome, right]; simp [indicator_apply]

end Decoding

open Parameters in
/-- **The reduction from SD.** -/
theorem keys_stay_rare : KeysStayRare := by
  intro U U1 U2 hard T E experiment α α0 α1 cheap uniform
  by_contra! honest
  have αpos : 0 < α := lt_of_lt_of_le (by positivity) α0
  obtain ⟨J, hJ, p, p', low, high, step⟩ := exists_affordable_step (fun J => (hybrid 27 E J).pr (· = true)) α0 α1
    (by rw [← w_eq, hybrid_zero E w_le_n]; exact honest) (by rw [← L_eq, hybrid_last]; exact uniform)
  -- Discard heads until the higher of the two probabilities is exactly p'.
  have positive := (step.1.trans_lt step.2.1).trans high
  have keep0 := div_nonneg (step.1.trans step.2.1.le) positive.le
  have keep1 := (div_le_one positive).2 high.le
  have dim : Dimensions n k L 168 320 (J + 1) (1367678 - J) 1368000 := ⟨n_eq, k_eq, L_eq, rfl, rfl, rfl, hJ, by omega⟩
  replace U1 : (1 : ℝ) ≤ U := mod_cast U1
  replace U2 : (U : ℝ) ≤ 2 ^ 7 := mod_cast U2
  have short := mul_le_mul_of_nonneg_right U2 αpos.le
  rw [show 4520 = k + 168 + 320 by rw [k_eq]] at hard
  refine hard (solvable_of_step (T := T + 2001) dim rfl rfl rfl rfl
    ((procedure_thinned experiment (p' / (hybrid 27 E J).pr (· = true))).mono (by unfold_costs; omega)) α0 α1 step ?_ ?_
    (by push_cast; linarith only [cheap, short, αpos]) ?_)
  · rw [pr_hybrid_thinned keep0 keep1]
    exact (mul_le_of_le_one_right (Law.pr_nonneg _ _) keep1).trans low
  · rw [pr_hybrid_thinned keep0 keep1, mul_div_cancel₀ _ positive.ne']
  -- The runs take nine tenths of the assumed cost, whatever α is.
  have assumed : (1.624 * 2 ^ 182 : ℝ) ≤ 2 ^ (182.7 : ℝ) := le_two_rpow 1827
  calc _ ≤ (8 * 10 ^ 11 / α + 129) * (U * 2 ^ 143 * α) + 95 * 10 ^ 52 := by
        gcongr _ * ?_ + _
        push_cast
        linarith only [cheap]
    _ = (8 * 10 ^ 11 + 129 * α) * (U * 2 ^ 143) + 95 * 10 ^ 52 := by field_simp
    _ ≤ U * (1.624 * 2 ^ 182) := by linarith only [U1, short, α1]
    _ ≤ _ := by gcongr

end ConstantNoise
