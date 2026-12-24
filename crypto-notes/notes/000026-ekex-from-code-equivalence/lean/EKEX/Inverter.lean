import EKEX.Inverter.Affordable
import EKEX.Inverter.Pass
import EKEX.Inverter.Guess

/-! # A steady distinguisher solves code equivalence

The inverter guesses the images of the marked coordinates and moves them back. The distinguisher then gives it a coin for each
candidate image of the next coordinate (`Coin`), and few candidates are bad for that coin (`BadPairs`, `Affordable`). A pass finds all
images in turn (`Pass`). Amplitude amplification brings the number of guesses down to its square root (`Guess`). -/

noncomputable section
namespace EKEX.Inverter
open Geometry Masks
variable {p : ℕ} [Modulus p] {G : GateSet}

/-- The number of coins in a pass with `b` scans and `t` searches among `n` coordinates, at the amplitude `a`. -/
def passCost (n b t : ℕ) (a : ℝ) : ℝ := b * (n * (8.08 / a + 4.1)) + (searchCost t / a + 9 * t + 1)

/-- **The inverter.** If code equivalence is hard, no distinguisher of `T` gates with `u` marked coordinates has a steady gap `y`.
The hypotheses `hard` and `amplifies` aside, all are inequalities between numbers, which `Numbers/Inverters.lean` checks for each use. -/
theorem refutes {N H P u d k b t : ℕ} {T β y r ξ ς w M ψ : ℝ} (hard : PCE G p (N + 1) H P)
    (sizes : 1000 ≤ N + 1 ∧ N + 1 ≤ 2 ^ 14 ∧ 305 ≤ H ∧ 2 * H ≤ N + 1 ∧ 200 ≤ P ∧ P ≤ 890)
    (counts : 8 ≤ u ∧ u + b ≤ N ∧ 27 * t ≤ 10000 ∧ N + 128 ≤ u + 16 * t)
    (large : 2 ^ 135 ≤ T) (small : T ≤ 2 ^ 200) (audible : 1 / 2 ^ 90 ≤ y) (le_two : y ≤ 2)
    -- bad candidates become rarer by the factor r
    (decays : Decays p (N - 7) H d k 150) (rate : 1 - 0.99997 * (d : ℝ) / (N - 7 : ℕ) ≤ r) (r0 : 0 < r) (r1 : r < 1) (β0 : 0 ≤ β)
    (ξ0 : 0 < ξ) (early : (N + 1) * (β * r ^ b + 1 / 2 ^ 60) ≤ ς * ξ * r ^ b)
    -- the chance of a pass, and its amplification
    (chance : w ≤ (∏ i ∈ Finset.range b, (1 - (N + 1) / 2 ^ 21) / (1 + ξ * r ^ i)) * 0.993)
    (amplifies : Amplifies G w ((N + 1).descFactorial u) M ψ) (ψ0 : 0 ≤ ψ)
    (fits : M * (passCost (N + 1) b (27 * t) (0.4999 * y) * (2.002 * T)) ≤ 0.998 * 2 ^ P)
    (enough : 0.5001 ≤ ψ * (0.9999 - ς - (N + 1) * β * r ^ b / (1 - r))) :
    (observers G).Refutes p T (N + 1) H u β y := by
  classical
  intro I _ A f o o' hI hA dist ho ho' ne g scale z steady
  obtain ⟨e, rfl⟩ := exists_numbering hI hA (by omega)
  have y0 : 0 < y := lt_of_lt_of_le (by positivity) audible
  have short : (N : ℝ) + 1 ≤ 2 ^ 14 := by exact_mod_cast sizes.2.1
  -- a coin, for which nearly every code has few bad candidates
  obtain ⟨coin, tosses, works⟩ := exists_coin_for e dist sizes.2.1 large small audible le_two
  have often := pr_not_affordable (Bad := fun Y m => BadFor e f y Y (u + m))
    (ex_bad_le dist steady ho ho' ne (by omega) decays rate r0 β0) short r0 r1 β0 ξ0 early
  -- a pass, which succeeds on those codes after a right guess
  obtain ⟨pass, runs, wins⟩ := exists_pass (a := 0.4999 * y) u (BadFor e f y) tosses
    ⟨sizes.2.1, by linarith only [large], by linarith only [small], by linarith only [audible], by linarith only [le_two]⟩
    (by omega) counts.2.2.1 counts.2.2.2 b
  have succeeds : Mostly fun O => ∀ Y π s, Affordable b ξ r (fun m => BadFor e f y Y (u + m)) → At Y π u s → w ≤ (pass O s).pr (At Y π N) :=
    works.mono fun O works Y π s affordable start => by
      refine chance.trans (le_trans (mul_le_mul_of_nonneg_right ?_ (by norm_num)) (wins O works Y π u s le_rfl counts.2.1 start
        fun j le i bad => affordable.late ⟨j - (u + b), by have := bad.1; omega, i, by rwa [show u + (b + (j - (u + b))) = j by omega]⟩))
      rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
      exact div_le_div_of_nonneg_left (Finset.prod_nonneg fun _ _ => by linarith only [short])
        (Finset.prod_pos fun _ _ => add_pos_of_pos_of_nonneg one_pos (num_nonneg _)) affordable.early
  -- a solver
  have one : 1 ≤ passCost (N + 1) b (27 * t) (0.4999 * y) := by
    rw [passCost, ← add_assoc, le_add_iff_nonneg_left, searchCost]; positivity
  exact not_PCE_of_pass (u := ⟨u, by omega⟩) (runs.mono (le_of_eq (by rw [passCost, Nat.cast_succ N]))) succeeds often amplifies sizes
    (by nlinarith only [one, large]) fits ψ0 (by linarith only [enough]) hard

end EKEX.Inverter
