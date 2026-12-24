import OilAndVinegar.SearchToDecision.Hybrids
import OilAndVinegar.SearchToDecision.Refresh
import Shared.Probability.Concentration.Hoeffding

/-!
# Finding one entry of the key (Sections 4 and 6.2)

Suppose that `A₁` is zero outside the row `i` in which the distinguisher tells correct from random. A random vector
added to row `a` of `Γ₁` ought to change row `i` of the output by `A₁(i, a)` times that vector. We apply this change
with a guess `h` in place of `A₁(i, a)`. Row `i` stays correct after a right guess and becomes uniform after a wrong
one, so the distinguisher accepts the right guess more often.

We take the guess that is accepted most often. The paper compares each count with a threshold, which it gives as advice.
-/

noncomputable section
namespace OilAndVinegar.Search
open Complexity Finset Matrix

-- Samples and coins are long tuples of matrices, so their instances are large.
set_option synthInstance.maxSize 2000

variable {F : Type} [Field F] {n v t k m : ℕ} (σ : F) (i : Fin t) (a : Fin n)

/-! ## One call of the distinguisher -/

/-- The input that is zero, except that row `a` of `Γ₁` is row `i` of `R`. The paper's index `w = 1` is `true`. -/
def bump (R : Matrix (Fin t) (Fin t) F) : Input F (Fin n) (Fin t) :=
  (0, fun w => of fun row l => if w = true ∧ row = a then R i l else 0, 0)

/-- The weights that are 0 before row `i`, `h` at it and 1 after it. -/
def guessWeights (h : F) : Fin t → F := fun row => if row < i then 0 else if row = i then h else 1

/-- Disturb each input, change row `i` of its output as the guess predicts, and mask the later rows. -/
def applyGuess (h : F) (R : Masks F t k) (samples : Samples F n t k) : Samples F n t k :=
  fun u => ((samples u).1 + bump i a (R u), (samples u).2 + diagonal (guessWeights i h) * R u)

/-- The coins for one call. -/
abbrev CallCoins (F : Type) (n v t k : ℕ) : Type := Masks F t k × RefreshCoins F n v t k

/-- What the distinguisher is given in one call. -/
def call (h : F) (samples : Samples F n t k) : CallCoins F n v t k → Samples F (n + v) t k
  | (R, coins) => refresh σ (applyGuess i a h R samples) coins

/-- Column `a` of `A₁` has `entry` in row `i` and is zero elsewhere. -/
def Isolates (κ : Key F (Fin n) (Fin t)) (entry : F) : Prop := ∀ row, κ.1 true row a = if row = i then entry else 0

variable {i a} {κ : Key F (Fin n) (Fin t)} {entry : F}

/-- After a guess, row `i` of each output is off by the error of the guess times a uniform row. -/
theorem applyGuess_labeled (isolates : Isolates i a κ entry) (h : F) (R : Masks F t k) (d : Inputs F n t k) :
    applyGuess i a h R (labeled σ κ d) =
      mask (guessWeights i (h - entry)) R (labeled σ κ (d + fun u => bump i a (R u))) := by
  have response (R : Matrix (Fin t) (Fin t) F) (row l : Fin t) :
      Φ σ κ (bump i a R) row l = if row = i then entry * R i l else 0 := by
    simp [Φ, bump, Matrix.mul_apply, isolates row]
  refine funext fun u => Prod.ext rfl ?_
  ext row l
  simp only [applyGuess, mask, labeled, Pi.add_apply, Φ_add, Matrix.add_apply, diagonal_mul, response, guessWeights]
  rcases eq_or_ne row i with rfl | other
  · simp only [lt_irrefl, ite_false, ite_true]
    ring
  · simp [other]

/-- Refreshing passes an error in the outputs on unchanged. -/
theorem refresh_mask (weights : Fin t → F) (R : Masks F t k) (samples : Samples F n t k)
    (coins : RefreshCoins F n v t k) :
    refresh σ (mask weights R samples) coins = mask weights R (refresh σ samples coins) := by
  funext u
  simp only [refresh, mask, add_right_comm]

variable [Fintype F]

open Classical in
/-- The hybrid that a call imitates: row `i` is correct if the guess is right, and uniform if it is wrong. -/
theorem masked_guessWeights (s : ℕ) (h : F) :
    masked σ s t k (guessWeights i (h - entry)) = hybrid σ s t k (if h = entry then i + 1 else i) := by
  refine masked_congr σ fun row => ?_
  simp only [guessWeights, Fin.lt_def, Fin.ext_iff]
  split_ifs <;> simp_all [sub_eq_zero] <;> omega

/-- **For almost all lists of inputs, a call is accepted about as often as the hybrid that it imitates.** -/
theorem pr_call_deviates_le (isolates : Isolates i a κ entry) (h : F) (accepts : Samples F (n + v) t k → Prop) {η : ℝ}
    (positive : 0 < η) :
    ((unif (Inputs F n t k)).pr fun d => η ≤ |(law (call σ i a h (labeled σ κ d))).pr accepts -
        (masked σ (n + v) t k (guessWeights i (h - entry))).pr accepts|) ≤
      (Fintype.card F : ℝ) ^ n / Fintype.card F ^ v / η ^ 2 := by
  -- For fixed masks, the call is a test of refreshed samples.
  let test (R : Masks F t k) (samples : Samples F (n + v) t k) := accepts (mask (guessWeights i (h - entry)) R samples)
  let deviation (R : Masks F t k) (d : Inputs F n t k) : ℝ :=
    (law (refresh σ (labeled σ κ d))).pr (test R) - (decisionProblem σ (n + v) t k).pr (test R)
  let mean (d : Inputs F n t k) : ℝ := (unif (Masks F t k)).ex fun R => deviation R (d + fun u => bump i a (R u))
  have mean_eq (d : Inputs F n t k) : (law (call σ i a h (labeled σ κ d))).pr accepts -
      (masked σ (n + v) t k (guessWeights i (h - entry))).pr accepts = mean d := by
    rw [pr_law, pr_unif_prod]
    simp only [mean, deviation, test, Law.ex_sub, masked, Law.pr_bind, Law.pr_map, pr_law, call,
      applyGuess_labeled σ isolates, refresh_mask]
  -- The disturbed inputs are still uniform, and averaging over the masks does not raise the second moment.
  have variance : (unif _).ex (mean · ^ 2) ≤ (Fintype.card F : ℝ) ^ n / Fintype.card F ^ v := by
    refine (Law.ex_mono _ fun d => Law.ex_sq_le ..).trans ?_
    rw [Law.ex_comm]
    exact Law.ex_le_const _ fun R => (ex_unif_add _ (deviation R · ^ 2)).trans_le (variance_refresh_le σ κ (test R))
  -- Chebyshev's inequality.
  simp only [mean_eq]
  calc _ ≤ (unif _).pr (η ^ 2 ≤ mean · ^ 2) :=
        Law.pr_mono _ fun d far => sq_le_sq.2 (by rwa [abs_of_pos positive])
    _ ≤ (unif _).ex (mean · ^ 2) / η ^ 2 := Law.pr_ge_le _ (fun _ => sq_nonneg _) (by positivity)
    _ ≤ _ := by gcongr

/-! ## Many calls -/

open Classical in
/-- The guess that has more votes than every other, or 0 if there is a tie. -/
def winner (votes : F → ℕ) : F := ∑ h, if ∀ h', h' ≠ h → votes h' < votes h then h else 0

theorem winner_eq {votes : F → ℕ} (most : ∀ h, h ≠ entry → votes h < votes entry) : winner votes = entry := by
  rw [winner, Fintype.sum_eq_single entry, ite_eq_left most]
  exact fun h other => ite_eq_right fun also => (most h other).not_gt (also entry other.symm)

variable (D : Samples F (n + v) t k → F2)

variable (i a) in
/-- The number of calls, out of `m`, in which the distinguisher accepts the guess. -/
def votes (samples : Samples F n t k) (coins : Fin m → CallCoins F n v t k) (h : F) : ℕ :=
  #{j | D (call σ i a h samples (coins j)) = 1}

variable (F n v m) in
/-- A bound on the probability that the votes for one guess mislead: either the list of inputs is exceptional, or the
`m` calls are. -/
def voteError (η : ℝ) : ℝ :=
  (Fintype.card F : ℝ) ^ n / Fintype.card F ^ v / η ^ 2 + 2 * Real.exp (-(2 * m * η ^ 2))

/-- The share of accepting calls is almost always within `2 η` of the probability that the hybrid is accepted. -/
theorem pr_votes_deviate_le (isolates : Isolates i a κ entry) (h : F) {η : ℝ} (positive : 0 < η) :
    ((unif (Inputs F n t k × (Fin m → CallCoins F n v t k))).pr fun (d, coins) =>
      2 * η ≤ |votes σ i a D (labeled σ κ d) coins h / m -
        (masked σ (n + v) t k (guessWeights i (h - entry))).pr (D · = 1)|) ≤ voteError F n v m η := by
  rw [pr_unif_prod, voteError, add_comm _ (2 * Real.exp _)]
  refine (Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one ..) fun d typical => ?_).trans
    (add_le_add le_rfl (pr_call_deviates_le σ isolates h (D · = 1) positive))
  -- For a typical list `d`, the share would have to be `η` away from its mean.
  have triangle {share mean p : ℝ} (far : 2 * η ≤ |share - p|) (near : ¬η ≤ |mean - p|) : η ≤ |share - mean| := by
    linarith [abs_sub_le share mean p, not_le.1 near]
  have hoeffding :=
    hoeffding_unif_frequency (Fin m) (fun coins => D (call σ i a h (labeled σ κ d) coins) = 1) positive.le
  rw [Fintype.card_fin] at hoeffding
  exact hoeffding.trans' (Law.pr_mono _ fun coins far => triangle far typical)

/-- **The right guess almost always wins,** if the distinguisher prefers a correct row `i` to a random one by `4 η`. -/
theorem pr_winner_ne_le (isolates : Isolates i a κ entry) {η : ℝ} (positive : 0 < η)
    (gap : 4 * η ≤ (hybrid σ (n + v) t k (i + 1)).pr (D · = 1) - (hybrid σ (n + v) t k i).pr (D · = 1)) :
    ((unif (Inputs F n t k × (Fin m → CallCoins F n v t k))).pr fun (d, coins) =>
      winner (votes σ i a D (labeled σ κ d) coins) ≠ entry) ≤ Fintype.card F * voteError F n v m η := by
  -- By the union bound, it is enough that the right guess wins when all the shares are close to their targets.
  refine (Law.pr_mono _ fun (d, coins) loses => ?_).trans
    (Law.pr_exists_le_card_mul_const _ fun h => pr_votes_deviate_le σ D isolates h positive)
  by_contra close
  simp only [masked_guessWeights, not_exists, not_le, abs_lt] at close
  refine loses (winner_eq fun h wrong => ?_)
  have right_guess := (close entry).1
  have wrong_guess := (close h).2
  rw [ite_eq_left rfl] at right_guess
  rw [ite_eq_right wrong] at wrong_guess
  by_contra more_votes
  have larger_share := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).2 (not_lt.1 more_votes)) m.cast_nonneg
  linarith

end OilAndVinegar.Search
