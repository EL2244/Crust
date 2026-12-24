import EKEM.FourCodes.Rates
import EKEM.FourCodes.Extension
import EKEM.FourCodes.Finish
import EKEM.Costs.Search

/-! # From four codes to the mask (Section 12)

A test that sometimes accepts the four codes with their real pads, and almost never with unrelated pads, finds the mask.
The solver extends both codes to self-dual ones (`exists_extend`). It runs the test on codes made from these and a
guess, and the rate of acceptance tells a right guess from a wrong one (`exists_rates`, `exists_gap`). A sequential
search finds the images of `r` positions (`Search.succeeds`), and linear algebra gives the rest (`exists_finish`). -/

noncomputable section
namespace EKEM
open Complexity Problem Search Finish
set_option synthInstance.maxSize 2048

variable {B : Square → Law Bool} {δ : ℝ} {c : Computer} {t : ℕ}

/-- Run the test on the experiment for the gap `l`. -/
def trial (B : Square → Law Bool) (l : Fin 6) (x : (Submodule F Long × Submodule F Long) × Guess) : Law Bool :=
  (unif ExperimentCoins).bind fun coins => B (experiment (side l) (addsEntry l) x.2 coins x.1.1 x.1.2)

/-- The search for the images of the first `r` positions, given the two extended codes. -/
def findImages (B : Square → Law Bool) (δ : ℝ) (l : Fin 6) (T : RatioTest) (Z : Submodule F Long × Submodule F Long) :
    Law (Fin (r + 1) → Image) :=
  search T fun i g => batch (batchSize δ) (trial B l (Z, position i, g))

/-- Steps 1 to 3. For one of the six gaps, and whatever the mask, the search succeeds more than half of the time. -/
theorem finds_images (pos : 0 < δ) (small : δ ≤ 1 / 2 ^ 10) (large : 1 / 2 ^ 181 ≤ δ ^ 2)
    (often : δ ^ 2 ≤ ((hybrid 0).bind B).mass true) (rarely : ((hybrid 2).bind B).mass true ≤ δ ^ 2 / 2 ^ 20)
    {extend : Code (n + 1 + ℓ) → Submodule F Long}
      (extends' : ∀ Y : Code _, Y ≤ Y.dual → Y.dim = k → IsExtension Y (extend Y)) :
    ∃ l T, T.M ≤ 2 ^ 22 ∧ ∀ μ : Mask (n + 1), 0.503 ≤ (randomCode (n + 1 + ℓ) k).ex fun Y =>
      (findImages B δ l T (extend Y, extend (image μ.applyFirst Y))).pr
        fun found => ∀ i < .last r, (found i).1 = μ.perm (position i) := by
  classical
  obtain ⟨u, w, hu, hw, close⟩ := exists_rates (fun X => (B X).mass true) (fun _ => Law.mass_nonneg _ _)
    fun _ => Law.mass_le_one _ _
  let p (l : Fin 3) := (hybrid l).ex fun X => (B X).mass true
  obtain ⟨l, above, below⟩ := exists_gap (p := p) often rarely u w
  obtain ⟨T, hT⟩ := six_tests l
  refine ⟨l, T, by split_ifs at hT <;> exact hT.1, fun μ => ?_⟩
  have nonneg (guess) : 0 ≤ rate p u w (side l) (addsEntry l) μ guess := by
    unfold rate; split_ifs
    exacts [Law.ex_nonneg _ _ fun _ => Law.mass_nonneg _ _, hu _, hu _, hw _]
  -- An instance is exceptional if at some guess its probability of acceptance is not near the rate.
  let Exceptional (Y) := ∃ x : Fin (r + 1) × Image, ¬ Near δ
    ((trial B l ((extend Y, extend (image μ.applyFirst Y)), position x.1, x.2)).mass true)
    (rate p u w (side l) (addsEntry l) μ (position x.1, x.2))
  have rare : (randomCode (n + 1 + ℓ) k).pr Exceptional ≤ 0.067 :=
    (Law.pr_exists_le_card_mul_const _ fun x => pr_not_near large (nonneg _)
      (by rw [← pow_mul]; gcongr <;> norm_num) (close extend extends' _ _ μ (position x.1, x.2))).trans
      (by simp only [Fintype.card_prod, Fintype.card_fin]; norm_num [r_def, n_eq])
  refine le_trans ?_ (Law.ex_mono _ (φ := fun Y => if Exceptional Y then 0 else 0.57) fun Y => ?_)
  · rw [Law.ex_ite]; linarith
  split_ifs with typical
  · exact Law.pr_nonneg _ _
  have near (i g) := not_not.1 (not_exists.1 typical (i, g))
  have target (i) := rate_target (p := p) (u := u) (w := w) l μ (position i)
  split_ifs at hT target with low
  · exact succeeds hT _ _ (fun i g h => (near i g).high pos small (nonneg _) (by rwa [rate_wrong l h, ite_eq_left low]))
      fun i => (near i _).low pos small (nonneg _) ((target i).trans_le below)
  · exact succeeds hT _ _ (fun i g h => (near i g).low pos small (nonneg _) (by rwa [rate_wrong l h, ite_eq_right low]))
      fun i => (near i _).high pos small (nonneg _) (above.trans (target i).ge)

theorem feasible_findImages (hB : Feasible c B t) (many : 1024 ≤ batchSize δ) (l : Fin 6) {T : RatioTest}
    (short : T.M ≤ 2 ^ 22) : Feasible c (findImages B δ l T) (2 ^ 38 + rounds * (batchSize δ * (t + 2 ^ 57))) := by
  have one : Feasible c (trial B l) (t + (2 ^ 56 + 2 ^ 40)) :=
    (Feasible.advice _ fun coins _ => hB.after (straight_experiment _ _ coins)).mono
      (by add_up [len_position, ℓ_def])
  have input := Straight.free fun x : (Submodule F Long × Submodule F Long) × Fin (r + 1) × Image => x
  have round := (feasible_batch one (by add_up [len_position, ℓ_def]) (batchSize δ)).after
    ((input.then_free (·.1)).pair
      (((input.then_free (·.2.1)).small position (by add_up [len_index])).pair (input.then_free (·.2.2))))
  refine (feasible_search round (by add_up [ℓ_def]) short).mono (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)
  add_up [len_position, len_index, ℓ_def, Nat.mul_add (batchSize δ)]

/-- **Proposition 12.1.** Under the assumption, a test that almost never accepts `Hyb₂` rarely accepts `Hyb₀`. -/
theorem rarely_accepts {P : ℕ} (hard : Assumption c P) (hP : P ≤ 1000) (hB : Feasible c B t) (pos : 0 < δ)
    (small : δ ≤ 1 / 2 ^ 10) (large : 1 / 2 ^ 181 ≤ δ ^ 2) (rarely : ((hybrid 2).bind B).mass true ≤ δ ^ 2 / 2 ^ 20)
    (fast : 68 * 3076 * 12629 * (t + 2 ^ 58) ≤ 2 ^ P * δ ^ 2) : ((hybrid 0).bind B).mass true < δ ^ 2 := by
  classical
  by_contra! often
  obtain ⟨extend, extendCost, extends'⟩ := exists_extend
  obtain ⟨l, T, short, finds⟩ := finds_images pos small large often rarely extends'
  obtain ⟨finish, finishCost, finishes⟩ := exists_finish
  obtain ⟨few, -, many⟩ := batchSize_bounds pos small
  have total : rounds * (batchSize δ * (t + 2 ^ 58)) ≤ 2 ^ P := by
    suffices (rounds * (batchSize δ * (t + 2 ^ 58)) : ℝ) ≤ 2 ^ P by exact_mod_cast this
    rw [rounds_def]; push_cast
    linarith [mul_le_mul_of_nonneg_left fast (batchSize δ).cast_nonneg,
      mul_le_mul_of_nonneg_left few (show (0 : ℝ) ≤ 2 ^ P by positivity)]
  simp only [rounds_def, Nat.mul_add (batchSize δ)] at total
  have solve := ((feasible_findImages hB many l short).after
    ((extendCost.comp (.free fun Y : Code N × Code N => Y.1)).pair
      (extendCost.comp (.free Prod.snd)))).before finishCost
  have width := len_fin_le (show N ≤ 2 ^ 14 by rw [N_eq]; omega)
  obtain ⟨A, runs, fits, within, succeeds⟩ := solve.solver (k := k) (by add_up [ℓ_def]) (by add_up [ℓ_def, k_def])
    (P := P) (by add_up [rounds_def, Nat.mul_add (batchSize δ), len_position, N_eq, ℓ_def, r_def]) (by omega)
  rw [show solves A (n + 1) ℓ k = solves A 12629 3293 6361 by rw [n_eq, ℓ_def, k_def]] at succeeds
  refine (hard A runs fits within).not_ge (le_trans (Law.const_le_ex _ fun μ => ?_) succeeds)
  have both := sub_le_sub (finds μ) pr_not_generic
  rw [Law.pr_eq, ← Law.ex_sub] at both
  refine le_trans (by norm_num) (both.trans (Law.ex_mono _ fun Y => ?_))
  split_ifs with generic
  · exact (sub_zero _).trans_le (Law.pr_mono _ fun found => finishes Y μ found generic)
  · exact (sub_nonpos.2 (Law.pr_le_one _ _)).trans (Law.mass_nonneg _ _)

end EKEM
