import Garbling.Blind.Decoupling.Drift
import Garbling.Blind.Decoupling.Learning
import Garbling.Blind.Decoupling.Outcome
import Garbling.Blind.Powers

/-!
# The parameters of a decoupling step

We put in the numbers and add up the errors. Each party has `n ^ 346` hidden seats and `n ^ 330` that may be opened, and
a learning phase has `n ^ 478` probes. A query is frequent if `n ^ 49` continuations make it, and there is room for
`n ^ 150` such queries. No query should be held by more than `n ^ 2` views.
-/

noncomputable section
namespace Garbling.Blind.Decoupling
open Classical Crowd State Setting

/-- Prove an identity between the parameters by writing them all as powers of `n`. -/
local macro "powers" : tactic => `(tactic|
  (simp only [Crowd.size, Setting.d, Setting.ε₁, Setting.ε₂, Setting.ε₄, Setting.ρ, Setting.drift, Setting.inv]
   push_cast
   field_simp <;> ring))

theorem pow_le_two_pow (n k : ℕ) : n ^ k ≤ 2 ^ (n * k) := by
  rw [Nat.pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le k

variable {σ : Setting} (tuned : σ.Tuned) {S : State σ} {i k : ℕ}
include tuned

theorem n_pos : (0 : ℝ) < σ.n := by linarith [tuned.cast_large]

theorem inv_le_one (a : ℕ) : σ.inv a ≤ 1 := (tuned.inv_le a 0).trans (by simp [Setting.inv])

/-- The sizes of the crowd. -/
abbrev seating : Seating where
  d := σ.d
  G := σ.n ^ 346
  M := σ.n ^ 330
  N := σ.n ^ 478
  threshold := σ.ε₁
  watched_pos := ⟨tuned.d_pos.ne'⟩
  hidden_pos := ⟨(tuned.pow_pos _).ne'⟩
  opened_pos := ⟨(tuned.pow_pos _).ne'⟩
  threshold_pos := tuned.inv_pos _

/-! ## The learning -/

theorem sparse (ready : S.Ready i k σ.ε₄) : (S.crowd (seating tuned)).Sparse S.board.Carries σ.ε₄ :=
  sparse_of_light ready.light (tuned.inv_pos _).le

/-- The chance that the crowd meets a set of `n` queries. -/
theorem contact_le (S : State σ) : (S.crowd (seating tuned)).size * (σ.n * σ.ε₄) ≤ 6 * σ.inv 16 := by
  have pos := n_pos tuned
  have : (S.crowd (seating tuned)).size * (σ.n * σ.ε₄) = 2 * (σ.inv 262 + σ.inv 16 + σ.inv 32) := by powers
  linarith [tuned.inv_small 262 16, tuned.inv_small 32 16, tuned.inv_pos 16]

/-- The chance that some query is held by more than `n²` views. -/
theorem crowded_le (ready : S.Ready i k σ.ε₄) :
    (S.crowd (seating tuned)).views.pr ((S.crowd (seating tuned)).Crowded S.board.Carries (σ.n ^ 2)) ≤ σ.inv 400 := by
  have pos := n_pos tuned
  refine ((sparse tuned ready).pr_crowded_le ?_ ready.proper.carries_short _).trans ?_
  · have nonneg : 0 ≤ (S.crowd (seating tuned)).size * σ.ε₄ := mul_nonneg (Nat.cast_nonneg _) (tuned.inv_pos _).le
    linarith [contact_le tuned S, inv_le_one tuned 16, mul_le_mul_of_nonneg_left tuned.cast_large nonneg]
  · rw [Setting.inv, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have : (queriesUpTo σ.n).card * 2 ^ 1 * σ.n ^ 400 ≤ 2 ^ σ.n ^ 2 := by
      refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ (card_queriesUpTo_le _)) (pow_le_two_pow σ.n 400)).trans ?_
      have := tuned.large
      have := Nat.mul_le_mul_right σ.n tuned.large
      rw [← Nat.pow_add, ← Nat.pow_add]
      exact Nat.pow_le_pow_right Nat.two_pos (by rw [sq]; omega)
    rw [Nat.pow_one] at this
    exact_mod_cast this

/-- The chance that the learner stops unfinished. -/
theorem unfinished_le (proper : S.Proper) :
    ((S.crowd (seating tuned)).runs.pr fun r => ¬r.final.Finished) ≤ 2 * σ.inv 13 := by
  have pos := n_pos tuned
  refine (pr_unfinished_le (K := S.crowd (seating tuned)) proper.card_learnable_le (tuned.pow_pos _)).trans_eq ?_
  powers

/-- The chance that the learning fails, for either of these two reasons. -/
theorem failure_le (ready : S.Ready i k σ.ε₄) :
    ((S.crowd (seating tuned)).runs.pr fun r => ¬(S.learn (seating tuned) r.final).Learned σ.ε₁ σ.ρ) ≤
      2 * σ.inv 13 + σ.inv 54 := by
  have pos := n_pos tuned
  refine (pr_not_learned_le (m := σ.n ^ 2) (P := seating tuned) ready.proper ?_).trans
    (add_le_add (unfinished_le tuned ready.proper)
      ((mul_le_mul_of_nonneg_left (crowded_le tuned ready) (Nat.cast_nonneg _)).trans_eq (by powers)))
  rw [show ((seating tuned).G : ℝ) * σ.ρ = σ.n ^ 2 * σ.n by powers, Nat.cast_pow]
  linarith [mul_le_mul_of_nonneg_left tuned.cast_large (sq_nonneg (σ.n : ℝ)),
    one_le_pow₀ (n := 2) (by linarith [tuned.cast_large] : (1 : ℝ) ≤ σ.n)]

/-- The distance of the watched views from independent ones. -/
theorem resampling_le :
    σ.inv 14 + 2 * σ.d * (2 * σ.d * (10 * (σ.n : ℝ) ^ 2) / (seating tuned).M) / σ.inv 14 ≤ 2 * σ.inv 14 := by
  have pos := n_pos tuned
  have : 2 * σ.d * (2 * σ.d * (10 * (σ.n : ℝ) ^ 2) / (seating tuned).M) / σ.inv 14 = 40 * σ.inv 114 := by powers
  linarith [tuned.inv_small 114 14, tuned.inv_pos 14]

theorem nearly_independent (proper : S.Proper) : S.Resamples (seating tuned) (2 * σ.inv 14) :=
  Close.mono (resamples (proper.listEntropy (by have := tuned.large; omega)) (tuned.inv_pos 14)) (resampling_le tuned)

/-- The chance that a view would run a circuit twice, if `W` has `n ^ 390` members. -/
theorem doubletons_le (few : k ≤ σ.n ^ 396) :
    ((σ.n ^ 390 : ℕ) : ℝ) * (((σ.n ^ 390 : ℕ) + k) * σ.ε₁) ≤ σ.inv 14 + σ.inv 8 := by
  have pos := n_pos tuned
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (add_le_add le_rfl (Nat.cast_le.2 few))
    (seating tuned).threshold_pos.le) (Nat.cast_nonneg _)).trans_eq ?_
  powers

/-- There is no room for `W` to have more. -/
theorem no_room (few : k ≤ σ.n ^ 396) :
    2 * (σ.n + ((σ.n ^ 390 : ℕ) : ℝ) * (((σ.n ^ 390 : ℕ) + k) * σ.ε₁)) < (σ.n ^ 390 : ℕ) * σ.ε₂ := by
  have pos := n_pos tuned
  have : ((σ.n ^ 390 : ℕ) : ℝ) * σ.ε₂ = σ.n * σ.n := by powers
  linarith [doubletons_le tuned few, inv_le_one tuned 14, inv_le_one tuned 8, tuned.cast_large,
    mul_le_mul_of_nonneg_left tuned.cast_large pos.le]

/-- **Eve follows the step** at price `n ^ 809`, and loses track with probability at most `n ^ (-5)`. -/
theorem leads (ready : S.Ready i k σ.ε₄) (few : k ≤ σ.n ^ 396) :
    Leads S (S.decoupled (seating tuned) σ.ε₂ σ.ρ) (σ.n ^ 809) (σ.inv 5) := by
  have pos := n_pos tuned
  have learns := leads_learn ready.proper ready.settled (sparse tuned ready) (nearly_independent tuned ready.proper)
  have price : σ.n ^ 330 * (σ.n ^ 478 + 1) ≤ σ.n ^ 809 := by
    have : σ.n ^ 478 + 1 ≤ σ.n ^ 479 := by have := tuned.pow_small 478 479; have := tuned.pow_pos 478; omega
    exact (Nat.mul_le_mul_left _ this).trans_eq (by ring)
  have guesses : ((σ.n ^ 330 * (σ.n ^ 478 + 1) : ℕ) : ℝ) * (1 / (σ.x : ℝ) ^ 18) = σ.inv 992 + σ.inv 1470 := by
    rw [tuned.x_eq]; powers
  refine (ready.leads_decoupled (P := seating tuned) (no_room tuned few) learns (failure_le tuned ready)).mono price ?_
  rw [guesses, Nat.cast_mul, Nat.cast_ofNat]
  linarith [contact_le tuned S, doubletons_le tuned few, tuned.inv_pos 5, tuned.inv_small 8 5, tuned.inv_small 13 5,
    tuned.inv_small 14 5, tuned.inv_small 16 5, tuned.inv_small 54 5, tuned.inv_small 992 5, tuned.inv_small 1470 5]

/-! ## The count -/

theorem τ_large : 1 ≤ σ.n * (σ.n : ℝ) ^ 49 := by
  have one : (1 : ℝ) ≤ σ.n := by linarith [tuned.cast_large]
  exact one_le_mul_of_one_le_of_one_le one (one_le_pow₀ one)

variable (ready : S.Ready i k σ.ε₄)

/-- The remaining rounds, with the parameters of the count. -/
abbrev rounds : (S.crowd (seating tuned)).Continuation :=
  continuation ready.proper (sparse tuned ready) (τ_large tuned) (σ.n ^ 150)

/-- What the detours add to the count. -/
theorem detours_le : (rounds tuned ready).detourBound (10 * σ.n ^ 2) (σ.inv 400) (σ.n ^ 2) ≤ 119 * σ.inv 175 := by
  have pos := n_pos tuned
  have square : σ.inv 143 * (rounds tuned ready).contact ^ 2 ≤ σ.inv 143 * (6 * σ.inv 16) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rounds tuned ready).contact_nonneg (contact_le tuned S) 2)
      (tuned.inv_pos 143).le
  have : (rounds tuned ready).detourBound (10 * σ.n ^ 2) (σ.inv 400) (σ.n ^ 2) + σ.inv 143 * (6 * σ.inv 16) ^ 2 =
      σ.inv 143 * (rounds tuned ready).contact ^ 2 + 118 * σ.inv 175 + σ.inv 200 + 2 * σ.inv 405 + 4 * σ.inv 540 := by
    rw [Continuation.detourBound, Continuation.offTrackBound]
    generalize (rounds tuned ready).contact = κ
    powers
  linarith [tuned.inv_small 200 175, tuned.inv_small 405 175, tuned.inv_small 540 175, tuned.inv_pos 175]

/-- A query and a time can be written with `340 n` bits. -/
theorem bits_lt : ((queriesUpTo σ.n).card + 1) * σ.n ^ 330 < 2 ^ (340 * σ.n) := by
  have queries : (queriesUpTo σ.n).card + 1 ≤ 2 ^ (8 * σ.n + 1) :=
    (card_queriesUpTo_le _).trans_lt (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _))
  refine (Nat.mul_le_mul queries (pow_le_two_pow σ.n 330)).trans_lt ?_
  rw [← Nat.pow_add]
  exact Nat.pow_lt_pow_right Nat.one_lt_two (by have := tuned.large; omega)

/-- The count for a fresh view, with the errors of the detours and of pinning. -/
theorem fresh_count_le (p : Party) :
    ((S.crowd (seating tuned)).runs.ex fun r =>
      (r.final.posterior p).ex fun w => (rounds tuned ready).count r (S.board.Carries w)) ≤
        (1 + σ.inv 3) * ((rounds tuned ready).potential p + 119 * σ.inv 175) + σ.inv 175 := by
  have pos := n_pos tuned
  refine ((rounds tuned ready).count_le (ready.proper.listEntropy (by have := tuned.large; omega))
    ((rounds tuned ready).sideInfo ready.proper.carries_short (bits_lt tuned)) (crowded_le tuned ready)
    (tuned.inv_pos 3) (inv_le_one tuned 3) p).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (detours_le tuned ready)) (by linarith [tuned.inv_pos 3])
  · calc _ = 40 * σ.inv 225 + 680 * σ.inv 176 + 680 * σ.inv 326 := by powers
      _ ≤ _ := by
        linarith [tuned.inv_small 225 176, tuned.inv_small 326 176, tuned.inv_small 176 175, tuned.inv_pos 175]

/-- The chance that the published answers make a continuation grow. -/
theorem grows_le (c : Fin σ.d × Fin σ.d) (t : ℕ) :
    (S.crowd (seating tuned)).sample.pr ((rounds tuned ready).Grows (S.newFuture (seating tuned)) t c) ≤
      13 * σ.inv 16 := by
  have pos := n_pos tuned
  have guess : (σ.n : ℝ) * (1 / (σ.x : ℝ) ^ 18) = σ.inv 1799 := by rw [tuned.x_eq]; powers
  have guesses : ((2 * σ.n : ℕ) : ℝ) / (σ.x : ℝ) ^ 18 = 2 * σ.inv 1799 := by rw [← guess]; push_cast; ring
  refine (pr_grows_le ready.proper (sparse tuned ready) (τ_large tuned) (σ.n ^ 150) ready.settled t c).trans ?_
  rw [guesses, Nat.cast_mul, Nat.cast_ofNat]
  linarith [contact_le tuned S, tuned.collision, tuned.inv_pos 16, tuned.inv_small 900 16, tuned.inv_small 1799 16]

/-- The chance that a continuation is lost. -/
theorem lost_le (c : Fin σ.d × Fin σ.d) :
    (S.crowd (seating tuned)).chance ((rounds tuned ready).Lost (S.newFuture (seating tuned)) c) ≤ 3 * σ.inv 13 := by
  have pos := n_pos tuned
  have overflow :
      (σ.d : ℝ) ^ 2 * (σ.n * (rounds tuned ready).contact) / (σ.n : ℝ) ^ 49 / (σ.n ^ 150 : ℕ) ≤ 6 * σ.inv 14 := calc
    _ = (σ.n : ℝ) ^ 2 * (rounds tuned ready).contact := by generalize (rounds tuned ready).contact = κ; powers
    _ ≤ (σ.n : ℝ) ^ 2 * (6 * σ.inv 16) := mul_le_mul_of_nonneg_left (contact_le tuned S) (sq_nonneg _)
    _ = _ := by powers
  have contact : (rounds tuned ready).contact ≤ 6 * σ.inv 16 := contact_le tuned S
  refine (pr_lost_le (C := rounds tuned ready) (grows_le tuned ready c) (unfinished_le tuned ready.proper)
    (tuned.pow_pos 150)).trans ((add_le_add (add_le_add le_rfl overflow) (add_le_add contact le_rfl)).trans ?_)
  linarith only [tuned.inv_pos 13, tuned.inv_small 14 13, tuned.inv_small 16 13]

/-- **The count for the new state,** with all its errors. -/
theorem counted (p : Party) : S.Counted (seating tuned) σ.ε₄ p
    ((1 + σ.inv 3) * ((rounds tuned ready).potential p + 119 * σ.inv 175) + σ.inv 175 + 4 * σ.inv 175) := by
  intro L dominated
  have pos := n_pos tuned
  have scale : (σ.d : ℝ) ^ 2 * (σ.n * σ.ε₄) * (4 * σ.inv 13) = 4 * σ.inv 175 := by powers
  refine (newHits_le (C := rounds tuned ready) ready.proper.card_newFuture_le
    (ready.proper.listEntropy (by have := tuned.large; omega)) (lost_le tuned ready) (tuned.inv_pos 14) p L
    dominated).trans (add_le_add (fresh_count_le tuned ready p) (le_trans (mul_le_mul_of_nonneg_left ?_ ?_) scale.le))
  · exact (add_le_add le_rfl (resampling_le tuned)).trans (by linarith [tuned.inv_small 14 13, tuned.inv_pos 13])
  · exact mul_nonneg (sq_nonneg _) (mul_nonneg pos.le (sparse tuned ready).nonneg)

/-- For the two parties together, the errors are within the drift. -/
theorem sum_counted_le :
    ∑ p, ((1 + σ.inv 3) * ((rounds tuned ready).potential p + 119 * σ.inv 175) + σ.inv 175 + 4 * σ.inv 175) ≤
      (1 + σ.inv 3) * S.Φ σ.d σ.ε₄ + σ.drift := by
  have pos := n_pos tuned
  have before : ∑ p, (rounds tuned ready).potential p ≤ S.Φ σ.d σ.ε₄ + 4 * σ.inv 1599 :=
    (sum_potential_le ready.proper _ _ _ ready.light).trans (add_le_add le_rfl (le_of_eq (by rw [tuned.x_eq]; powers)))
  have drift : σ.drift = σ.inv 174 := by powers
  rw [Party.sum_eq .alice] at before ⊢
  linarith [mul_le_mul_of_nonneg_left before (tuned.inv_pos 3).le,
    mul_le_mul_of_nonneg_right (inv_le_one tuned 3) (tuned.inv_pos 175).le,
    mul_le_mul_of_nonneg_right (inv_le_one tuned 3) (tuned.inv_pos 1599).le,
    tuned.inv_small 175 174, tuned.inv_small 1599 175, tuned.inv_pos 175]

end Garbling.Blind.Decoupling
