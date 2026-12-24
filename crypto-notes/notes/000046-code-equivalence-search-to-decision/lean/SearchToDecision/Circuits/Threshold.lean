import SearchToDecision.Circuits.Estimates
import SearchToDecision.Circuits.Counting
import Shared.Probability.Independence

/-!
# Approximate thresholds

Run a randomized circuit many times, and test whether the average of its outputs is large. By Chebyshev's inequality the answer is
reliable unless the mean is close to the threshold.
-/

noncomputable section
namespace SearchToDecision
open Complexity
open Fintype (card)

/-- The probability that the average of `m` independent signs with mean `x` is at least `t`. -/
def vote (m : ℕ) (t x : ℝ) : ℝ :=
  ((coin ((1 + x) / 2)).iid (Fin m)).pr fun b => t ≤ (∑ i, if b i then (1 : ℝ) else -1) / m

/-- A function that rises from nearly 0 to nearly 1 between `a` and `a + δ`. -/
def threshold (a δ x : ℝ) : ℝ := vote ⌈4 / δ ^ 3⌉₊ (a + δ / 2) x

variable {m : ℕ} {a t δ x : ℝ}

theorem vote_nonneg (m : ℕ) (t x : ℝ) : 0 ≤ vote m t x := Law.pr_nonneg _ _

theorem vote_le_one (m : ℕ) (t x : ℝ) : vote m t x ≤ 1 := Law.pr_le_one _ _

theorem threshold_nonneg (a δ x : ℝ) : 0 ≤ threshold a δ x := Law.pr_nonneg _ _

positivity_lemma threshold_nonneg

theorem threshold_le_one (a δ x : ℝ) : threshold a δ x ≤ 1 := Law.pr_le_one _ _

theorem pr_average_far_le (hm : 0 < m) (hδ : 0 < δ) (hx : |x| ≤ 1) :
    (((coin ((1 + x) / 2)).iid (Fin m)).pr fun b => δ ≤ |(∑ i, if b i then (1 : ℝ) else -1) / m - x|) ≤ 1 / (m * δ ^ 2) := by
  have : NeZero m := ⟨hm.ne'⟩
  let sign (b : Bool) : ℝ := if b then 1 else -1
  have chebyshev := ((coin ((1 + x) / 2)).iid (Fin m)).chebyshev_pairwise_mean sign (Law.pi_map_apply _)
    (fun _ _ => (Law.mutuallyIndep_pi _).indep) hδ
  rw [ex_sign_coin hx, Fintype.card_fin] at chebyshev
  grw [chebyshev, variance_le_one _ fun b => by cases b <;> simp [sign]]

theorem vote_le (hm : 0 < m) (hδ : 0 < δ) (hx : |x| ≤ 1) (low : x ≤ t - δ) : vote m t x ≤ 1 / (m * δ ^ 2) :=
  (Law.pr_mono _ fun b large => le_trans (by linarith) (le_abs_self _)).trans (pr_average_far_le hm hδ hx)

theorem one_sub_vote_le (hm : 0 < m) (hδ : 0 < δ) (hx : |x| ≤ 1) (high : t + δ ≤ x) : 1 - vote m t x ≤ 1 / (m * δ ^ 2) := by
  rw [vote, ← Law.pr_not]
  exact (Law.pr_mono _ fun b small => le_trans (by linarith [not_le.1 small]) (neg_le_abs _)).trans (pr_average_far_le hm hδ hx)

theorem enough_runs {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) (many : 1 / (ε * γ ^ 2) ≤ m) : 0 < m ∧ 1 / (m * γ ^ 2) ≤ ε := by
  refine ⟨Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) many), ?_⟩
  calc 1 / (m * γ ^ 2) ≤ 1 / (1 / (ε * γ ^ 2) * γ ^ 2) := by gcongr
    _ = ε := by field_simp

theorem threshold_runs (hδ : 0 < δ) : 0 < ⌈4 / δ ^ 3⌉₊ ∧ 1 / (⌈4 / δ ^ 3⌉₊ * (δ / 2) ^ 2) ≤ δ :=
  enough_runs hδ (half_pos hδ) (le_trans (le_of_eq (by field_simp; norm_num)) (Nat.le_ceil _))

theorem threshold_le (hδ : 0 < δ) (hx : |x| ≤ 1) (low : x ≤ a) : threshold a δ x ≤ δ :=
  (vote_le (threshold_runs hδ).1 (half_pos hδ) hx (by linarith)).trans (threshold_runs hδ).2

theorem le_threshold (hδ : 0 < δ) (hx : |x| ≤ 1) (high : a + δ ≤ x) : 1 - δ ≤ threshold a δ x :=
  sub_le_comm.1 ((one_sub_vote_le (threshold_runs hδ).1 (half_pos hδ) hx (by linarith)).trans (threshold_runs hδ).2)

/-- The vote is a threshold on the number of ones. -/
theorem hasCirc_vote (m : ℕ) (t : ℝ) :
    HasCirc (fun b : Fin m → Bool => decide (t ≤ (∑ i, if b i then (1 : ℝ) else -1) / m)) (84 * m) := by
  rcases m.eq_zero_or_pos with rfl | pos
  · exact (IsProj.const (decide (t ≤ 0))).hasCirc.congr (by simp)
  refine ((hasCirc_le_ones ⌈(t * m + m) / 2⌉₊).mono (by rw [Fintype.card_fin])).congr fun b => ?_
  have sign (i : Fin m) : (if b i then (1 : ℝ) else -1) = 2 * (if b i then 1 else 0) - 1 := by split <;> norm_num
  rw [decide_eq_decide, Nat.ceil_le, le_div_iff₀ (Nat.cast_pos.2 pos), Fintype.sum_congr _ _ sign, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_boole, Fin.sum_const, nsmul_one]
  constructor <;> intro _ <;> linarith

namespace Machine.Estimates
variable {F α τ : Type} [Fintype F] [Nonempty F] [Bits F] [Bits α] {M : Machine F} {s : ℝ} {y : α → ℝ}

/-- The vote is itself a randomized circuit. -/
theorem samples_vote (hy : M.Estimates y s) (hs : 1 ≤ s) (m : ℕ) (t : ℝ) :
    M.Samples (fun x => coin (vote m t (y x))) (100 * m * s) := by
  have runs := Samples.pi fun _ : Fin m => hy.samples
  have count := Computes.of_gates (M := M) ((hasCirc_vote m t).comp_proj (IsProj.id (α := α × _)).snd)
  refine ((runs.map (fun _ b => decide (t ≤ (∑ i, if b i then (1 : ℝ) else -1) / m)) count).mono ?_).congr fun x => ?_
  · rw [Fintype.card_fin]
    push_cast
    linarith [le_mul_of_one_le_right m.cast_nonneg hs, m.cast_nonneg (α := ℝ)]
  · rw [Law.map_eq_coin]
    simp only [vote, decide_eq_true_eq]

protected theorem vote (hy : M.Estimates y s) (hs : 1 ≤ s) (m : ℕ) (t : ℝ) :
    M.Estimates (fun x => vote m t (y x)) (100 * m * s) :=
  (of_samples (hy.samples_vote hs m t)).congr fun _ => (pr_coin (vote_nonneg ..) (vote_le_one ..)).symm

theorem threshold_cost (hs : 1 ≤ s) (pos : 0 < δ) (small : δ ≤ 1) : 100 * ⌈4 / δ ^ 3⌉₊ * s + 1 ≤ 1000 / δ ^ 3 * s := by
  have one : 1 ≤ s / δ ^ 3 := (one_le_div (by positivity)).2 ((pow_le_one₀ pos.le small).trans hs)
  calc _ ≤ 100 * (2 * (4 / δ ^ 3)) * s + 200 * (s / δ ^ 3) := by
        gcongr
        exacts [Nat.ceil_le_two_mul (by grw [small]; norm_num), by linarith]
    _ = 1000 / δ ^ 3 * s := by ring

protected theorem threshold (hy : M.Estimates y s) (hs : 1 ≤ s) (a : ℝ) (pos : 0 < δ) (small : δ ≤ 1) :
    M.Estimates (fun x => threshold a δ (y x)) (1000 / δ ^ 3 * s) :=
  (hy.vote hs ⌈4 / δ ^ 3⌉₊ (a + δ / 2)).mono (by linarith [threshold_cost hs pos small])

theorem one_sub_threshold (hy : M.Estimates y s) (hs : 1 ≤ s) (a : ℝ) (pos : 0 < δ) (small : δ ≤ 1) :
    M.Estimates (fun x => 1 - threshold a δ (y x)) (1000 / δ ^ 3 * s) := by
  have negate : M.Computes (fun x : α × Bool => !x.2) 1 :=
    (Computes.gate (fun b _ => !b) Computes.id.snd (.const true)).mono (by norm_num)
  have rejects := of_samples ((hy.samples_vote hs ⌈4 / δ ^ 3⌉₊ (a + δ / 2)).map (fun _ b => !b) negate)
  refine (rejects.mono (threshold_cost hs pos small)).congr fun x => ?_
  rw [Law.pr_map, Law.pr_eq, ex_coin (vote_nonneg ..) (vote_le_one ..)]
  simp [threshold]

/-- Compare many means with thresholds. Half of the time, the comparison is right for every mean that is at least `δ` away
from its threshold. -/
theorem compare_all [Fintype τ] {y : τ → α → ℝ} (hy : ∀ i, M.Estimates (y i) s) (hs : 1 ≤ s) (a : τ → ℝ) (pos : 0 < δ)
    (small : δ ≤ 1) : ∃ κ : α → Law (τ → Bool), M.Samples κ (300 * card τ ^ 2 / δ ^ 2 * s) ∧
      ∀ x, 1 / 2 ≤ (κ x).pr fun b => ∀ i, (y i x ≤ a i - δ → b i = false) ∧ (a i + δ ≤ y i x → b i = true) := by
  rcases isEmpty_or_nonempty τ with empty | nonempty
  · exact ⟨_, (Computes.const fun _ => true).samples.mono (by simp), fun x => by norm_num⟩
  have tests : (1 : ℝ) ≤ card τ := Nat.one_le_cast.2 Fintype.card_pos
  have one : 1 ≤ card τ / δ ^ 2 := (one_le_div (by positivity)).2 ((pow_le_one₀ pos.le small).trans tests)
  obtain ⟨m, many, few⟩ : ∃ m : ℕ, 2 * (card τ / δ ^ 2) ≤ m ∧ m ≤ 3 * (card τ / δ ^ 2) :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)⟩
  obtain ⟨hm, reliable⟩ := enough_runs (ε := 1 / (2 * card τ)) (by positivity) pos (le_trans (le_of_eq (by field_simp)) many)
  refine ⟨_, (Samples.pi fun i => (hy i).samples_vote hs m (a i)).mono ?_, fun x => ?_⟩
  · calc _ ≤ card τ * (100 * (3 * (card τ / δ ^ 2)) * s) := by gcongr
      _ = _ := by ring
  have wrong (i : τ) : ((coin (vote m (a i) (y i x))).pr fun b =>
      ¬((y i x ≤ a i - δ → b = false) ∧ (a i + δ ≤ y i x → b = true))) ≤ 1 / (m * δ ^ 2) := by
    rw [Law.pr_eq, ex_coin (vote_nonneg ..) (vote_le_one ..)]
    by_cases low : y i x ≤ a i - δ <;> by_cases high : a i + δ ≤ y i x
    · linarith
    · simpa [low, high] using vote_le hm pos ((hy i).abs_le x) low
    · simpa [low, high] using one_sub_vote_le hm pos ((hy i).abs_le x) high
    · exact le_trans (by simp [low, high]) (show (0 : ℝ) ≤ _ by positivity)
  have union := (Law.pi fun i => coin (vote m (a i) (y i x))).pr_exists_le_card_mul_const fun i =>
    (Law.pr_pi_apply _ i _).trans_le ((wrong i).trans reliable)
  rw [show (card τ : ℝ) * (1 / (2 * card τ)) = 1 / 2 by field_simp] at union
  simp only [← not_forall, Law.pr_not] at union
  linarith

end Machine.Estimates

end SearchToDecision
