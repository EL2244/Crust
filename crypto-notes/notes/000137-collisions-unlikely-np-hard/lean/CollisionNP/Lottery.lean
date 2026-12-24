import CollisionNP.Branching
import CollisionNP.Samplers
import Shared.Probability.MarkovChain

/-!
# A lottery takes away Merlin's choice (Construction 8.2 and Lemma 8.3)

A random process takes `d` steps, each of which has a certified sampler with error `ε`, and accepts with probability `α`.
Arthur sends one lottery for each step, and Merlin has to reply with an accepting run whose tokens all survive. He can do so
with a probability between `(α - d ε) / (d + 1)` and `α + d ε`.

The process is a Markov chain, whose state stands for the paper's history. The paper rounds the weights of each sampler to
binary fractions. Here the weights are real, and the lottery does the rounding, which adds `δ` for each token to the error in
the lower bound.
-/

noncomputable section

namespace CollisionNP

open Finset

variable {σ T : Type}

/-- The probability that the process accepts after `d` more steps from the state `s`. -/
def acceptProb (step : σ → Law σ) (accept : σ → Prop) (d : ℕ) (s : σ) : ℝ := ((Law.pure s).steps step d).pr accept

theorem acceptProb_succ (step : σ → Law σ) (accept : σ → Prop) (d : ℕ) (s : σ) :
    acceptProb step accept (d + 1) s = (step s).ex (acceptProb step accept d) := by
  rw [acceptProb, Law.steps_succ', Law.steps_eq_bind]
  rfl

/-- **Construction 8.2.** Merlin has sent the tokens `path` and reached the state `s`, and he can go on for `d` steps to an
accepting state, past the lotteries `g`. A token's ticket depends on all the tokens so far, and on no proof or answer. -/
def Wins (V : σ → T → σ → ℚ → Prop) (accept : σ → Prop) : (d : ℕ) → (path : List T) → σ → (g : Fin d → List T → ℚ) → Prop
  | 0, _, s, _ => accept s
  | d + 1, path, s, g => ∃ a s', V s a s' (g 0 (path ++ [a])) ∧ Wins V accept d (path ++ [a]) s' (Fin.tail g)

/-- `V s` is a certified sampler for the step from `s`, for each `s` in a set that the true process never leaves. Nothing is
asked about the other states, to which only a bad token can lead. -/
structure Certifies (V : σ → T → σ → ℚ → Prop) (step : σ → Law σ) (possible : σ → Prop) (ε : ℝ) where
  closed : ∀ s, possible s → ∀ s' ∈ (step s).support, possible s'
  sampler : ∀ s, possible s → Sampler (V s) (step s) ε

namespace Certifies

variable {V : σ → T → σ → ℚ → Prop} {step : σ → Law σ} {possible : σ → Prop} {ε δ : ℝ} (C : Certifies V step possible ε)
  (accept : σ → Prop) {H : Law (List T → ℚ)} {A : Set (List T)} {s : σ}
include C

theorem error_nonneg (hs : possible s) : 0 ≤ ε :=
  (sum_nonneg fun a _ => (C.sampler s hs).weight_nonneg a).trans (C.sampler s hs).bad_weight

/-- **Lemma 8.3, the upper bound.** Only the first bad token matters: the count never goes past it. -/
theorem pr_wins_le (lottery : IsLottery H A δ) (d : ℕ) (path : List T) (hs : possible s) :
    (H.iid (Fin d)).pr (Wins V accept d path s) ≤ acceptProb step accept d s + d * ε := by
  induction d generalizing path s with
  | zero =>
    rw [Nat.cast_zero, zero_mul, add_zero]
    exact (H.iid (Fin 0)).ex_le_const (c := acceptProb step accept 0 s) fun _ => le_rfl
  | succ d ih =>
    let S := C.sampler s hs
    have slack : 0 ≤ d * ε := mul_nonneg d.cast_nonneg (C.error_nonneg hs)
    have good : ((H.iid (Fin (d + 1))).pr fun g => ∃ x ∈ S.good, g 0 (path ++ [x.1]) ≤ S.weight x.1 ∧
        Wins V accept d (path ++ [x.1]) x.2 (Fin.tail g)) ≤ (step s).ex fun s' => acceptProb step accept d s' + d * ε := by
      refine (Law.pr_exists_mem_le ..).trans (le_trans (sum_le_sum fun x hx => ?_)
        (S.dominated _ fun _ => add_nonneg (Law.pr_nonneg ..) slack))
      rw [pr_head_and_tail H fun g => g (path ++ [x.1]) ≤ S.weight x.1]
      refine (mul_le_mul_of_nonneg_right (lottery.pr_le _ _ (S.weight_nonneg _)) (Law.pr_nonneg ..)).trans ?_
      rcases (S.weight_nonneg x.1).eq_or_lt with zero | pos
      · simp [← zero]
      · exact mul_le_mul_of_nonneg_left (ih _ (C.closed s hs _ (S.mem_support hx pos))) pos.le
    have bad : ((H.iid (Fin (d + 1))).pr fun g => ∃ a ∈ S.bad, g 0 (path ++ [a]) ≤ S.weight a) ≤ ε :=
      (Law.pr_exists_mem_le ..).trans (le_trans (sum_le_sum fun a _ =>
        (Law.pr_pi_apply (fun _ => H) 0 fun g => g (path ++ [a]) ≤ S.weight a).trans_le
          (lottery.pr_le _ _ (S.weight_nonneg a))) S.bad_weight)
    refine le_trans (Law.pr_le_add _ fun g ⟨a, s', proof, wins⟩ => ?_) ((add_le_add good bad).trans_eq ?_)
    · obtain ⟨survives, mem⟩ := S.sound a s' _ proof
      exact mem.imp (fun h => ⟨_, h, survives, wins⟩) fun h => ⟨a, h, survives⟩
    · rw [Law.ex_add, Law.ex_const, acceptProb_succ]
      push_cast
      ring

open Classical in
/-- The tree of good paths. -/
def goodPaths : Branching σ T where
  children s := if h : possible s then (C.sampler s h).good else ∅
  weight s := if h : possible s then (C.sampler s h).weight else 0
  weight_nonneg s a := by split_ifs; exacts [Sampler.weight_nonneg _ a, le_rfl]
  distinct s := by split_ifs; exacts [Sampler.unique _, by simp]
  thin s := by split_ifs; exacts [Sampler.good_weight_le_one _, by simp]

/-- Merlin can send any accepting good path that survives. -/
theorem wins_of_survivor {d : ℕ} {path : List T} {g : Fin d → List T → ℚ} (h : C.goodPaths.survivors accept d path s g ≠ 0) :
    Wins V accept d path s g := by
  induction d generalizing path s with
  | zero => simpa [Branching.survivors, Wins] using h
  | succ d ih =>
    obtain ⟨x, hx, h⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨survives, rest⟩ := ite_ne_right_iff.1 h
    by_cases hs : possible s
    · simp only [goodPaths, dite_eq_left hs] at hx survives
      exact ⟨x.1, x.2, (C.sampler s hs).complete x hx _ survives, ih rest⟩
    · simp [goodPaths, hs] at hx

/-- The accepting good paths have nearly the weight with which the process accepts. -/
theorem le_mean [Fintype T] (lottery : IsLottery H A δ) (d : ℕ) (path : List T) (hs : possible s) :
    acceptProb step accept d s - d * (ε + Fintype.card T * δ) ≤ C.goodPaths.mean accept H d path s := by
  have δ_nonneg : 0 ≤ δ := by linarith [lottery.le_pr [] 0 zero_le_one, lottery.pr_le [] 0 le_rfl]
  induction d generalizing path s with
  | zero =>
    rw [Nat.cast_zero, zero_mul, sub_zero]
    exact (Law.ex_const ..).ge
  | succ d ih =>
    let S := C.sampler s hs
    set loss := d * (ε + Fintype.card T * δ) with eq
    have slack : 0 ≤ loss :=
      mul_nonneg d.cast_nonneg (add_nonneg (C.error_nonneg hs) (mul_nonneg (Nat.cast_nonneg _) δ_nonneg))
    have each (x) (hx : x ∈ S.good) : S.weight x.1 * acceptProb step accept d x.2 - δ - S.weight x.1 * loss ≤
        (H.pr fun g => g (path ++ [x.1]) ≤ S.weight x.1) * C.goodPaths.mean accept H d (path ++ [x.1]) x.2 := by
      have above := lottery.pr_le (path ++ [x.1]) _ (S.weight_nonneg x.1)
      have below := lottery.le_pr (path ++ [x.1]) (S.weight x.1)
        ((single_le_sum (fun y _ => S.weight_nonneg y.1) hx).trans S.good_weight_le_one)
      have nonneg := H.pr_nonneg fun g => g (path ++ [x.1]) ≤ S.weight x.1
      generalize (H.pr fun g => g (path ++ [x.1]) ≤ S.weight x.1) = p at above below nonneg ⊢
      have later : p * (acceptProb step accept d x.2 - loss) ≤ p * C.goodPaths.mean accept H d (path ++ [x.1]) x.2 := by
        rcases nonneg.eq_or_lt with rfl | pos
        · simp
        · exact mul_le_mul_of_nonneg_left (ih _ (C.closed s hs _ (S.mem_support hx (pos.trans_le above)))) nonneg
      have α_nonneg : 0 ≤ acceptProb step accept d x.2 := Law.pr_nonneg ..
      have α_le : acceptProb step accept d x.2 ≤ 1 := Law.pr_le_one ..
      linarith [mul_le_mul_of_nonneg_right below α_nonneg, mul_le_of_le_one_right δ_nonneg α_le,
        mul_le_mul_of_nonneg_right above slack]
    have total := sum_le_sum each
    rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul] at total
    have few : (#S.good : ℝ) * δ ≤ Fintype.card T * δ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 S.card_good_le) δ_nonneg
    rw [Branching.mean_succ, show C.goodPaths.children s = S.good from dite_eq_left hs,
      show C.goodPaths.weight s = S.weight from dite_eq_left hs, acceptProb_succ]
    push_cast
    linarith [S.ex_sub_le (φ := acceptProb step accept d) fun _ => Law.pr_le_one ..,
      mul_le_of_le_one_left slack S.good_weight_le_one]

/-- **Lemma 8.3, the lower bound.** -/
theorem le_pr_wins [Fintype T] {d : ℕ} (lottery : IsLottery H {path | path.length ≤ d} δ) (hs : possible s) :
    (acceptProb step accept d s - d * (ε + Fintype.card T * δ)) / (d + 1) ≤ (H.iid (Fin d)).pr (Wins V accept d [] s) := calc
  _ ≤ C.goodPaths.mean accept H d [] s / (d + 1) :=
    div_le_div_of_nonneg_right (C.le_mean accept lottery d [] hs) (by positivity)
  _ ≤ (H.iid (Fin d)).pr (C.goodPaths.survivors accept d [] s · ≠ 0) := C.goodPaths.mean_div_le_pr accept lottery s
  _ ≤ _ := Law.pr_mono _ fun _ => C.wins_of_survivor accept

end Certifies

end CollisionNP
