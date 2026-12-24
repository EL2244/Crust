import WhiteBox.Background.Selection

/-!
# Yao's XOR lemma for adversaries without advice (Lemma 5.5 and Appendix A)

Suppose that `A` guesses the XOR of `m` hidden bits with a noticeable advantage. Reveal the examples one at a time, and
watch its conditional advantage. This has a noticeable chance of staying noticeable to the end, so after some prefix it
survives the next example almost surely. Given such a prefix, we predict the next bit by letting `A` vote on many
completions. The prefix can be guessed, so it is not needed as advice.

This is a little shorter than the form of Levin's argument in the paper, which searches for the prefix step by step.
-/

noncomputable section
namespace WhiteBox
open Complexity Cryptography Filter Finset

/-! ## Some prefix is robust -/

section
variable {Ω : Type} (μ : Law Ω) {m : ℕ}

/-- The first `i` items of `w`, then `x`, and then the rest of `y`. -/
def splice (i : ℕ) (w : Fin m → Ω) (x : Ω) (y : Fin m → Ω) : Fin m → Ω :=
  fun j => if j.val < i then w j else if j.val = i then x else y j

/-- After the first `i` items of `w`, the next item leaves the mean of `F` above `ξ` with probability more than `1 - γ`. -/
def Robust (ξ γ : ℝ) (F : (Fin m → Ω) → ℝ) (i : ℕ) (w : Fin m → Ω) : Prop :=
  1 - γ < μ.pr fun x => ξ < (μ.iid (Fin m)).ex fun y => F (splice i w x y)

theorem ex_iid_succ (F : (Fin (m + 1) → Ω) → ℝ) :
    (μ.iid (Fin (m + 1))).ex F = μ.ex fun x => (μ.iid (Fin m)).ex fun y => F (Fin.cons x y) := by
  rw [Law.iid, Law.pi_finCons]
  rfl

/-- The mean of `F` can be well above `ξ` only if robust prefixes are common. -/
theorem ex_le_add_robust {ξ γ : ℝ} (nonneg : 0 ≤ ξ) (le : γ ≤ 1) (F : (Fin m → Ω) → ℝ) (bounded : ∀ w, F w ≤ 1) :
    (μ.iid (Fin m)).ex F ≤ ξ + (1 - γ) ^ m + ∑ i ∈ range m, (μ.iid (Fin m)).pr (Robust μ ξ γ F i) := by
  classical
  have power (n : ℕ) : 0 ≤ (1 - γ) ^ n := pow_nonneg (sub_nonneg.2 le) n
  induction m with
  | zero => simpa using ((μ.iid (Fin 0)).ex_le_const bounded).trans (le_add_of_nonneg_left nonneg)
  | succ m ih =>
    let after (x : Ω) (y : Fin m → Ω) : ℝ := F (Fin.cons x y)
    let later (x : Ω) : ℝ := ∑ i ∈ range m, (μ.iid (Fin m)).pr (Robust μ ξ γ (after x) i)
    have later_nonneg (x : Ω) : 0 ≤ later x := sum_nonneg fun _ _ => Law.pr_nonneg ..
    have start (w x z) (y : Fin m → Ω) : splice 0 w x (Fin.cons z y) = Fin.cons x y :=
      funext fun j => by cases j using Fin.cases <;> simp [splice]
    have shift (i a x z) (w y : Fin m → Ω) : splice (i + 1) (Fin.cons a w) x (Fin.cons z y) = Fin.cons a (splice i w x y) :=
      funext fun j => by cases j using Fin.cases <;> simp [splice]
    have rest : ∑ i ∈ range m, (μ.iid (Fin (m + 1))).pr (Robust μ ξ γ F (i + 1)) = μ.ex later := by
      rw [Law.ex_sum]
      refine sum_congr rfl fun i _ => (ex_iid_succ μ _).trans (μ.ex_congr fun a => (μ.iid (Fin m)).pr_congr fun w => ?_)
      simp only [Robust, ex_iid_succ, shift, Law.ex_const, after]
    rw [sum_range_succ', rest]
    by_cases now : 1 - γ < μ.pr fun x => ξ < (μ.iid (Fin m)).ex (after x)
    · rw [Law.pr_eq_one _ fun w => by simpa only [Robust, ex_iid_succ, start, Law.ex_const] using now]
      linarith [(μ.iid (Fin (m + 1))).ex_le_const bounded, power (m + 1), μ.ex_nonneg _ later_nonneg]
    · have point (x : Ω) : (μ.iid (Fin m)).ex (after x) ≤
          ξ + (1 - γ) ^ m * (if ξ < (μ.iid (Fin m)).ex (after x) then 1 else 0) + later x := by
        split_ifs with above
        · simpa only [mul_one] using ih (after x) fun _ => bounded _
        · linarith [later_nonneg x, not_lt.1 above]
      have mean := μ.ex_mono point
      rw [Law.ex_add, Law.ex_add, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq, ← ex_iid_succ] at mean
      rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_left (not_lt.1 now) (power m), (μ.iid (Fin (m + 1))).pr_nonneg (Robust μ ξ γ F 0)]

end

/-! ## A robust prefix gives a predictor -/

/-- The majority of `M ^ 2` samples of a bit. -/
def majority (ν : Law F2) (M : ℕ) : Law F2 := (tally ν M).map fun n => if M ^ 2 < 2 * n then 1 else 0

theorem pr_majority_ne {ν : Law F2} {M : ℕ} {ε : ℝ} {b : F2} (pos : 0 < M) (hε : 0 < ε) (biased : 1 / 2 + ε < ν.pr (· = b)) :
    (majority ν M).pr (¬· = b) ≤ 1 / M / ε := by
  refine le_trans ((tally ν M).pr_mono fun n wrong => ?_)
    (((tally ν M).pr_ge_le (fun _ => abs_nonneg _) hε).trans (div_le_div_of_nonneg_right (ex_tally_error ν pos) hε.le))
  have more : M ^ 2 < 2 * n ↔ (1 / 2 : ℝ) < n / M ^ 2 := by
    rw [div_lt_div_iff₀ two_pos (by positivity), one_mul, mul_comm]
    norm_cast
  rcases F2.eq_zero_or_one b with rfl | rfl
  · rw [ν.pr_congr fun _ => F2.ne_one_iff.symm, Law.pr_not] at biased
    exact le_abs.2 (.inl (by linarith [more.1 (by simpa using wrong)]))
  · exact le_abs.2 (.inr (by linarith [not_lt.1 (mt more.2 (by simpa using wrong))]))

section
variable {X : Type} (μ : Law (X × F2)) {m : ℕ} (A : (Fin m → X) → Law F2)

/-- The probability that `A` guesses the XOR for the examples `w`. -/
def guessesXor (w : Fin m → X × F2) : ℝ := (A fun j => (w j).1).pr (· = ∑ j, (w j).2)

/-- Put `x` after the prefix, add random examples, and take the known bits out of the guess of `A`. -/
def vote (i : ℕ) (w : Fin m → X × F2) (x : X) : Law F2 :=
  (μ.iid (Fin m)).bind fun y => (A fun j => (splice i w (x, 0) y j).1).map fun b => b - ∑ j, (splice i w (x, 0) y j).2

theorem pr_vote {i : ℕ} (inside : i < m) (w : Fin m → X × F2) (x : X × F2) :
    (vote μ A i w x.1).pr (· = x.2) = (μ.iid (Fin m)).ex fun y => guessesXor A (splice i w x y) := by
  refine (μ.iid (Fin m)).ex_congr fun y => ?_
  have views (j) : (splice i w x y j).1 = (splice i w (x.1, 0) y j).1 := by unfold splice; split_ifs <;> rfl
  have bits (j) : (splice i w x y j).2 = (if j = ⟨i, inside⟩ then x.2 else 0) + (splice i w (x.1, 0) y j).2 := by
    simp only [splice, Fin.ext_iff]
    split_ifs <;> first | omega | simp
  simp only [guessesXor, views, bits, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  exact Law.pr_congr (A _) fun _ => sub_eq_iff_eq_add

theorem Robust.predicts {μ : Law (X × F2)} {A : (Fin m → X) → Law F2} {ε γ : ℝ} {i M : ℕ} {w : Fin m → X × F2}
    (h : Robust μ (1 / 2 + ε) γ (guessesXor A) i w) (inside : i < m) (pos : 0 < M) (hε : 0 < ε) :
    1 - γ - 1 / M / ε ≤ success (fun x => majority (vote μ A i w x) M) μ := by
  classical
  simp only [Robust, ← pr_vote μ A inside] at h
  have point (x : X × F2) : (if 1 / 2 + ε < (vote μ A i w x.1).pr (· = x.2) then 1 else 0) - 1 / M / ε ≤
      (majority (vote μ A i w x.1) M).pr (· = x.2) := by
    split_ifs with biased
    · linarith [Law.pr_not _ _ ▸ pr_majority_ne pos hε biased]
    · exact (sub_nonpos.2 (by positivity)).trans (Law.pr_nonneg ..)
  have mean := μ.ex_mono point
  rw [Law.ex_sub, Law.ex_const, ← Law.pr_eq] at mean
  exact (sub_le_sub_right h.le _).trans mean

end

/-! ## The lemma -/

variable {X : ℕ → Type} [∀ t, Coded (X t)] {π : Power} {q : ℕ → ℕ} {μ : ∀ t, Law (X t × F2)}

theorem negligible_all_survive (pos : ∀ t, 0 < q t) : Negligible fun t => (1 - 1 / (4 * q t : ℕ) : ℝ) ^ (t * q t) := by
  have geometric : Negligible fun t => Real.exp (-(1 / 4)) ^ t := fun c =>
    tendsto_pow_const_mul_const_pow_of_lt_one c (Real.exp_nonneg _) (by simp)
  refine geometric.of_le (.of_forall fun t => ?_)
  have := pos t
  have le : (1 / (4 * q t : ℕ) : ℝ) ≤ 1 := (one_div _).trans_le (Nat.cast_inv_le_one _)
  rw [abs_of_nonneg (pow_nonneg (sub_nonneg.2 le) _), ← Real.exp_nat_mul]
  exact (Real.one_sub_pow_le_exp_neg_mul le _).trans_eq (congrArg Real.exp (by push_cast; field_simp))

/-- No algorithm guesses the XOR with a noticeable advantage. -/
theorem Hard.success_xor (hard : Hard π q μ) (hq : PTime enc q) (pos : ∀ t, 0 < q t) (hμ : Sample enc μ π)
    (A : ∀ t, (Fin (t * q t) → X t) → Law F2)
    (hA : Sample (ext enc fun t => Fin (t * q t) → X t) (fun x => A x.1 x.2) π) (c : ℕ) :
    ∀ᶠ t in atTop, success (A t) (xorOfCopies (μ t) (t * q t)) ≤ 1 / 2 + 1 / t ^ c := by
  let predictor (t i : ℕ) (w : Fin (t * q t) → X t × F2) (x : X t) := majority (vote (μ t) (A t) i w x) (8 * q t * t ^ c)
  let good (t i : ℕ) : ℝ := ((μ t).iid _).pr fun w => 1 - 1 / (2 * q t) ≤ success (predictor t i w) (μ t)
  have guessed := hard.negligible_good_advice hq pos hμ
    (fun t => (unif (Str (Nat.clog 2 (t * q t)))).prod ((μ t).iid (Fin (t * q t)))) (fun t z => predictor t (num z.1) z.2)
    (by relative) (by simp only [predictor, majority, tally, vote, splice]; relative)
  have rare : Negligible fun t => ∑ i ∈ range (t * q t), good t i := by
    refine negligible_of_le_mul (fun t => 2 ^ Nat.clog 2 (t * q t)) guessed
      (fun _ => sum_nonneg fun _ _ => Law.pr_nonneg ..) fun t => ?_
    rw [Law.pr_prod, ex_unif_num _ (good t), Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_pow_clog one_lt_two _)) fun _ _ _ => Law.pr_nonneg ..
  filter_upwards [(((negligible_all_survive pos).add rare).poly_mul (.const 2)).abs_le_inv_pow c, eventually_gt_atTop 0]
    with t small large
  have := pos t
  have one : (1 : ℝ) ≤ (4 * q t : ℕ) := Nat.one_le_cast.2 (by omega)
  have bound := ex_le_add_robust (μ t) (ξ := 1 / 2 + 1 / t ^ c / 2) (γ := 1 / (4 * q t : ℕ)) (by positivity)
    (div_le_one_of_le₀ one (by positivity)) (guessesXor (A t)) fun _ => Law.pr_le_one ..
  have predicts : ∑ i ∈ range (t * q t),
      ((μ t).iid _).pr (Robust (μ t) (1 / 2 + 1 / t ^ c / 2) (1 / (4 * q t : ℕ)) (guessesXor (A t)) i) ≤
      ∑ i ∈ range (t * q t), good t i :=
    sum_le_sum fun i hi => Law.pr_mono _ fun w robust =>
      le_of_eq_of_le (by push_cast; field_simp; ring) (robust.predicts (mem_range.1 hi) (by positivity) (by positivity))
  replace small := (le_abs_self _).trans small
  rw [Nat.cast_ofNat] at small
  exact bound.trans (by linarith)

/-- A bit that cannot be guessed looks uniform. -/
theorem HiddenBit.of_success (h : ∀ A : ∀ t, X t → Law F2, Sample (ext enc X) (fun x => A x.1 x.2) π →
    ∀ c : ℕ, ∀ᶠ t in atTop, success (A t) (μ t) ≤ 1 / 2 + 1 / t ^ c) : HiddenBit π μ := by
  refine fun D hD => negligible_def.2 fun c => ?_
  let guess (σ : F2) (t : ℕ) (x : X t) : Law F2 := (unif F2).bind fun u => (D t (x, u)).map fun d => u + d + σ
  have bound (σ : F2) := h (guess σ) (by simp only [guess]; relative) c
  filter_upwards [bound 0, bound 1] with t zero one
  have point (σ : F2) (x : X t × F2) : (guess σ t x.1).pr (· = x.2) =
      1 / 2 + (if σ = 1 then 1 else -1) * ((D t x).pr (· = 1) - (unif F2).ex fun u => (D t (x.1, u)).pr (· = 1)) := by
    have outcome (u : F2) : ((D t (x.1, u)).pr fun d => u + d + σ = x.2) =
        if u + 1 + σ = x.2 then (D t (x.1, u)).pr (· = 1) else 1 - (D t (x.1, u)).pr (· = 1) := by
      rw [← Law.pr_not]
      generalize x.2 = b
      split_ifs with same <;> exact Law.pr_congr _ fun d => by revert u σ b d; decide
    obtain ⟨x, b⟩ := x
    simp only [guess, Law.pr_bind, Law.pr_map, outcome, ex_unif_F2]
    rcases F2.eq_zero_or_one σ with rfl | rfl <;> rcases F2.eq_zero_or_one b with rfl | rfl <;> simp +decide <;> ring
  simp only [success, point, Law.ex_add, Law.ex_const, Law.ex_const_mul, Law.ex_sub, zero_ne_one, ite_true, ite_false]
    at zero one
  simp only [advantage, abs_abs, Law.pr_bind, Law.ex_prod, Law.ex_map]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Lemma 5.5.** If every adversary gets a bit wrong with probability `1 / q`, then the XOR of `t q` copies looks
uniform. -/
theorem Hard.xor (hard : Hard π q μ) (hq : PTime enc q) (pos : ∀ t, 0 < q t) (hμ : Sample enc μ π) :
    HiddenBit π fun t => xorOfCopies (μ t) (t * q t) := .of_success (hard.success_xor hq pos hμ)

end WhiteBox
