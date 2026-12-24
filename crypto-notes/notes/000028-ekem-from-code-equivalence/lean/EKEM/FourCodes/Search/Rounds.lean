import EKEM.FourCodes.Search.RatioTest
import Shared.Probability.MarkovChain

/-! # Testing random guesses until one passes

For each of `r` coordinates in turn, the search tests uniform guesses until one passes. A round reads one bit, whose law
`ν i g` depends on the coordinate and the guess. The paper bounds the number of tests and their total length by
Chebyshev's inequality. Here one potential shrinks by a constant factor in every round, and another bounds the chance
that a wrong guess passes. -/

noncomputable section
namespace EKEM
open Real Function

/-- The drift of a potential along a Markov chain. -/
theorem ex_steps_le {S : Type} {K : S → Law S} {f : S → ℝ} {ρ e : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (he : 0 ≤ e)
    (h : ∀ s, (K s).ex f ≤ ρ * f s + e) (s : S) (k : ℕ) : (Law.steps (.pure s) K k).ex f ≤ ρ ^ k * f s + k * e := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ((Law.steps (.pure s) K k).ex_mono h).trans ?_
    rw [Law.ex_add, Law.ex_const_mul, Law.ex_const, pow_succ, Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_left ih hρ, mul_le_of_le_one_left (mul_nonneg k.cast_nonneg he) hρ']

namespace Search
variable (T : RatioTest) {r : ℕ} {Γ : Type} [Finite Γ] [Nonempty Γ]

/-- The current coordinate, the latest guess for each coordinate, and the state of the current test. The search is over
when the coordinate is `r`. -/
abbrev State (r : ℕ) (Γ : Type) : Type := Fin (r + 1) × (Fin (r + 1) → Γ) × T.State

/-- The state after the bit `b`. If the test ends, the next guess is `g`. -/
def next (s : State T r Γ) (b : Bool) (g : Γ) : State T r Γ :=
  if s.1 = .last r then s else
    (T.step s.2.2 b).elim (fun t => (s.1, s.2.1, t)) fun passed =>
      let i := if passed then s.1 + 1 else s.1
      (i, update s.2.1 i g, T.start)

def round (ν : Fin (r + 1) → Γ → Law Bool) (s : State T r Γ) : Law (State T r Γ) :=
  (ν s.1 (s.2.1 s.1)).bind fun b => (unif Γ).map (next T s b)

variable {T} {ν : Fin (r + 1) → Γ → Law Bool}

/-- If a coordinate is expected to take at most `1 / p` rounds, then little more than `r / p` rounds suffice. -/
theorem finishes {p : ℝ} (hp : 0 ≤ p) {bound : Fin (r + 1) → Γ → ℝ}
    (test : ∀ i g, T.Expects (ν i g) p (if · = false then 1 else 0) 1.01 (bound i g))
    (mean : ∀ i, (unif Γ).ex (bound i) ≤ 1) (s : State T r Γ) (k : ℕ) :
    (Law.steps (.pure s) (round T ν) k).pr (·.1 ≠ .last r) ≤ exp ((r + 2) / 50 - k * p / 51.01) := by
  choose φ start spec using test
  let V (s : State T r Γ) : ℝ :=
    if s.1 = .last r then 0 else exp ((r - s.1.val) / 50) * (1 + φ s.1 (s.2.1 s.1) s.2.2 / 50)
  have nonneg (s : State T r Γ) : 0 ≤ exp ((r - s.1.val) / 50) * (1 + φ s.1 (s.2.1 s.1) s.2.2 / 50) := by
    have := (spec s.1 (s.2.1 s.1) s.2.2).1
    positivity
  have V_le (s) : V s ≤ exp ((r - s.1.val) / 50) * (1 + φ s.1 (s.2.1 s.1) s.2.2 / 50) := by
    simp only [V]; split_ifs; exacts [nonneg s, le_rfl]
  have fresh (i gs) : ((unif Γ).ex fun g => V (i, update gs i g, T.start)) ≤ exp ((r - i.val) / 50) * (1 + 1 / 50) := by
    refine (Law.ex_mono _ fun g => V_le _).trans ?_
    simp only [update_self, Law.ex_const_mul, Law.ex_add, Law.ex_const, Law.ex_div_const]
    gcongr
    exact (Law.ex_mono _ (start i)).trans (mean i)
  have rate : 0 ≤ p / 51.01 := by positivity
  have shrinks (s) : (round T ν s).ex V ≤ exp (-(p / 51.01)) * V s + 0 := by
    obtain ⟨i, gs, t⟩ := s
    by_cases finished : i = .last r
    · simp [round, next, finished, V]
    obtain ⟨low, high, drift⟩ := spec i (gs i) t
    have each (b) : ((unif Γ).ex fun g => V (next T (i, gs, t) b g)) ≤
        exp ((r - i.val) / 50) * (1 + (T.step t b).elim (φ i (gs i)) (if · = false then 1 else 0) / 50) := by
      simp only [next, ite_eq_right finished]
      rcases T.step t b with t' | _ | _
      · simpa only [Sum.elim_inl, Law.ex_const] using V_le (i, gs, t')
      · exact fresh i gs
      · refine (fresh (i + 1) gs).trans ((mul_le_mul_of_nonneg_left
          ((add_comm _ _).trans_le (add_one_le_exp _)) (exp_pos _).le).trans_eq ?_)
        rw [← exp_add, Fin.val_add_one, ite_eq_right finished]
        simp
        ring
    refine ((ν i (gs i)).ex_mono each).trans ?_
    simp only [V, ite_eq_right finished, Law.ex_const_mul, Law.ex_add, Law.ex_const, Law.ex_div_const, add_zero]
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    have scale : p / 51.01 * 51.01 = p := div_mul_cancel₀ p (by norm_num)
    generalize p / 51.01 = q at rate scale ⊢
    linarith [mul_le_mul_of_nonneg_right (add_one_le_exp (-q)) (show 0 ≤ 1 + φ i (gs i) t / 50 by positivity),
      mul_le_mul_of_nonneg_left high rate]
  have above (s : State T r Γ) (h : s.1 ≠ .last r) : 1 ≤ V s := by
    have : (s.1.val : ℝ) ≤ r := by exact_mod_cast s.1.is_le
    simp only [V, ite_eq_right h]
    exact one_le_mul_of_one_le_of_one_le (one_le_exp (by linarith)) (by linarith [(spec s.1 (s.2.1 s.1) s.2.2).1])
  have first : V s ≤ exp (r / 50) * exp (2 / 50) := (V_le s).trans <| by
    obtain ⟨low, high, -⟩ := spec s.1 (s.2.1 s.1) s.2.2
    exact mul_le_mul (exp_le_exp.2 (by linarith [s.1.val.cast_nonneg (α := ℝ)]))
      (by linarith [add_one_le_exp (2 / 50)]) (by linarith) (exp_pos _).le
  calc _ ≤ (Law.steps (.pure s) (round T ν) k).ex V :=
        Law.pr_le_ex _ (fun s => by simp only [V]; split_ifs; exacts [le_rfl, nonneg s]) above
    _ ≤ exp (-(p / 51.01)) ^ k * V s + k * 0 :=
        ex_steps_le (exp_pos _).le (exp_le_one_iff.2 (neg_nonpos.2 rate)) le_rfl shrinks s k
    _ ≤ exp (-(p / 51.01)) ^ k * (exp (r / 50) * exp (2 / 50)) + k * 0 := by gcongr
    _ = _ := by
        rw [mul_zero, add_zero, ← exp_nat_mul, ← exp_add, ← exp_add]
        congr 1
        ring

/-- If a wrong guess passes with probability at most `e`, then in `k` rounds none passes, except with probability about
`k e`. -/
theorem errs {e : ℝ} (he : 0 ≤ e) {Right : Fin (r + 1) → Γ → Prop} (test : ∀ i g, ¬ Right i g → T.Gives (ν i g) true e)
    (gs : Fin (r + 1) → Γ) (k : ℕ) :
    ((Law.steps (.pure (0, gs, T.start)) (round T ν) k).pr fun s => ∃ i < s.1, ¬ Right i (s.2.1 i)) ≤
      (k + 1) * e := by
  classical
  have risk (i g) : T.Expects (ν i g) 0 (fun v => if v ∧ ¬ Right i g then 1 else 0) 1 e := by
    by_cases h : Right i g
    · exact T.expects_of_potential (fun _ _ => 0) he (by simp [h])
    · simpa only [h, not_false_iff, and_true] using test i g h
  choose φ start spec using risk
  let V (s : State T r Γ) : ℝ := if ∃ i < s.1, ¬ Right i (s.2.1 i) then 1 else φ s.1 (s.2.1 s.1) s.2.2
  have grows (s) : (round T ν s).ex V ≤ 1 * V s + e := by
    obtain ⟨i, gs, t⟩ := s
    by_cases finished : i = .last r
    · simp [round, next, finished, he]
    by_cases wrong : ∃ j < i, ¬ Right j (gs j)
    · refine (Law.ex_le_const _ (c := 1) fun s => ?_).trans (by simp only [V, ite_eq_left wrong]; linarith)
      simp only [V]; split_ifs; exacts [le_rfl, (spec _ _ _).2.1]
    have each (b g) : V (next T (i, gs, t) b g) ≤
        (T.step t b).elim (φ i (gs i)) (fun v : Bool => if v ∧ ¬ Right i (gs i) then 1 else 0) + e := by
      have succ : (i + 1).val = i.val + 1 := by rw [Fin.val_add_one, ite_eq_right finished]
      simp only [next, ite_eq_right finished]
      rcases T.step t b with t' | _ | _
      · exact (ite_eq_right wrong).trans_le (le_add_of_nonneg_right he)
      · refine (ite_eq_right ?_).trans_le (by simpa using start i g)
        exact fun ⟨j, lt, h⟩ => wrong ⟨j, lt, by simpa [(show j < i from lt).ne] using h⟩
      by_cases right : Right i (gs i)
      · refine (ite_eq_right ?_).trans_le (by simpa [right] using start (i + 1) g)
        rintro ⟨j, (lt : j < i + 1), (h : ¬ Right j (update gs (i + 1) g j))⟩
        rw [update_of_ne lt.ne] at h
        exact wrong ⟨j, lt_of_le_of_ne (by rw [Fin.lt_def] at lt; rw [Fin.le_def]; omega) fun eq => h (eq ▸ right), h⟩
      · refine le_trans (b := 1) ?_ (by simp [right, he])
        simp only [V]; split_ifs; exacts [le_rfl, (spec _ _ _).2.1]
    refine ((ν i (gs i)).ex_mono fun b => (unif Γ).ex_le_const (each b)).trans ?_
    simp only [V, ite_eq_right wrong, Law.ex_add, Law.ex_const]
    linarith [(spec i (gs i) t).2.2]
  refine (Law.pr_le_ex _ (φ := V) (fun s => ?_) fun s h => (ite_eq_left h).ge).trans
    ((ex_steps_le zero_le_one le_rfl he grows _ k).trans ?_)
  · simp only [V]; split_ifs; exacts [zero_le_one, (spec _ _ _).1]
  · have : V (0, gs, T.start) ≤ e := (ite_eq_right (by simp)).trans_le (start _ _)
    rw [one_pow]
    linarith

end Search

end EKEM
