import OneWayHelp.Machines.Tactic
import OneWayHelp.Protocol.Estimates
import Shared.Probability.Sampling

/-!
# Hardness amplification for puzzles

Theorem 8.5 of the paper, due to Canetti, Halevi and Steiner. An adversary that solves `r` independent puzzles with
probability noticeably above `δʳ` yields a solver for one puzzle that succeeds with probability above `δ`. Only the
maker of a puzzle can check an answer.

The solver puts its puzzle in place `i` and fixed puzzles in the later places. It makes up the earlier puzzles itself,
again and again, until the adversary solves them all, and then trusts the answer in place `i`. The original proof finds
a good place and good later puzzles by estimating probabilities. We only show that random ones are good with noticeable
probability, which is enough for a reduction.
-/

noncomputable section
namespace OneWayHelp.Puzzles
open Complexity Cryptography Function

section Probability
variable {P W K : Type}

/-! ## Rejection sampling -/

/-- A try gives an answer, and says whether to trust it. We take the first trusted answer in `M` independent tries, or
`k₀` if there is none. -/
def firstTrusted (ν : Law (Bool × K)) (M : ℕ) (k₀ : K) : Law K :=
  (ν.iid (Fin M)).map fun tries => (((List.ofFn tries).find? fun t => t.1).getD (false, k₀)).2

/-- This gives a good answer about as often as conditioning on trust does. -/
theorem pr_le_mul_firstTrusted (ν : Law (Bool × K)) (good : K → Prop) {M : ℕ} (hM : 0 < M) (k₀ : K) :
    (ν.pr fun t => t.1 = true ∧ good t.2) ≤ ν.pr (·.1 = true) * (firstTrusted ν M k₀).pr good + 1 / M := by
  have close : (ν.cond (·.1 = true)).pr (good ·.2) ≤ (firstTrusted ν M k₀).pr good + (1 - ν.pr (·.1 = true)) ^ M := by
    simpa [firstTrusted] using (ν.close_iid_find? (·.1 = true) M (false, k₀)).symm.pr_le (good ·.2)
  have h0 := ν.pr_nonneg (·.1 = true)
  have h1 := ν.pr_le_one (·.1 = true)
  rw [← ν.pr_mul_pr_cond]
  generalize ν.pr (·.1 = true) = a at close h0 h1
  have rare : a * (1 - a) ^ M ≤ 1 / M := by
    grw [Real.one_sub_pow_le_inv h0 h1]
    field_simp
    linarith
  linarith [mul_le_mul_of_nonneg_left close h0]

/-! ## The solver

The law `μ` draws a puzzle together with what its maker keeps, and `ok` checks an answer. -/

variable (μ : Law (P × W)) (ok : (P × W) × K → Bool) {r : ℕ} (Adv : (Fin r → P) → Fin r → K)

/-- The probability that a randomized solver solves one puzzle. -/
def solveRate (S : P → Law K) : ℝ := μ.ex fun s => (S s.1).pr fun k => ok (s, k) = true

/-- The probability that the adversary solves all of `r` independent puzzles. -/
def solveAllRate : ℝ := (μ.iid (Fin r)).pr fun x => ∀ j, ok (x j, Adv (fun j => (x j).1) j) = true

/-- The puzzles `x` before place `i`, the puzzle `p` in that place, and the puzzles `z` after it. -/
def embed (x : Fin r → P × W) (i : Fin r) (p : P) (z : Fin r → P × W) : Fin r → P :=
  fun j => if j.val < i.val then (x j).1 else if j = i then p else (z j).1

/-- The solver with the place `i` and the later puzzles `z`. It makes `M` tries. -/
def solver (M : ℕ) (k₀ : K) (i : Fin r) (z : Fin r → P × W) (p : P) : Law K :=
  firstTrusted ((μ.iid (Fin r)).map fun x =>
    let answers := Adv (embed x i p z)
    let right := fun j => ok (x j, answers j)
    (decide (∀ j : Fin r, j.val < i.val → right j = true), answers i)) M k₀

/-- The probability that the adversary solves the first `i` puzzles, when the others are taken from `z`. -/
def prefixRate (i : ℕ) (z : Fin r → P × W) : ℝ :=
  (μ.iid (Fin r)).pr fun x => ∀ j : Fin r, j.val < i →
    ok (x j, Adv (fun j => if j.val < i then (x j).1 else (z j).1) j) = true

/-- To solve the first `i + 1` puzzles is to solve the first `i`, and then to do what the solver does. -/
theorem prefixRate_succ_le {M : ℕ} (hM : 0 < M) (k₀ : K) (i : Fin r) (z : Fin r → P × W) :
    prefixRate μ ok Adv (i + 1) z ≤ μ.ex fun s =>
      prefixRate μ ok Adv i (update z i s) * ((solver μ ok Adv M k₀ i z s.1).pr fun k => ok (s, k) = true) + 1 / M := by
  have before (x : Fin r → P × W) (s : P × W) :
      (fun j : Fin r => if j.val < i.val then (x j).1 else (update z i s j).1) = embed x i s.1 z :=
    funext fun j => by by_cases h : j = i <;> simp [embed, h]
  have after (x : Fin r → P × W) (s : P × W) :
      (fun j : Fin r => if j.val < i.val + 1 then (update x i s j).1 else (z j).1) = embed x i s.1 z := by
    funext j
    by_cases h : j = i
    · simp [embed, h]
    · have : j.val < i.val + 1 ↔ j.val < i.val := by have := Fin.val_ne_of_ne h; omega
      simp only [embed, this, update_of_ne h, h, ite_false]
  rw [prefixRate, Law.pr_pi_update _ i, ← Law.pr_prod _ _ fun w : (Fin r → P × W) × P × W => ∀ j : Fin r,
    j.val < i.val + 1 → ok (update w.1 i w.2 j,
      Adv (fun j => if j.val < i.val + 1 then (update w.1 i w.2 j).1 else (z j).1) j) = true, Law.pr_prod']
  refine μ.ex_mono fun s => ?_
  simp only [prefixRate, before, after]
  have tries := pr_le_mul_firstTrusted ((μ.iid (Fin r)).map fun x =>
    (decide (∀ j : Fin r, j.val < i.val → ok (x j, Adv (embed x i s.1 z) j) = true), Adv (embed x i s.1 z) i))
    (fun k => ok (s, k) = true) hM k₀
  simp only [Law.pr_map, decide_eq_true_eq] at tries
  refine le_trans (Law.pr_mono _ fun x h => ⟨fun j lt => ?_, ?_⟩) tries
  · simpa only [update_of_ne (Fin.ne_of_val_ne lt.ne)] using h j (by omega)
  · simpa only [update_self] using h i (by omega)

/-- The excess of `prefixRate i` over `δⁱ` can grow, from one place to the next, only where the solver is good. -/
theorem excess_succ_le {M : ℕ} (hM : 0 < M) (k₀ : K) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (i : Fin r) :
    ((μ.iid (Fin r)).ex fun z => max (prefixRate μ ok Adv (i + 1) z - δ ^ (i.val + 1)) 0) ≤
      ((μ.iid (Fin r)).ex fun z => max (prefixRate μ ok Adv i z - δ ^ i.val) 0) +
        ((μ.iid (Fin r)).pr fun z => δ < solveRate μ ok (solver μ ok Adv M k₀ i z)) + 1 / M := by
  classical
  rw [Law.ex_pi_update _ i fun z => max (prefixRate μ ok Adv i z - δ ^ i.val) 0, Law.pr_eq, ← Law.ex_add,
    ← (μ.iid (Fin r)).ex_const (1 / M), ← Law.ex_add]
  refine Law.ex_mono _ fun z => ?_
  have step : prefixRate μ ok Adv (i + 1) z ≤ (μ.ex fun s => max (prefixRate μ ok Adv i (update z i s) - δ ^ i.val) 0) +
      δ ^ i.val * solveRate μ ok (solver μ ok Adv M k₀ i z) + 1 / M := by
    rw [solveRate, ← Law.ex_const_mul, ← Law.ex_add, ← μ.ex_const (1 / M), ← Law.ex_add]
    refine (prefixRate_succ_le μ ok Adv hM k₀ i z).trans (μ.ex_mono fun s => ?_)
    have split {a θ p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) : a * p ≤ max (a - θ) 0 + θ * p := by
      linarith [mul_le_mul (le_max_left (a - θ) 0) p1 p0 (le_max_right ..)]
    exact add_le_add (split (Law.pr_nonneg ..) (Law.pr_le_one ..)) le_rfl
  have excess : 0 ≤ μ.ex fun s => max (prefixRate μ ok Adv i (update z i s) - δ ^ i.val) 0 :=
    μ.ex_nonneg _ fun _ => le_max_right ..
  have tries : (0 : ℝ) ≤ 1 / M := by positivity
  have rate : solveRate μ ok (solver μ ok Adv M k₀ i z) ≤ 1 := μ.ex_le_const fun _ => Law.pr_le_one ..
  split_ifs with good <;> refine max_le ?_ (by linarith)
  · linarith [mul_le_mul_of_nonneg_left rate (pow_nonneg h0 i.val), pow_le_one₀ (n := i.val) h0 h1,
      pow_nonneg h0 (i.val + 1)]
  · rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left (not_lt.1 good) (pow_nonneg h0 i.val)]

/-- **Theorem 8.5.** For some place, random later puzzles make the solver good with noticeable probability. -/
theorem exists_good_solver [NeZero r] {M : ℕ} (hM : 0 < M) (k₀ : K) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ∃ i, solveAllRate μ ok Adv - δ ^ r - r / M ≤
      r * (μ.iid (Fin r)).pr fun z => δ < solveRate μ ok (solver μ ok Adv M k₀ i z) := by
  let excess (i : ℕ) : ℝ := (μ.iid (Fin r)).ex fun z => max (prefixRate μ ok Adv i z - δ ^ i) 0
  have first : excess 0 ≤ 0 := Law.ex_le_const _ fun z => by simp [prefixRate]
  have last : solveAllRate μ ok Adv - δ ^ r ≤ excess r :=
    Law.const_le_ex _ fun z => le_max_of_le_left (by simp [prefixRate, solveAllRate])
  refine (exists_large_step excess r).imp fun i large => ?_
  have step : excess (i + 1) ≤ excess i + _ + _ := excess_succ_le μ ok Adv hM k₀ h0 h1 i
  rw [div_eq_mul_one_div]
  linarith [mul_le_mul_of_nonneg_left step r.cast_nonneg]

end Probability

/-- The solver is efficient. -/
theorem oppt_solver {α Q A : Type} [Coded Q] [Coded A] {e : α → Tree} {O : α → Q → A} {P W K : α → Type}
    [∀ a, Coded (P a)] [∀ a, Coded (W a)] [∀ a, Coded (K a)] {μ : ∀ a, Law (P a × W a)}
    {ok : ∀ a, (P a × W a) × K a → Bool} {r M : α → ℕ} {Adv : ∀ a, (Fin (r a) → P a) → Fin (r a) → K a} {k₀ : ∀ a, K a}
    (hμ : OPPT e μ O) (hok : OTime (ext e fun a => (P a × W a) × K a) (fun p => ok p.1 p.2) fun p => O p.1)
    (hAdv : OTime (ext e fun a => Fin (r a) → P a) (fun p => Adv p.1 p.2) fun p => O p.1) (hr : PTime e r)
    (hM : PTime e M) (hk : PTime e k₀) :
    OPPT (ext (ext (ext e fun a => Fin (r a)) fun p => Fin (r p.1) → P p.1 × W p.1) fun p => P p.1.1)
      (fun p => solver (μ p.1.1.1) (ok p.1.1.1) (Adv p.1.1.1) (M p.1.1.1) (k₀ p.1.1.1) p.1.1.2 p.1.2 p.2)
      fun p => O p.1.1.1 := by
  oracletime

end OneWayHelp.Puzzles
