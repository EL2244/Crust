import Shared.Probability.Basic

/-! # Wald's sequential test

A test reads independent bits and adds `ξ b` to its score for each bit `b`. It passes as soon as the score is at least
31. It fails as soon as the score is at most `-A`, or after `M` bits. Each bound on a test is given by a potential, a
function of the state that does not grow on average, because potentials can be added up over a whole search. -/

noncomputable section
namespace EKEM
open Real

structure RatioTest where
  ξ : Bool → ℝ
  A : ℝ
  M : ℕ
  A_pos : 0 < A
  M_pos : 0 < M

namespace RatioTest
variable (T : RatioTest) {ν : Law Bool}

/-- The score after `p.1` ones and `p.2` zeros. -/
def score (p : ℕ × ℕ) : ℝ := p.1 * T.ξ true + p.2 * T.ξ false

def Undecided (p : ℕ × ℕ) : Prop := p.1 + p.2 < T.M ∧ -T.A < T.score p ∧ T.score p < 31

abbrev State : Type := {p // T.Undecided p}

def start : T.State := ⟨(0, 0), T.M_pos, by simp [score, T.A_pos]⟩

def count (p : ℕ × ℕ) (b : Bool) : ℕ × ℕ := if b then (p.1 + 1, p.2) else (p.1, p.2 + 1)

open Classical in
/-- The next state, or the verdict. -/
def step (s : T.State) (b : Bool) : T.State ⊕ Bool :=
  if h : T.Undecided (count s b) then .inl ⟨_, h⟩ else .inr (31 ≤ T.score (count s b))

/-- On bits drawn from `ν`, at `price` for each bit and `payoff v` for the verdict `v`, the test is expected to cost at
most `bound` from the start and at most `cap` from any state. -/
def Expects (ν : Law Bool) (price : ℝ) (payoff : Bool → ℝ) (cap bound : ℝ) : Prop :=
  ∃ φ : T.State → ℝ, φ T.start ≤ bound ∧
    ∀ s, 0 ≤ φ s ∧ φ s ≤ cap ∧ price + (ν.ex fun b => (T.step s b).elim φ payoff) ≤ φ s

/-- The test is expected to read at most `bound` bits. -/
abbrev Lasts (ν : Law Bool) (bound : ℝ) : Prop := T.Expects ν 1 (fun _ => 0) T.M bound

/-- The test gives the verdict `v` with probability at most `bound`. -/
abbrev Gives (ν : Law Bool) (v : Bool) (bound : ℝ) : Prop := T.Expects ν 0 (if · = v then 1 else 0) 1 bound

/-- A potential that depends on the score and the time. -/
theorem expects_of_potential {price cap bound : ℝ} {payoff : Bool → ℝ} (ψ : ℝ → ℝ → ℝ) (start : ψ 0 0 ≤ bound)
    (h : ∀ x t : ℝ, 0 ≤ t → t + 1 ≤ T.M → -T.A < x → x < 31 → 0 ≤ ψ x t ∧ ψ x t ≤ cap ∧
      price + (ν.ex fun b => ψ (x + T.ξ b) (t + 1)) ≤ ψ x t ∧
      (∀ b, 31 ≤ x + T.ξ b → payoff true ≤ ψ (x + T.ξ b) (t + 1)) ∧
      ∀ b, x + T.ξ b < 31 → x + T.ξ b ≤ -T.A ∨ t + 1 = T.M → payoff false ≤ ψ (x + T.ξ b) (t + 1)) :
    T.Expects ν price payoff cap bound := by
  refine ⟨fun s => ψ (T.score s) (s.1.1 + s.1.2 : ℕ), by simpa [RatioTest.start, score] using start, fun s => ?_⟩
  obtain ⟨low, high, drift, pass, fail⟩ :=
    h (T.score s) (s.1.1 + s.1.2 : ℕ) (Nat.cast_nonneg _) (by exact_mod_cast s.2.1) s.2.2.1 s.2.2.2
  refine ⟨low, high, le_trans (add_le_add le_rfl (ν.ex_mono fun b => ?_)) drift⟩
  have next : T.score (count s b) = T.score s + T.ξ b := by cases b <;> simp [count, score] <;> ring
  have time : (count s b).1 + (count s b).2 = s.1.1 + s.1.2 + 1 := by cases b <;> simp [count] <;> omega
  unfold step
  split_ifs with going
  · simp only [Sum.elim_inl, next, time, Nat.cast_succ, le_rfl]
  rw [next, Sum.elim_inr]
  rcases le_or_gt 31 (T.score s + T.ξ b) with above | below
  · simpa only [above, decide_true] using pass b above
  rw [decide_eq_false below.not_ge]
  refine fail b below (or_iff_not_imp_left.2 fun inside => ?_)
  have : ¬ s.1.1 + s.1.2 + 1 < T.M := fun lt =>
      going (by rw [Undecided, next, time]; exact ⟨lt, not_le.1 inside, below⟩)
  exact_mod_cast le_antisymm s.2.1 (not_lt.1 this)

theorem lasts_M (ν : Law Bool) : T.Lasts ν T.M :=
  T.expects_of_potential (fun _ t => T.M - t) (by simp) fun _ t _ _ _ _ =>
    ⟨by linarith, by linarith, by rw [Law.ex_const]; linarith, fun _ _ => by linarith, fun _ _ _ => by linarith⟩

theorem gives_one (ν : Law Bool) (v : Bool) : T.Gives ν v 1 :=
  T.expects_of_potential (fun _ _ => 1) le_rfl fun _ _ _ _ _ _ => by cases v <;> simp

/-- Wald's identity. The score falls by `D` on average and by at most `o` at a time. -/
theorem lasts_of_drift {D o : ℝ} (hD : 0 < D) (ho : 0 ≤ o) (drift : ν.ex T.ξ ≤ -D) (fall : ∀ b, -o ≤ T.ξ b)
    (long : (31 + T.A + o) / D ≤ T.M) : T.Lasts ν ((T.A + o) / D) := by
  refine T.expects_of_potential (fun x _ => (x + T.A + o) / D) (by simp) fun x _ _ _ low high => ?_
  have after (b) : 0 ≤ (x + T.ξ b + T.A + o) / D := div_nonneg (by linarith [fall b]) hD.le
  refine ⟨div_nonneg (by linarith) hD.le, le_trans (by gcongr) long, ?_, fun b _ => after b, fun b _ _ => after b⟩
  simp only [Law.ex_div_const, Law.ex_add, Law.ex_const]
  rw [le_div_iff₀ hD, add_mul, div_mul_cancel₀ _ hD.ne']
  linarith

/-- The maximal inequality for the supermartingale `exp score`. -/
theorem rarely_passes (h : (ν.ex fun b => exp (T.ξ b)) ≤ 1) : T.Gives ν true (exp (-31)) := by
  refine T.expects_of_potential (fun x _ => exp (x - 31)) (by simp) fun x _ _ _ _ high =>
    ⟨(exp_pos _).le, exp_le_one_iff.2 (by linarith), ?_, fun b hb => by simpa using hb,
      fun _ _ _ => by simpa using (exp_pos _).le⟩
  simp only [add_sub_right_comm x, exp_add, Law.ex_const_mul, zero_add]
  exact mul_le_of_le_one_right (exp_pos _).le h

/-- The maximal inequality for `exp (-score)`, and Markov's inequality for `exp (-score / 2)` at the time `M`. -/
theorem often_passes (h : (ν.ex fun b => exp (-T.ξ b)) ≤ 1)
    (h' : (ν.ex fun b => exp (-T.ξ b / 2)) ≤ exp (-(23 / T.M))) :
    T.Gives ν false (exp (-T.A) + exp (-(15 / 2))) := by
  have hM : (T.M : ℝ) ≠ 0 := by exact_mod_cast T.M_pos.ne'
  let ψ (x t : ℝ) := exp (-T.A - x) + exp ((31 - x) / 2 - 23 / T.M * (T.M - t))
  have pos (x t) : 0 ≤ min 1 (ψ x t) := le_min zero_le_one (by positivity)
  refine T.expects_of_potential (fun x t => min 1 (ψ x t)) ((min_le_right _ _).trans ?_) fun x t _ _ _ _ =>
    ⟨pos _ _, min_le_left _ _, ?_, fun _ _ => pos _ _, fun b below out => le_min le_rfl ?_⟩
  · norm_num [ψ, hM]
  · rw [zero_add]
    refine le_min (ν.ex_le_const fun _ => min_le_left _ _) ((ν.ex_mono fun _ => min_le_right _ _).trans ?_)
    have split (b) : ψ (x + T.ξ b) (t + 1) =
        exp (-T.A - x) * exp (-T.ξ b) + exp ((31 - x) / 2 - 23 / T.M * (T.M - (t + 1))) * exp (-T.ξ b / 2) := by
      simp only [ψ, ← exp_add]
      congr 2 <;> ring
    simp only [split, Law.ex_add, Law.ex_const_mul]
    refine add_le_add (mul_le_of_le_one_right (exp_pos _).le h) ((mul_le_mul_of_nonneg_left h' (exp_pos _).le).trans ?_)
    rw [← exp_add, exp_le_exp]
    linarith
  · rcases out with low | late
    · exact le_add_of_le_of_nonneg (one_le_exp (by linarith)) (exp_pos _).le
    · exact le_add_of_nonneg_of_le (exp_pos _).le (one_le_exp (by rw [late]; linarith))

end RatioTest

end EKEM
