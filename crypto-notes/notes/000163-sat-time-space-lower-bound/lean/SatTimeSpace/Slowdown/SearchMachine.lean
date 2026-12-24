import SatTimeSpace.Background.PolynomialTime.Decoding
import SatTimeSpace.Slowdown.Hypothesis
import SatTimeSpace.Slowdown.BinarySearch
/-!
# The machine that carries out the search

In each round it runs the supposed algorithm on two formulas, and computes a clause when it is read.
-/
namespace SatTimeSpace.BinarySearch

/-- The configurations of a machine may be data of any type, and need to be short only on the runs
that matter. -/
theorem exists_machine {α σ : Type} [Enc α] [Enc σ] [Data σ] (start : α → σ) (addr : α → σ → ℕ)
    (step : α → σ → Bool → σ) (ans : α → σ → Bool) (clock S : α → ℕ) (hstart : PolyTime start)
    (haddr : PolyTime2 addr) (hstep : PolyTime3 step) (hans : PolyTime2 ans) (hclock : Small clock)
    (hS : Small S) :
    ∃ M : Machine α, M.clock = clock ∧ ∀ (p : α) (X : ℕ → Bool),
      (∀ t, sz ((fun s => step p s (X (addr p s)))^[t] (start p)) ≤ S p) → ∀ t,
        M.ans p (M.run p X t) = ans p ((fun s => step p s (X (addr p s)))^[t] (start p)) := by
  let cut (p : α) (s : σ) : Tree := if sz s ≤ S p then enc s else .nil
  have cut_le (p s) : sz (cut p s) ≤ S p := by
    dsimp only [cut]
    split
    · exact (Data.sz_eq s).symm.trans_le ‹_›
    · exact Nat.zero_le _
  let M : Machine α :=
    { start p := cut p (start p)
      addr p C := addr p (Data.dec C)
      step p C b := cut p (step p (Data.dec C) b)
      ans p C := ans p (Data.dec C)
      clock, size := S, clock_small := hclock, size_small := hS
      start_pt := by dsimp only [cut]; pt
      addr_pt := by pt
      step_pt := by dsimp only [cut]; pt
      ans_pt := by pt
      start_le _ := cut_le _ _
      step_le _ _ _ := cut_le _ _ }
  refine ⟨M, rfl, fun p X short t => ?_⟩
  have follows : M.run p X t = enc ((fun s => step p s (X (addr p s)))^[t] (start p)) := by
    induction t with
    | zero => exact ite_eq_left (short 0)
    | succ t ih =>
      have fits := short (t + 1)
      rw [Machine.run, Function.iterate_succ_apply', ← Machine.run, ih]
      rw [Function.iterate_succ_apply'] at fits ⊢
      simp only [M, cut, Data.dec_enc, ite_eq_left fits]
  exact congrArg (ans p) ((congrArg Data.dec follows).trans (Data.dec_enc _))

/-! ## Rounds of T steps -/

/-- The round, the answers so far, the number of steps made in this round, and the configuration of
the algorithm. -/
abbrev State := ℕ × ℕ × ℕ × Tree

/-- Go on to the configuration `C`, or after `T` steps record the answer and begin the next round. -/
def advance (x T : ℕ) (start : Tree) (s : State) (C : Tree) (answer : Bool) : State :=
  if x < s.1 then s else if s.2.2.1 < T then (s.1, s.2.1, s.2.2.1 + 1, C)
  else (s.1 + 1, 2 * s.2.1 + answer.toNat, 0, start)

@[pt] theorem advance_pt {α : Type} [Enc α] {x T : α → ℕ} {start C : α → Tree} {s : α → State}
    {a : α → Bool} (hx : PolyTime x) (hT : PolyTime T) (hstart : PolyTime start) (hs : PolyTime s)
    (hC : PolyTime C) (ha : PolyTime a) :
    PolyTime fun z => advance (x z) (T z) (start z) (s z) (C z) (a z) := by
  unfold advance; pt

/-- The state after `t` steps, if `step r pre` is a step of the algorithm in round `r`. -/
def search (x T : ℕ) (start : Tree) (step : ℕ → ℕ → Tree → Tree) (ans : Tree → Bool)
    (t : ℕ) : State :=
  (fun s => advance x T start s (step s.1 s.2.1 s.2.2.2) (ans s.2.2.2))^[t] (0, 0, 0, start)

section
variable {x T : ℕ} {start : Tree} {step : ℕ → ℕ → Tree → Tree} {ans : Tree → Bool}

theorem search_succ {t : ℕ} {s : State} (now : search x T start step ans t = s) :
    search x T start step ans (t + 1) = advance x T start s (step s.1 s.2.1 s.2.2.2) (ans s.2.2.2) :=
  now ▸ Function.iterate_succ_apply' ..

/-- After x + 1 rounds the state holds all the answers. -/
theorem search_ends {t : ℕ} (late : (T + 1) * (x + 1) ≤ t) :
    search x T start step ans t =
      (x + 1, answers (fun r pre => ans ((step r pre)^[T] start)) (x + 1), 0, start) := by
  have rounds (r) (hr : r ≤ x + 1) : search x T start step ans ((T + 1) * r) =
      (r, answers (fun r pre => ans ((step r pre)^[T] start)) r, 0, start) := by
    induction r with
    | zero => rfl
    | succ r ih =>
      have begun := ih (by omega)
      have running : ¬ x < r := by omega
      rw [answers]
      generalize answers _ r = pre at begun ⊢
      have within (j) (hj : j ≤ T) :
          search x T start step ans ((T + 1) * r + j) = (r, pre, j, (step r pre)^[j] start) := by
        induction j with
        | zero => exact begun
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          exact (search_succ (ih (by omega))).trans ((ite_eq_right running).trans (ite_eq_left hj))
      exact (search_succ (within T le_rfl)).trans ((ite_eq_right running).trans (ite_eq_right (lt_irrefl T)))
  induction late with
  | refl => exact rounds _ le_rfl
  | step _ ih => exact (search_succ ih).trans (ite_eq_left x.lt_succ_self)

theorem search_short {k S : ℕ} (first : sz start ≤ S) (later : ∀ r pre C, sz (step r pre C) ≤ S)
    (t : ℕ) : sz (search x (2 ^ k) start step ans t) ≤ 4 * x + 2 * k + S + 9 := by
  obtain ⟨r, pre, j, C, now, round, spelled, steps, fits⟩ : ∃ r pre j C,
      search x (2 ^ k) start step ans t = (r, pre, j, C) ∧
        r ≤ x + 1 ∧ pre < 2 ^ r ∧ j ≤ 2 ^ k ∧ sz C ≤ S := by
    induction t with
    | zero => exact ⟨_, _, _, _, rfl, Nat.zero_le _, Nat.one_pos, Nat.zero_le _, first⟩
    | succ t ih =>
      obtain ⟨r, pre, j, C, now, bounds⟩ := ih
      have := Bool.toNat_le (ans C)
      rw [search_succ now]
      dsimp only [advance]
      split_ifs with finished busy
      · exact ⟨_, _, _, _, rfl, bounds⟩
      · exact ⟨_, _, _, _, rfl, bounds.1, bounds.2.1, busy, later _ _ _⟩
      · exact ⟨_, _, _, _, rfl, by omega, by rw [Nat.pow_succ]; omega, Nat.zero_le _, first⟩
  have := sz_nat_le_self r
  have := sz_nat_le spelled
  have := sz_nat_le (steps.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_add_one k)))
  simp only [now, sz_pair]
  omega

end

/-- **Lemma 6.8, for x + 1 rounds.** Let the formulas of each round have 2^λ clauses, each computed
from one bit of the input. A machine with short configurations runs the algorithm on them in time
about 2^(c λ), and gives its last answer. -/
theorem exists_search_machine {α : Type} [Enc α] {c : ℚ} (W : Algorithm c) {g : α → Tree}
    {x la : α → ℕ} {addr : α × ℕ × ℕ × Bool → ℕ → ℕ}
    {clause : α × ℕ × ℕ × Bool → ℕ → Bool → Clause} (hg : PolyTime g) (hx : Small x)
    (hla : Small la) (haddr : PolyTime2 addr) (hclause : PolyTime3 clause) :
    ∃ M : Machine α, ((fun p => (M.clock p : ℚ)) ≼ fun p => c * (la p : ℚ)) ∧
      ∀ p X T, 2 ^ M.clock p ≤ T → (M.ans p (M.run p X T) = true ↔
        answers (fun r pre => W.answer (g p) (la p) fun b i =>
          clause (p, r, pre, b) i (X (addr (p, r, pre, b) i))) (x p + 1) % 2 = 1) := by
  obtain ⟨w, hw, parameter⟩ : ∃ w : α → Tree × Unary, PolyTime w ∧ w = fun p => (g p, ⟨la p⟩) :=
    ⟨_, hg.pair (PolyTime.unary hla), rfl⟩
  have := W.start_pt
  have := W.ask_pt
  have := W.step_pt
  have := W.ans_pt
  have := W.clock_small
  have := W.size_small
  obtain ⟨M, clock, follows⟩ := exists_machine (σ := State) (fun p => (0, 0, 0, W.start (w p)))
    (fun p s => addr (p, s.1, s.2.1, (W.ask (w p) s.2.2.2).1) (W.ask (w p) s.2.2.2).2)
    (fun p s b =>
      letI asked := W.ask (w p) s.2.2.2
      advance (x p) (2 ^ W.clock (w p)) (W.start (w p)) s
        (W.step (w p) s.2.2.2 (clause (p, s.1, s.2.1, asked.1) asked.2 b)) (W.ans (w p) s.2.2.2))
    (fun _ s => decide (s.2.1 % 2 = 1)) (fun p => W.clock (w p) + 1 + ((x p + 1).log2 + 1))
    (fun p => 4 * x p + 2 * W.clock (w p) + W.size (w p) + 9)
    (by pt) (by pt) (by pt) (by pt) (by pt) (by pt)
  subst parameter
  refine ⟨M, .trans (LogLe.of_rat 0 2 fun p => ?_) <|
    ((W.clock_le.comp hw).add (LogLe.log2 (hx.poly.add (Poly.const (c := 1))))).trans
      (LogLe.of_le fun p => (add_zero _).le), fun p X T long => ?_⟩
  · simp only [clock]; push_cast; linarith
  have enough : (2 ^ W.clock (g p, ⟨la p⟩) + 1) * (x p + 1) ≤ T := by
    simp only [clock, Nat.pow_add 2 (_ + 1)] at long
    exact (Nat.mul_le_mul (Nat.pow_lt_pow_right (by decide) (Nat.lt_add_one _))
      Nat.lt_log2_self.le).trans long
  let step (r pre : ℕ) (C : Tree) : Tree :=
    letI asked := W.ask (g p, ⟨la p⟩) C
    W.step (g p, ⟨la p⟩) C
      (clause (p, r, pre, asked.1) asked.2 (X (addr (p, r, pre, asked.1) asked.2)))
  have answered := (follows p X (search_short (x := x p) (step := step) (ans := W.ans (g p, ⟨la p⟩))
    (W.start_le _) fun _ _ _ => W.step_le _ _ _) T).trans
    (congrArg (fun s : State => decide (s.2.1 % 2 = 1)) (search_ends (step := step) enough))
  rw [answered, decide_eq_true_iff]
  rfl

end SatTimeSpace.BinarySearch
