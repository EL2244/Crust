import Shared.Complexity.WordRAM.Fast.Machine
import VariableDensity.Scheme.Time.Rejection
import VariableDensity.Scheme.Time.Tail

/-!
# A machine that tries until it accepts

The shared library compiles one attempt to a command that works on a heap and never frees a cell. There is no bound on the
number of attempts, while the memory of the word RAM is finite. So the machine clears the heap before each attempt.

The library describes a state by a tuple `A : Heap.Abs`, which is `⟨current value, stack, unread coins, output, cost⟩`.
`Heap.Models B x A s` says that `A` describes the state `s` on the input `x`, with values whose numbers are at most `B`.
`Heap.Sim B x c A A'` says that the command `c` leads from `A` to `A'`, if the cost stays within `B`.
-/

noncomputable section
namespace VariableDensity.RAM
open Complexity.WordRAM

variable {B j k n : ℕ} {x y r : List ℕ} {c : Cmd Heap.Name} {s s' : State Heap.Name} {A A' : Heap.Abs}

/-! ## A command does not see the clock -/

/-- The state `s`, reached `k` steps later. -/
def delay (s : State Heap.Name) (k : ℕ) : State Heap.Name := { s with time := k + s.time }

theorem eval_delay (k : ℕ) (e : Expr Heap.Name) : e.eval (delay s k) = e.eval s := by
  induction e <;> simp_all [delay]

theorem exec_delay (run : Exec B c s s') (k : ℕ) : Exec B c (delay s k) (delay s' k) := by
  induction run with
  | skip => exact .skip
  | set le => rw [← eval_delay k] at le ⊢; exact .set le
  | @put _ i e _ le => rw [← eval_delay k e] at le ⊢; rw [← eval_delay k i]; exact .put le
  | @draw _ _ s le => rw [← eval_delay k] at le ⊢; exact .draw (s := delay s k) le
  | print => rw [← eval_delay k]; exact .print
  | seq _ _ first second => exact .seq first second
  | yes test _ body => exact .yes (by rwa [eval_delay]) body
  | no test _ body => exact .no (by rwa [eval_delay]) body
  | done test => exact .done (by rwa [eval_delay])
  | again test _ _ body rest => exact .again (by rwa [eval_delay]) body rest

/-! ## The loop -/

/-- The state `s` holds the values `A`, and earlier attempts have taken time at most `k`. -/
def Holds (B : ℕ) (x : List ℕ) (A : Heap.Abs) (k : ℕ) (s : State Heap.Name) : Prop :=
  ∃ u, ∃ j ≤ k, Heap.Models B x A u ∧ s = delay u j

/-- Free all cells of the heap. -/
def clear : Cmd Heap.Name := .set .top (.const 0) ;; .set .cur (.const 0) ;; .set .stack (.const 0)

/-- The last attempt was rejected, or there has been none. -/
def rejected : Expr Heap.Name := (Heap.fst (.var .cur)).not

/-- Repeat the attempt `c` until it accepts, and print its candidate. -/
def untilAccepted (c : Cmd Heap.Name) : Cmd Heap.Name :=
  .while rejected (clear ;; c) ;; .set .cur (Heap.snd (.var .cur)) ;; Heap.write

theorem Holds.sim (h : Holds B x A k s) (sim : Heap.Sim B x c A A') (room : A'.cost ≤ B) :
    c.Ends (2 * B) s (Holds B x A' k) := by
  obtain ⟨u, j, le, models, rfl⟩ := h
  obtain ⟨u', run, models'⟩ := sim.2 room u models
  exact ⟨_, exec_delay run j, u', j, le, models', rfl⟩

theorem Holds.clear_ends (h : Holds B x A k s) :
    clear.Ends (2 * B) s.tick (Holds B x ⟨.num 0, .num 0, A.stream, A.output, 0⟩ (k + (A.cost + 1))) := by
  obtain ⟨u, j, le, models, rfl⟩ := h
  simp only [clear, Cmd.ends_seq, Cmd.ends_set, Expr.eval, Nat.zero_le, true_and]
  exact ⟨{ ((u.set .top 0).set .cur 0).set .stack 0 with time := 0 }, j + u.time + 1, by have := models.time; omega,
    ⟨⟨rfl, B.zero_le⟩, ⟨rfl, B.zero_le⟩, models.input, models.stream, models.output, le_rfl, le_rfl⟩, rfl⟩

theorem Holds.accepted_iff (h : Holds B x A k s) {z : Bool × List ℕ} (rep : Rep z A.cur) :
    rejected.eval s = 0 ↔ z.1 = true := by
  obtain ⟨u, j, -, models, rfl⟩ := h
  simp [rejected, eval_delay, (Heap.denotes_cur.fst u models).eq_zero, rep_scalar.1 rep.1]

/-- Let `c` carry out the attempt `D` in time `n`. If one of the next `k` attempts is accepted, then the loop prints its
candidate in time about `k n`. -/
theorem Holds.untilAccepted_ends {D : Coins (Bool × List ℕ)} {z : Bool × List ℕ} {v : Val}
    (attempt : ∀ r, ∃ v, Rep (D.run r).1 v ∧ Heap.Sim B x c ⟨.num 0, .num 0, r, [], 0⟩ ⟨v, .num 0, (D.run r).2, [], n⟩)
    (room : n + y.length ≤ B) (h : Holds B x ⟨v, .num 0, r, [], n⟩ j s) (rep : Rep z v)
    (result : ((retry D k z).run r).1 = (true, y)) :
    (untilAccepted c).Ends (2 * B) s fun s' => s'.output = y ∧ s'.time ≤ j + k * (n + 1) + (n + y.length) := by
  induction k using Nat.strong_induction_on generalizing z v r j s with
  | _ k ih =>
    rw [untilAccepted, Cmd.ends_seq]
    match k, z with
    | k, (true, y') =>
      obtain rfl : y' = y := by simpa [retry, Coins.run] using result
      have candidate : Heap.Denotes B x ⟨v, .num 0, r, [], n⟩ _ v.snd := Heap.denotes_cur.snd
      rw [rep_nats.1 rep.2] at candidate
      refine ⟨s, .done ((h.accepted_iff rep).2 rfl), (h.sim (candidate.setCur.seq (Heap.sim_write ..)) room).mono ?_⟩
      rintro _ ⟨u, i, le, models, rfl⟩
      exact ⟨models.output, Nat.add_le_add (le.trans (Nat.le_add_right ..)) models.time⟩
    | 0, (false, _) => cases result
    | k + 1, (false, _) =>
      rw [retry, Coins.run_bind] at result
      obtain ⟨v', rep', sim⟩ := attempt r
      obtain ⟨s₁, cleared, h₁⟩ := h.clear_ends
      obtain ⟨s₂, tried, h₂⟩ := h₁.sim sim (Nat.le_of_add_right_le room)
      obtain ⟨s₃, rest, prints⟩ := Cmd.ends_seq.1 (ih k k.lt_succ_self h₂ rep' result)
      exact ⟨s₃, .again (mt (h.accepted_iff rep).1 Bool.false_ne_true) (.seq cleared tried) rest,
        prints.mono fun _ ends => ⟨ends.1, ends.2.trans_eq (by ring)⟩⟩

/-- The loop as a program of the word RAM. Its words need not be longer than for a single attempt. -/
theorem exists_program (t : Term) : ∃ (p : Program) (K : ℕ), ∀ {B w n k : ℕ} {x y r : List ℕ} {D : Coins (Bool × List ℕ)},
    B ^ K ≤ 2 ^ w → (∀ a ∈ x, a ≤ B) → x.length < n → y.length < n → 4 * n ≤ B →
    (∀ r, ∃ v, Rep (D.run r).1 v ∧ t.Eval B (.ofNats x) r v (D.run r).2 n) →
    ((retry D k (false, [])).run (r.map (· % 2 ^ w))).1 = (true, y) → p.Outputs w x r y (k * (K * n)) := by
  obtain ⟨p, K, compiled⟩ := (untilAccepted (Heap.read ;; Heap.command t)).exists_program (ν := Heap.Name.ctorIdx)
    (by rintro (_ | _) (_ | _) h <;> first | rfl | cases h)
  refine ⟨p, 8 * K, fun {B w n k x y r D} words entries reads writes room attempt result => ?_⟩
  have once : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; cases result)
  let s : State Heap.Name := .init x (r.map (· % 2 ^ w))
  have start : Holds B x ⟨.num 0, .num 0, s.stream, [], 3 * n⟩ 0 s :=
    ⟨s, 0, le_rfl, ⟨⟨rfl, B.zero_le⟩, ⟨rfl, B.zero_le⟩, rfl, rfl, rfl, Nat.zero_le _, Nat.zero_le _⟩, rfl⟩
  have ends := start.untilAccepted_ends (z := (false, []))
    (fun r => (attempt r).imp fun _ h =>
      ⟨h.1, ((Heap.sim_read (by omega) entries r).seq (Heap.sim_command h.2 _ _ _)).slack (by omega)⟩)
    (by omega) ⟨rfl, rfl⟩ result
  have double : 2 * B ≤ B ^ 8 := (Nat.mul_le_mul_right B (show 2 ≤ B by omega)).trans
    ((sq B).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  obtain ⟨y, outputs, rfl⟩ := compiled (Q := (· = y)) (by omega)
    ((Nat.pow_le_pow_left double K).trans ((pow_mul B 8 K).ge.trans words)) (by omega)
    (fun a mem => (entries a mem).trans (by omega)) ends
  have time : 0 + k * (3 * n + 1) + (3 * n + y.length) + 1 ≤ 8 * (k * n) := by
    linarith [Nat.le_mul_of_pos_left n once, Nat.le_mul_of_pos_right k (Nat.zero_lt_of_lt reads)]
  exact outputs.mono ((Nat.mul_le_mul_left K time).trans_eq (by ring))

/-! ## Its expected time -/

variable {M : Machine} {μ : Law (List ℕ)}

/-- A machine that carries out `k` attempts within `k τ` steps has expected time `2 τ`. -/
theorem IsAttempt.draws {D : Coins (Bool × List ℕ)} {τ : ℕ} (h : IsAttempt D.law μ) (pos : 0 < τ)
    (few : ∀ r, r.length ≤ (D.run r).2.length + τ)
    (outputs : ∀ k r, ∀ y ∈ μ.support, ((retry D k (false, [])).run (r.map (· % 2 ^ M.wordLength x))).1 = (true, y) →
      M.program.Outputs (M.wordLength x) x r y (k * τ)) : Draws M x μ (2 * τ) := by
  refine draws_of_tail pos fun k E => (μ.pr_mono_support fun y possible mem => ⟨mem, possible⟩).trans
    ((h.pr_le_retry (fun y => E y ∧ y ∈ μ.support) k []).trans (add_le_add ?_ le_rfl))
  refine le_of_le_of_eq ?_ (randomWords_real fun r => ∃ y, E y ∧ M.program.Outputs _ x (List.ofFn r) y (k * τ)).symm
  rw [← Coins.law_run _ (M.wordLength_pos x) (retry_coins few k _), pr_law]
  refine Law.pr_mono _ fun r ⟨accepted, mem, possible⟩ => ⟨_, mem, outputs k _ _ possible ?_⟩
  simp only [List.map_ofFn, Function.comp_def, Nat.mod_eq_of_lt (r _).isLt]
  exact Prod.ext accepted rfl

/-- **From rejection sampling to a machine.** The argument `a` is given as the list `input a`. The time `T` has to cover
reading and printing, and to be polynomial. The expected time is `T` times a power of the logarithm of the input's size. -/
theorem SamplesByRejection.exists_machine {α : Type} {input : α → List ℕ} {T : α → ℕ} {μ : α → Law (List ℕ)}
    (h : letI := Stored.comap input; SamplesByRejection T μ) (reads : ∀ a, (input a).length ≤ T a)
    (writes : ∀ a, ∀ y ∈ (μ a).support, y.length ≤ T a) (poly : ∀ a, T a ≤ (scale (input a) + 2) ^ (k + 1)) :
    ∃ (M : Machine) (c : ℕ), ∀ a, Draws M (input a) (μ a) (budget (T a) (scale (input a) + 2) c) := by
  let _ := Stored.comap input
  unfold SamplesByRejection Samples at h
  obtain ⟨ρ, ⟨t, runs⟩, attempt⟩ := h
  obtain ⟨c, runs⟩ := runs (k + 1)
  obtain ⟨p, K, compiled⟩ := exists_program t
  -- With `B = scale + 2`, the number `B ^ (k + 1 + 1 + (c + 4))` is at least four times the time of one attempt.
  -- A word has to hold its `K`-th power.
  let M : Machine := ⟨p, 2 * ((k + 1 + 1 + (c + 4)) * K)⟩
  refine ⟨M, c + 2 * (K + 1), fun a => ?_⟩
  have words := M.pow_le_two_pow (input a) le_rfl
  have entries (j) (n) (mem : n ∈ input a) : n ≤ (scale (input a) + 2) ^ (j + 1) :=
    (le_scale mem).trans ((Nat.le_add_right ..).trans (Nat.le_self_pow j.add_one_ne_zero _))
  have admits : Admits T (scale (input a) + 2) (k + 1) a := ⟨by omega, entries k, poly a⟩
  generalize scale (input a) + 2 = B at words entries admits ⊢
  obtain ⟨D, law, run⟩ := (runs a B admits).2.mono (admits.pow_le (d := k + 1 + 1 + (c + 4)) (by omega)) le_rfl
  replace run (r) := run (.ofNats (input a)) r (rep_nats.2 rfl)
  have long : T a < budget (T a) B c := Nat.le_mul_of_pos_right _ (by positivity)
  refine (IsAttempt.draws (D := D) (τ := (K + 1) * budget (T a) B c) (law ▸ attempt a)
    (Nat.mul_pos K.succ_pos (budget_pos ..)) (fun r => ?_) fun i r y possible result => ?_).mono ?_
  · obtain ⟨_, -, eval⟩ := run r
    exact eval.length_le.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ K.succ_pos) _)
  · exact (compiled ((pow_mul ..).ge.trans words) (entries _) ((reads a).trans_lt long) ((writes a y possible).trans_lt long)
      ((mul_budget_le admits.two 4 ..).trans (budget_le_pow admits.two admits.time _)) run result).mono
      (Nat.mul_le_mul_left i (Nat.mul_le_mul_right _ K.le_succ))
  · exact (mul_assoc ..).ge.trans (mul_budget_le admits.two (2 * (K + 1)) (T a) c)

end VariableDensity.RAM
