import AnyHardCode.LargeField.Solver.Counters
import AnyHardCode.LargeField.Solver.Machines
import AnyHardCode.Protocol.Sessions
import Shared.Probability.Concentration.Moments

/-! # Measuring how often Eve succeeds

The solver works in phases. In each it has a list of probes, each of which is a made-up transcript with a key. It keeps
showing Eve a random probe and counts her successes, and then it updates its state from the counts. -/

noncomputable section
namespace AnyHardCode.LargeField
open Complexity

/-- An algorithm that works in phases, with states in `S` and with probes indexed by `I`. -/
structure Poll (S I : Type) : Type where
  start : S
  probe : S → I → Law (List Word × F2)
  update : S → (I → Binary ℕ) → S

namespace Poll
variable {S I : Type} [Fintype I] [Nonempty I] [DecidableEq I] (P : Poll S I) (E : Eve) (m : ℕ)

/-! ## The machine, with `m` steps in a phase -/

/-- The state of the algorithm, the number of steps made in this phase, and the successes so far. -/
abbrev State (S I : Type) (m : ℕ) : Type := S × Counter m × (I → Counter m)

/-- The state with the given contents. -/
def State.of (s : S) (time : ℕ) (count : I → ℕ) : State S I m := (s, .of m time, fun i => .of m (count i))

/-- If the phase is over, begin the next one. -/
def settle (s : State S I m) : State S I m :=
  if s.2.1.1.val = m then State.of m (P.update s.1 fun i => (s.2.2 i).1) 0 fun _ => 0 else s

/-- The machine that runs the phases. -/
def machine : Machine (State S I m) where
  start := State.of m P.start 0 fun _ => 0
  step s := (unif I).bind fun i => (P.probe s.1 i).map fun r =>
    (fun answer => P.settle m <|
      State.of m s.1 (s.2.1.1.val + 1) fun j => (s.2.2 j).1.val + if i = j ∧ answer = r.2 then 1 else 0, r.1)

/-! ## The counts of one phase -/

/-- The probability that Eve finds the key of a probe. -/
def rate (s : S) (i : I) : ℝ := E.success (P.probe s i)

/-- A random probe, Eve's answer to it, and its key. -/
def trial (s : S) : Law (I × F2 × F2) :=
  (unif I).bind fun i => (P.probe s i).bind fun r => (E r.1).map fun answer => (i, answer, r.2)

/-- The successes in `k` trials. -/
def tally (s : S) (k : ℕ) : Law (I → ℕ) :=
  (Law.pure fun _ => 0).steps (fun c => (P.trial E s).map fun o j => c j + if o.1 = j ∧ o.2.1 = o.2.2 then 1 else 0) k

theorem pr_trial (s : S) (j : I) :
    ((P.trial E s).pr fun o => o.1 = j ∧ o.2.1 = o.2.2) = P.rate E s j / Fintype.card I := by
  simp only [trial, Law.pr_bind, Law.pr_map, ex_unif]
  rw [Finset.sum_eq_single j (fun i _ ne => by simp [ne]) (by simp)]
  simp [rate, Eve.success]

/-- Each trial adds at most 1 to the variance of a count. -/
theorem variance_tally (s : S) (j : I) (k : ℕ) :
    ((P.tally E s k).ex fun c => (c j - k * (P.rate E s j / Fintype.card I)) ^ 2) ≤ k := by
  rw [← pr_trial]
  generalize hq : ((P.trial E s).pr fun o => o.1 = j ∧ o.2.1 = o.2.2) = q
  induction k with
  | zero => simp [tally]
  | succ k ih =>
    have step (c : ℕ) : ((P.trial E s).ex fun o => ((c + if o.1 = j ∧ o.2.1 = o.2.2 then 1 else 0 : ℕ) - (k + 1) * q) ^ 2)
        ≤ (c - k * q) ^ 2 + 1 := by
      rw [Law.ex_congr (ψ := fun o => if o.1 = j ∧ o.2.1 = o.2.2 then (c + 1 - (k + 1) * q) ^ 2 else (c - (k + 1) * q) ^ 2)
        _ fun o => by split_ifs <;> simp, Law.ex_ite, hq]
      nlinarith [sq_nonneg (q - 1 / 2)]
    rw [Nat.cast_succ]
    refine ((P.tally E s k).ex_mono fun c => step (c j)).trans ?_
    rw [Law.ex_add, Law.ex_const]
    linarith

/-- Every count is within `Δ` of its mean. -/
def Accurate (Δ : ℝ) (s : S) (count : I → ℕ) : Prop := ∀ i, |count i - m * (P.rate E s i / Fintype.card I)| ≤ Δ

/-- Chebyshev's inequality and a union bound. -/
theorem pr_not_accurate {Δ : ℝ} (pos : 0 < Δ) (s : S) :
    ((P.tally E s m).pr fun c => ¬P.Accurate E m Δ s c) ≤ Fintype.card I * (m / Δ ^ 2) := by
  simp only [Accurate, not_forall, not_le]
  refine Law.pr_exists_le_card_mul_const _ fun j => ?_
  exact (Law.pr_mono _ fun _ => le_of_lt).trans <| (Law.pr_abs_ge_le_moment _ _ 1 pos).trans <|
    div_le_div_of_nonneg_right (P.variance_tally E s j m) (sq_nonneg Δ)

theorem le_of_mem_tally {s : S} {k : ℕ} {c : I → ℕ} (mem : c ∈ (P.tally E s k).support) (j : I) : c j ≤ k := by
  induction k generalizing c with
  | zero => simp_all [tally]
  | succ k ih =>
    obtain ⟨c', mem', step⟩ := Law.mem_support_bind.1 mem
    obtain ⟨o, -, rfl⟩ := Law.mem_support_map.1 step
    exact Nat.add_le_add (ih mem') (by split_ifs <;> omega)

/-! ## The phases, one after the other -/

variable {m}

theorem steps_machine (pos : 0 < m) (s : S) {k : ℕ} (le : k ≤ m) :
    (Law.pure (State.of m s 0 fun _ => 0)).steps ((P.machine m).next E) k =
      (P.tally E s k).map fun c => P.settle m (State.of m s k c) := by
  have running {k} (lt : k < m) (c : I → ℕ) : P.settle m (State.of m s k c) = State.of m s k c :=
    ite_eq_right (show min k m ≠ m by omega)
  induction k with
  | zero => exact congrArg Law.pure (running pos _).symm
  | succ k ih =>
    rw [Law.steps_succ, ih (by omega), Law.map_bind]
    refine Eq.trans (Law.bind_congr _ fun c => ?_) (Law.bind_map (P.tally E s k) _ _).symm
    rw [running le]
    simp only [Machine.next, machine, trial, Law.bind_bind, Law.map_bind, Law.bind_map, Law.map_map, State.of,
      Counter.of_add]

/-- If a phase with accurate counts always makes progress, then the machine is likely to make progress in every phase. -/
theorem pr_not_good (pos : 0 < m) {Δ : ℝ} (hΔ : 0 < Δ) (Good : ℕ → S → Prop) (start : Good 0 P.start)
    (progress : ∀ k s c, Good k s → P.Accurate E m Δ s c → Good (k + 1) (P.update s fun i => ⟨c i⟩)) (N : ℕ) :
    (((P.machine m).run E N).pr fun s => ¬Good (N / m) s.1) ≤ Fintype.card I * (N / Δ ^ 2) := by
  let phase (s : S) : Law S := (P.tally E s m).map fun c => P.update s fun i => ⟨c i⟩
  have phases (k : ℕ) : (P.machine m).run E (m * k) =
      ((Law.pure P.start).steps phase k).map fun s => State.of m s 0 fun _ => 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ, Machine.run, Law.steps_add, ← Machine.run, ih, Law.steps_eq_bind _ _ m, Law.map_bind,
        Law.steps_succ, Law.bind_map]
      refine Law.bind_congr _ fun s => ?_
      rw [P.steps_machine E pos s le_rfl, Law.map_map]
      refine Law.map_congr_support _ fun c mem => (ite_eq_left (min_self m)).trans ?_
      exact congrArg (fun c => State.of m (P.update s c) 0 fun _ : I => 0)
        (funext fun j => Binary.ext (min_eq_left (P.le_of_mem_tally E mem j)))
  have errors (k : ℕ) :
      (((Law.pure P.start).steps phase k).pr fun s => ¬Good k s) ≤ k * (Fintype.card I * (m / Δ ^ 2)) := by
    induction k with
    | zero => classical simp [Law.pr_pure, start]
    | succ k ih =>
      rw [Law.steps_succ, Law.pr_bind]
      refine (Law.ex_le_add_pr _ (bad := fun s => ¬Good k s) (c := Fintype.card I * (m / Δ ^ 2)) (by positivity)
        (fun _ => Law.pr_le_one _ _) fun s good => ?_).trans (by push_cast; linarith)
      exact ((P.tally E s m).pr_mono fun c => mt (progress k s c (not_not.1 good))).trans (P.pr_not_accurate E m hΔ s)
  have rest : ((P.machine m).run E N).map Prod.fst = (Law.pure P.start).steps phase (N / m) := by
    have short := Nat.mod_lt N pos
    conv_lhs => rw [← Nat.div_add_mod N m, Machine.run, Law.steps_add, ← Machine.run, phases]
    rw [Law.steps_eq_bind _ _ (N % m), Law.map_bind, Law.bind_map]
    refine Eq.trans (Law.bind_congr _ fun s => ?_) (Law.bind_pure _)
    rw [P.steps_machine E pos s short.le, Law.map_map]
    exact Eq.trans (Law.map_congr _ fun c => congrArg Prod.fst (ite_eq_right (show min (N % m) m ≠ m by omega)))
      (Law.map_const _ s)
  have whole : ((N / m : ℕ) * m : ℝ) ≤ N := by exact_mod_cast Nat.div_mul_le_self N m
  refine (congrArg (Law.pr · fun s => ¬Good (N / m) s) rest).le.trans ((errors _).trans ?_)
  rw [mul_left_comm, ← mul_div_assoc]
  gcongr

end Poll
end AnyHardCode.LargeField
