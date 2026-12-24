import Mathlib

/-!
# A structured language for the word RAM

Programs have variables and arrays of natural numbers, named by a type `N`. Arithmetic is exact. The only trace of the
word length is a bound `B` on the numbers that are stored. Time is the number of iterations of loops, since a fixed
program does a bounded amount of work between two of them.
-/

namespace Complexity.WordRAM

/-- Operations on natural numbers. Subtraction stops at 0. -/
inductive NatOp
  | add | sub | mul | div | mod | and | or | xor | shiftRight | less

@[simp] def NatOp.eval : NatOp → ℕ → ℕ → ℕ
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .shiftRight, a, b => a >>> b
  | .less, a, b => if a < b then 1 else 0

theorem NatOp.eval_le (o : NatOp) {a b m : ℕ} (ha : a ≤ m) (hb : b ≤ m) : o.eval a b ≤ (m + 2) * (m + 2) := by
  have square : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by ring
  have lt : m + 1 < 2 ^ ((m + 1).log2 + 1) := Nat.lt_log2_self
  have le := Nat.log2_self_le m.add_one_ne_zero
  have ha' : a < 2 ^ ((m + 1).log2 + 1) := by omega
  have hb' : b < 2 ^ ((m + 1).log2 + 1) := by omega
  have := Nat.mul_le_mul ha hb
  have := Nat.div_le_self a b
  have := Nat.mod_le a b
  have : a &&& b ≤ a := Nat.and_le_left
  have := Nat.or_lt_two_pow ha' hb'
  have := Nat.xor_lt_two_pow ha' hb'
  have := Nat.shiftRight_le a b
  cases o <;> simp only [NatOp.eval] <;> (try split) <;> omega

inductive Expr (N : Type)
  | const (c : ℕ)
  | var (v : N)
  /-- The entry `i` of the array `a`. -/
  | get (a : N) (i : Expr N)
  /-- The entry `i` of the input, or 0 beyond its end. -/
  | input (i : Expr N)
  /-- The length of the input. -/
  | length
  | op (o : NatOp) (a b : Expr N)

/-- A command. A condition holds if its value is not 0. -/
inductive Cmd (N : Type)
  | skip
  /-- `v := e` -/
  | set (v : N) (e : Expr N)
  /-- `a[i] := e` -/
  | put (a : N) (i e : Expr N)
  /-- `v :=` the next word of the stream, modulo `e`. -/
  | draw (v : N) (e : Expr N)
  | print (e : Expr N)
  | seq (c d : Cmd N)
  | ite (e : Expr N) (c d : Cmd N)
  | while (e : Expr N) (c : Cmd N)

scoped infixr:30 " ;; " => Cmd.seq

@[ext] structure State (N : Type) where
  input : List ℕ
  var : N → ℕ
  arr : N → ℕ → ℕ
  (stream output : List ℕ)
  /-- The number of iterations of loops so far. -/
  time : ℕ

variable {N : Type}

/-- The initial state with the input `x` and the stream `r`. -/
def State.init (x r : List ℕ) : State N := ⟨x, fun _ => 0, fun _ _ => 0, r, [], 0⟩

@[simp] def State.tick (s : State N) : State N := { s with time := s.time + 1 }

namespace Expr

@[simp] def eval (s : State N) : Expr N → ℕ
  | const c => c
  | var v => s.var v
  | get a i => s.arr a (i.eval s)
  | input i => s.input.getD (i.eval s) 0
  | length => s.input.length
  | op o a b => o.eval (a.eval s) (b.eval s)

instance : Add (Expr N) := ⟨op .add⟩
instance : Sub (Expr N) := ⟨op .sub⟩
instance : Mul (Expr N) := ⟨op .mul⟩
instance : Div (Expr N) := ⟨op .div⟩
instance : Mod (Expr N) := ⟨op .mod⟩
def lt (a b : Expr N) : Expr N := op .less a b
def not (a : Expr N) : Expr N := lt a (const 1)
def eq (a b : Expr N) : Expr N := ((a - b) + (b - a)).not

variable (s : State N) (a b : Expr N)
@[simp] theorem eval_add : (a + b).eval s = a.eval s + b.eval s := rfl
@[simp] theorem eval_sub : (a - b).eval s = a.eval s - b.eval s := rfl
@[simp] theorem eval_mul : (a * b).eval s = a.eval s * b.eval s := rfl
@[simp] theorem eval_div : (a / b).eval s = a.eval s / b.eval s := rfl
@[simp] theorem eval_mod : (a % b).eval s = a.eval s % b.eval s := rfl
@[simp] theorem eval_lt : (a.lt b).eval s = if a.eval s < b.eval s then 1 else 0 := rfl
@[simp] theorem eval_not : a.not.eval s = if a.eval s = 0 then 1 else 0 := by simp [not]
@[simp] theorem eval_eq : (a.eq b).eval s = if a.eval s = b.eval s then 1 else 0 := by
  simp only [eq, eval_not, eval_add, eval_sub]
  exact if_congr (by omega) rfl rfl

end Expr

variable [DecidableEq N]

@[simp] def State.set (s : State N) (v : N) (n : ℕ) : State N := { s with var := fun u => if u = v then n else s.var u }

@[simp] def State.put (s : State N) (a : N) (i n : ℕ) : State N :=
  { s with arr := fun b j => if b = a ∧ j = i then n else s.arr b j }

/-- `Exec B c s s'`: the command `c` leads from `s` to `s'`, and stores only numbers that are at most `B`. -/
inductive Exec (B : ℕ) : Cmd N → State N → State N → Prop
  | skip {s} : Exec B .skip s s
  | set {v e s} : e.eval s ≤ B → Exec B (.set v e) s (s.set v (e.eval s))
  | put {a i e s} : e.eval s ≤ B → Exec B (.put a i e) s (s.put a (i.eval s) (e.eval s))
  | draw {v e} {s : State N} : s.stream.headD 0 % e.eval s ≤ B →
      Exec B (.draw v e) s { s.set v (s.stream.headD 0 % e.eval s) with stream := s.stream.tail }
  | print {e s} : Exec B (.print e) s { s with output := s.output ++ [e.eval s] }
  | seq {c d s s' s''} : Exec B c s s' → Exec B d s' s'' → Exec B (c ;; d) s s''
  | yes {e c d s s'} : e.eval s ≠ 0 → Exec B c s s' → Exec B (.ite e c d) s s'
  | no {e c d s s'} : e.eval s = 0 → Exec B d s s' → Exec B (.ite e c d) s s'
  | done {e c s} : e.eval s = 0 → Exec B (.while e c) s s
  | again {e c s s' s''} : e.eval s ≠ 0 → Exec B c s.tick s' → Exec B (.while e c) s' s'' → Exec B (.while e c) s s''

/-- Total correctness: started in `s`, the command ends in a state with the property `Q`. For a command without loops,
`simp` computes the condition. -/
def Cmd.Ends (c : Cmd N) (B : ℕ) (s : State N) (Q : State N → Prop) : Prop := ∃ s', Exec B c s s' ∧ Q s'

namespace Cmd

variable {B : ℕ} {c d : Cmd N} {e i : Expr N} {v : N} {s : State N} {Q R : State N → Prop}

theorem Ends.mono (h : c.Ends B s Q) (imp : ∀ s', Q s' → R s') : c.Ends B s R :=
  let ⟨s', run, q⟩ := h
  ⟨s', run, imp s' q⟩

@[simp] theorem ends_skip : skip.Ends B s Q ↔ Q s :=
  ⟨fun ⟨_, h, q⟩ => by cases h; exact q, fun q => ⟨_, .skip, q⟩⟩
@[simp] theorem ends_set : (set v e).Ends B s Q ↔ e.eval s ≤ B ∧ Q (s.set v (e.eval s)) :=
  ⟨fun ⟨_, h, q⟩ => by cases h with | set le => exact ⟨le, q⟩, fun q => ⟨_, .set q.1, q.2⟩⟩
@[simp] theorem ends_put : (put v i e).Ends B s Q ↔ e.eval s ≤ B ∧ Q (s.put v (i.eval s) (e.eval s)) :=
  ⟨fun ⟨_, h, q⟩ => by cases h with | put le => exact ⟨le, q⟩, fun q => ⟨_, .put q.1, q.2⟩⟩
@[simp] theorem ends_draw : (draw v e).Ends B s Q ↔ s.stream.headD 0 % e.eval s ≤ B ∧
    Q { s.set v (s.stream.headD 0 % e.eval s) with stream := s.stream.tail } :=
  ⟨fun ⟨_, h, q⟩ => by cases h with | draw le => exact ⟨le, q⟩, fun q => ⟨_, .draw q.1, q.2⟩⟩
@[simp] theorem ends_print : (print e).Ends B s Q ↔ Q { s with output := s.output ++ [e.eval s] } :=
  ⟨fun ⟨_, h, q⟩ => by cases h; exact q, fun q => ⟨_, .print, q⟩⟩
@[simp] theorem ends_seq : (c ;; d).Ends B s Q ↔ c.Ends B s fun s' => d.Ends B s' Q :=
  ⟨fun ⟨_, h, q⟩ => by cases h with | seq h h' => exact ⟨_, h, _, h', q⟩, fun ⟨_, h, _, h', q⟩ => ⟨_, .seq h h', q⟩⟩
@[simp] theorem ends_ite : (ite e c d).Ends B s Q ↔ (e.eval s ≠ 0 → c.Ends B s Q) ∧ (e.eval s = 0 → d.Ends B s Q) := by
  constructor
  · rintro ⟨_, h, q⟩
    cases h with
    | yes ne h => exact ⟨fun _ => ⟨_, h, q⟩, fun eq => absurd eq ne⟩
    | no eq h => exact ⟨fun ne => absurd eq ne, fun _ => ⟨_, h, q⟩⟩
  · rintro ⟨yes, no⟩
    by_cases eq : e.eval s = 0
    · exact let ⟨_, h, q⟩ := no eq; ⟨_, .no eq h, q⟩
    · exact let ⟨_, h, q⟩ := yes eq; ⟨_, .yes eq h, q⟩

/-- The rule for a loop. The invariant `I n` carries a number `n` that falls in every iteration; a bound on `time` is made
part of it. -/
theorem Ends.while (I : ℕ → State N → Prop) (n : ℕ) (start : I n s)
    (step : ∀ n s, I n s → e.eval s ≠ 0 → c.Ends B s.tick fun s' => ∃ m < n, I m s')
    (stop : ∀ n s, I n s → e.eval s = 0 → Q s) : (Cmd.while e c).Ends B s Q := by
  induction n using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases eq : e.eval s = 0
    · exact ⟨s, .done eq, stop n s start eq⟩
    · obtain ⟨s', h, m, lt, inv⟩ := step n s start eq
      obtain ⟨s'', h', q⟩ := ih m lt inv
      exact ⟨s'', .again eq h h', q⟩

/-- The rule for a loop with exactly `n` iterations, where `I k` holds after `k` of them. -/
theorem Ends.count (I : ℕ → State N → Prop) (n : ℕ) (start : I 0 s)
    (step : ∀ k < n, ∀ s, I k s → e.eval s ≠ 0 ∧ c.Ends B s.tick (I (k + 1)))
    (stop : ∀ s, I n s → e.eval s = 0 ∧ Q s) : (Cmd.while e c).Ends B s Q := by
  refine .while (fun m s => ∃ k, k + m = n ∧ I k s) n ⟨0, by omega, start⟩ ?_ ?_
  · rintro (_ | m) s ⟨k, rfl, inv⟩ ne
    · exact absurd (stop s inv).1 ne
    · exact (step k (by omega) s inv).2.mono fun s' h => ⟨m, by omega, k + 1, by omega, h⟩
  · rintro (_ | m) s ⟨k, rfl, inv⟩ eq
    · exact (stop s inv).2
    · exact absurd eq (step k (by omega) s inv).1

/-- `for v = 0, …, e - 1 do c` -/
def «for» (v : N) (e : Expr N) (c : Cmd N) : Cmd N :=
  set v (.const 0) ;; .while ((Expr.var v).lt e) (c ;; set v (.var v + .const 1))

/-- The rule for `for`. The invariant `I k` holds before the iteration `k` and fixes the value `n` of the limit. -/
theorem Ends.for (I : ℕ → State N → Prop) (n : ℕ) (le : n ≤ B) (start : I 0 (s.set v 0))
    (limit : ∀ k s, I k s → e.eval s = n)
    (step : ∀ k < n, ∀ s, I k s → s.var v = k → c.Ends B s.tick fun s' => s'.var v = k ∧ I (k + 1) (s'.set v (k + 1)))
    (stop : ∀ s, I n s → Q s) : (Cmd.for v e c).Ends B s Q := by
  rw [Cmd.for, ends_seq, ends_set]
  refine ⟨Nat.zero_le _, .count (fun k s => I k s ∧ s.var v = k) n ⟨start, by simp⟩ ?_ ?_⟩
  · rintro k lt s ⟨inv, eq⟩
    refine ⟨by simp [limit k s inv, eq, lt], ends_seq.2 ((step k lt s inv eq).mono ?_)⟩
    rintro s' ⟨rfl, inv'⟩
    exact ends_set.2 ⟨Nat.le_trans lt le, inv', by simp⟩
  · rintro s ⟨inv, eq⟩
    exact ⟨by simp [limit n s inv, eq], stop s inv⟩

/-! ## What a command leaves alone -/

/-- The variables that a command assigns. -/
@[simp] def vars : Cmd N → List N
  | set v _ | draw v _ => [v]
  | seq c d | ite _ c d => c.vars ++ d.vars
  | .while _ c => c.vars
  | skip | put .. | print _ => []

/-- The arrays that a command writes. -/
@[simp] def arrays : Cmd N → List N
  | put a _ _ => [a]
  | seq c d | ite _ c d => c.arrays ++ d.arrays
  | .while _ c => c.arrays
  | skip | set .. | draw .. | print _ => []

@[simp] def draws : Cmd N → Bool
  | draw .. => true
  | seq c d | ite _ c d => c.draws || d.draws
  | .while _ c => c.draws
  | skip | set .. | put .. | print _ => false

@[simp] def prints : Cmd N → Bool
  | print _ => true
  | seq c d | ite _ c d => c.prints || d.prints
  | .while _ c => c.prints
  | skip | set .. | put .. | draw .. => false

/-- `s'` agrees with `s` in everything that `c` does not write. -/
structure Keeps (c : Cmd N) (s s' : State N) : Prop where
  input : s'.input = s.input
  var : ∀ v, v ∉ c.vars → s'.var v = s.var v
  arr : ∀ a, a ∉ c.arrays → s'.arr a = s.arr a
  stream : c.draws = false → s'.stream = s.stream
  output : c.prints = false → s'.output = s.output

end Cmd

variable {B B' : ℕ} {c : Cmd N} {s s' : State N} {Q : State N → Prop}

theorem Exec.keeps (h : Exec B c s s') : c.Keeps s s' := by
  induction h with
  | seq _ _ a b | again _ _ _ a b => cases a; cases b; constructor <;> simp_all
  | yes _ _ a | no _ _ a => cases a; constructor <;> simp_all
  | _ => constructor <;> simp +contextual

/-- The frame rule. -/
theorem Cmd.Ends.keeps (h : c.Ends B s Q) : c.Ends B s fun s' => Q s' ∧ c.Keeps s s' :=
  let ⟨s', run, q⟩ := h
  ⟨s', run, q, run.keeps⟩

theorem Exec.mono (h : Exec B c s s') (le : B ≤ B') : Exec B' c s s' := by
  induction h with
  | skip => exact .skip
  | set h => exact .set (h.trans le)
  | put h => exact .put (h.trans le)
  | draw h => exact .draw (h.trans le)
  | print => exact .print
  | seq _ _ a b => exact .seq a b
  | yes h _ a => exact .yes h a
  | no h _ a => exact .no h a
  | done h => exact .done h
  | again h _ _ a b => exact .again h a b

theorem Cmd.Ends.of_le (h : c.Ends B s Q) (le : B ≤ B') : c.Ends B' s Q :=
  let ⟨s', run, q⟩ := h
  ⟨s', run.mono le, q⟩

end Complexity.WordRAM
