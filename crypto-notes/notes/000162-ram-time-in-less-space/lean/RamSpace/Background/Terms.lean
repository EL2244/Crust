import Mathlib

/-!
# Recursive functions with short numbers

When time is free, space `s` amounts to a fixed number of counters below `2 ^ s`. This file defines a minimal language of
recursive functions with access to a read-only input, and its evaluation with such a bound on all numbers.
-/

namespace RamSpace

/-- A term is evaluated in a list of numbers, its variables. -/
inductive Term
  | zero
  /-- The first variable. -/
  | var
  /-- `t` without the first variable. -/
  | skip (t : Term)
  | succ (t : Term)
  /-- The cell of the input at the position `t`. -/
  | cell (t : Term)
  /-- `t` if `c ≠ 0`, and otherwise `u`. -/
  | ite (c t u : Term)
  /-- `u`, with the value of `t` as a new variable. -/
  | bind (t u : Term)
  /-- Primitive recursion up to `n`. The previous value and the index are new variables of `step`. -/
  | recur (n start step : Term)
  /-- While `c ≠ 0`, the first variable is replaced by `step`. -/
  | loop (c step : Term)

/-- A cell of the input as a number. -/
def cellNumber : Option Bool → ℕ
  | none => 0
  | some b => b.toNat + 1

/-- The position of a string in the list of all strings: base two with the digits 1 and 2. -/
def stringNumber : List Bool → ℕ
  | [] => 0
  | b :: l => 2 * stringNumber l + b.toNat + 1

/-- `Eval x s t env v`: on the input `x` the term has the value `v`, and every number on the way has at most `s` bits. -/
inductive Eval (x : List Bool) (s : ℕ) : Term → List ℕ → ℕ → Prop
  | zero {env} : Eval x s .zero env 0
  | var {v env} : v < 2 ^ s → Eval x s .var (v :: env) v
  | skip {t u env v} : Eval x s t env v → Eval x s (.skip t) (u :: env) v
  | succ {t env v} : Eval x s t env v → v + 1 < 2 ^ s → Eval x s (.succ t) env (v + 1)
  | cell {t env i} : Eval x s t env i → 2 ≤ s → Eval x s (.cell t) env (cellNumber x[i]?)
  | yes {c t u env n v} : Eval x s c env (n + 1) → Eval x s t env v → Eval x s (.ite c t u) env v
  | no {c t u env v} : Eval x s c env 0 → Eval x s u env v → Eval x s (.ite c t u) env v
  | bind {t u env v r} : Eval x s t env v → Eval x s u (v :: env) r → Eval x s (.bind t u) env r
  | recur {n start step env k} (σ : ℕ → ℕ) : Eval x s n env k → Eval x s start env (σ 0) →
      (∀ i < k, Eval x s step (σ i :: i :: env) (σ (i + 1))) → Eval x s (.recur n start step) env (σ k)
  | done {c step v env} : Eval x s c (v :: env) 0 → v < 2 ^ s → Eval x s (.loop c step) (v :: env) v
  | again {c step v env n u r} : Eval x s c (v :: env) (n + 1) → Eval x s step (v :: env) u →
      Eval x s (.loop c step) (u :: env) r → Eval x s (.loop c step) (v :: env) r

variable {x : List Bool} {s s' v : ℕ} {t : Term} {env : List ℕ}

theorem Eval.lt (h : Eval x s t env v) : v < 2 ^ s := by
  induction h with
  | zero => exact Nat.two_pow_pos s
  | @cell _ _ i _ le =>
    refine Nat.lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) le)
    rcases x[i]? with _ | _ | _ <;> decide
  | @recur _ _ _ _ k σ _ _ _ _ start step =>
    cases k with
    | zero => exact start
    | succ k => exact step k k.lt_succ_self
  | _ => assumption

theorem Eval.mono (h : Eval x s t env v) (le : s ≤ s') : Eval x s' t env v := by
  have more {v} (h : v < 2 ^ s) : v < 2 ^ s' := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) le)
  induction h with
  | zero => exact .zero
  | var h => exact .var (more h)
  | skip _ a => exact .skip a
  | succ _ h a => exact .succ a (more h)
  | cell _ h a => exact .cell a (Nat.le_trans h le)
  | yes _ _ a b => exact .yes a b
  | no _ _ a b => exact .no a b
  | bind _ _ a b => exact .bind a b
  | recur σ _ _ _ a b c => exact .recur σ a b c
  | done _ h a => exact .done a (more h)
  | again _ _ _ a b c => exact .again a b c

/-- Further variables at the end of the list are never seen. -/
theorem Eval.append (h : Eval x s t env v) (rest : List ℕ) : Eval x s t (env ++ rest) v := by
  induction h with
  | zero => exact .zero
  | var h => exact .var h
  | skip _ a => exact .skip a
  | succ _ h a => exact .succ a h
  | cell _ h a => exact .cell a h
  | yes _ _ a b => exact .yes a b
  | no _ _ a b => exact .no a b
  | bind _ _ a b => exact .bind a b
  | recur σ _ _ _ a b c => exact .recur σ a b c
  | done _ h a => exact .done a h
  | again _ _ _ a b c => exact .again a b c

/-- `t` without the first `n` variables. -/
def Term.skips (t : Term) : (n : ℕ) → Term
  | 0 => t
  | n + 1 => (t.skips n).skip

theorem Eval.skips (h : Eval x s t env v) : ∀ new : List ℕ, Eval x s (t.skips new.length) (new ++ env) v
  | [] => h
  | _ :: new => (h.skips new).skip

end RamSpace
