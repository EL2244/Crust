import Mathlib

/-! # While programs on counters -/

namespace Complexity

open Function

/-- Programs on counters that are numbered `0, 1, 2, …`. A decrement leaves 0 unchanged, and `loop i p` repeats `p` while
the counter `i` is not zero. -/
inductive WhileProgram
  | inc (i : ℕ)
  | dec (i : ℕ)
  | seq (p q : WhileProgram)
  | loop (i : ℕ) (p : WhileProgram)

namespace WhileProgram

/-- `p.Runs s s'`: started with the counters `s`, the program ends with the counters `s'`. -/
inductive Runs : WhileProgram → (ℕ → ℕ) → (ℕ → ℕ) → Prop
  | inc {i s} : Runs (inc i) s (update s i (s i + 1))
  | dec {i s} : Runs (dec i) s (update s i (s i - 1))
  | seq {p q s u v} : Runs p s u → Runs q u v → Runs (seq p q) s v
  | done {i p s} : s i = 0 → Runs (loop i p) s s
  | again {i p s u v} : s i ≠ 0 → Runs p s u → Runs (loop i p) u v → Runs (loop i p) s v

variable {p : WhileProgram} {s u v : ℕ → ℕ} {i : ℕ}

theorem Runs.congr (h : p.Runs s u) (eq : u = v) : p.Runs s v := eq ▸ h

theorem Runs.unique (h : p.Runs s u) (h' : p.Runs s v) : u = v := by
  induction h generalizing v with
  | inc | dec => cases h'; rfl
  | seq _ _ a b => cases h' with | seq h h' => exact b (a h ▸ h')
  | done z => cases h' with
    | done => rfl
    | again ne => exact absurd z ne
  | again ne _ _ a b => cases h' with
    | done z => exact absurd z ne
    | again _ h h' => exact b (a h ▸ h')

/-- A loop that passes through `σ 0, …, σ n`. -/
theorem Runs.along (σ : ℕ → ℕ → ℕ) (n : ℕ) (first : σ 0 = s) (last : σ n = v) (stop : σ n i = 0)
    (go : ∀ k < n, σ k i ≠ 0 ∧ p.Runs (σ k) (σ (k + 1))) : (loop i p).Runs s v := by
  subst first last
  induction n generalizing σ with
  | zero => exact .done stop
  | succ n ih =>
    exact .again (go 0 n.succ_pos).1 (go 0 n.succ_pos).2 (ih (fun k => σ (k + 1)) stop fun k h => go _ (by omega))

/-- A loop that never ends. -/
theorem not_runs_loop (σ : ℕ → ℕ → ℕ) (go : ∀ k, σ k i ≠ 0 ∧ p.Runs (σ k) (σ (k + 1))) : ¬(loop i p).Runs (σ 0) v := by
  suffices ∀ {q s v}, Runs q s v → q = loop i p → ∀ k, s ≠ σ k from fun h => this h rfl 0 rfl
  intro q s v h
  induction h with
  | inc | dec | seq => exact nofun
  | done z => rintro ⟨⟩ k rfl; exact (go k).1 z
  | again _ h _ _ ih => rintro ⟨⟩ k rfl; exact ih rfl (k + 1) (h.unique (go k).2)

/-- The counters that begin with the given list and are zero after it. -/
@[simp] def regs : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i + 1 => regs l i

/-- The same program on the counters `1, 2, …`. -/
def shift : WhileProgram → WhileProgram
  | inc i => inc (i + 1)
  | dec i => dec (i + 1)
  | seq p q => seq p.shift q.shift
  | loop i p => loop (i + 1) p.shift

theorem Runs.shift {l l' : List ℕ} (h : p.Runs (regs l) (regs l')) (a : ℕ) :
    p.shift.Runs (regs (a :: l)) (regs (a :: l')) := by
  let cons (s : ℕ → ℕ) (i : ℕ) : ℕ := i.casesOn a s
  have upd (s i x) : update (cons s) (i + 1) x = cons (update s i x) := by
    funext j; cases j <;> simp [cons, update_apply]
  have eq (l) : regs (a :: l) = cons (regs l) := by funext j; cases j <;> rfl
  rw [eq, eq]
  generalize regs l = s, regs l' = v at h
  induction h with
  | inc => exact Runs.inc.congr (upd ..)
  | dec => exact Runs.dec.congr (upd ..)
  | seq _ _ a b => exact a.seq b
  | done z => exact .done z
  | again ne _ _ a b => exact .again ne a b

/-! ## Sequences of simple loops -/

/-- The operations from which the simulations are built. -/
inductive Op
  | inc (i : ℕ)
  | dec (i : ℕ)
  /-- Empty `i`, adding it to each counter of the list. -/
  | drain (i : ℕ) (l : List ℕ)
  /-- Empty `i`, adding half of it, rounded up, to `j`. -/
  | halve (i j : ℕ)
  /-- Empty `i`, subtracting it from `j`. -/
  | subtract (i j : ℕ)

/-- The effect of an operation. -/
@[simp] def Op.run (s : ℕ → ℕ) : Op → ℕ → ℕ
  | .inc i, r => if r = i then s r + 1 else s r
  | .dec i, r => if r = i then s r - 1 else s r
  | .drain i l, r => if r = i then 0 else if r ∈ l then s r + l.count r * s i else s r
  | .halve i j, r => if r = i then 0 else if r = j then s r + (s i + 1) / 2 else s r
  | .subtract i j, r => if r = i then 0 else if r = j then s r - s i else s r

/-- The counter that is emptied is none of the others. -/
def Op.valid : Op → Bool
  | .inc _ | .dec _ => true
  | .drain i l => i ∉ l
  | .halve i j | .subtract i j => i ≠ j

/-- The program of an operation. -/
def Op.program : Op → WhileProgram
  | .inc i => .inc i
  | .dec i => .dec i
  | .drain i l => .loop i (l.foldr (fun j p => p.seq (.inc j)) (.dec i))
  | .halve i j => .loop i (.seq (.dec i) (.seq (.dec i) (.inc j)))
  | .subtract i j => .loop i (.seq (.dec i) (.dec j))

theorem Op.runs (o : Op) (valid : o.valid) (s : ℕ → ℕ) : o.program.Runs s (o.run s) := by
  cases o with
  | inc i => exact Runs.inc.congr (funext fun r => by by_cases h : r = i <;> simp [h])
  | dec i => exact Runs.dec.congr (funext fun r => by by_cases h : r = i <;> simp [h])
  | drain i l =>
    have zero : l.count i = 0 := List.count_eq_zero.2 (by simpa [Op.valid] using valid)
    have body (l : List ℕ) (s : ℕ → ℕ) : Runs (l.foldr (fun j p => p.seq (.inc j)) (.dec i)) s
        fun r => update s i (s i - 1) r + l.count r := by
      induction l with
      | nil => exact .dec
      | cons j l ih =>
        refine (ih.seq .inc).congr (funext fun r => ?_)
        rcases eq_or_ne r j with rfl | h
        · simp [Nat.add_assoc]
        · simp [h, h.symm]
    refine .along (fun k r => if r = i then s i - k else s r + l.count r * k) (s i)
      (funext fun r => by by_cases h : r = i <;> simp [h]) (funext fun r => ?_) (by simp)
      fun k hk => ⟨by simp; omega, (body l _).congr (funext fun r => ?_)⟩
    · by_cases h : r ∈ l <;> simp [h, List.count_eq_zero_of_not_mem]
    · by_cases h : r = i <;> simp [h, zero, Nat.mul_add] <;> omega
  | halve i j =>
    have ne : i ≠ j := by simpa [Op.valid] using valid
    refine .along (fun k r => if r = i then s i - 2 * k else if r = j then s r + k else s r) ((s i + 1) / 2)
      (funext fun r => ?_) (funext fun r => ?_) (by simp; omega)
      fun k hk => ⟨by simp; omega, (Runs.dec.seq (Runs.dec.seq .inc)).congr (funext fun r => ?_)⟩
    all_goals try simp only [update_apply, Op.run]
    all_goals grind
  | subtract i j =>
    have ne : i ≠ j := by simpa [Op.valid] using valid
    refine .along (fun k r => if r = i ∨ r = j then s r - k else s r) (s i)
      (funext fun r => ?_) (funext fun r => ?_) (by simp)
      fun k hk => ⟨by simp; omega, (Runs.dec.seq .dec).congr (funext fun r => ?_)⟩
    all_goals try simp only [update_apply, Op.run]
    all_goals grind

/-- The operations one after another. -/
def block : List Op → WhileProgram
  | [] => .seq (.inc 0) (.dec 0)
  | o :: l => o.program.seq (block l)

theorem runs_block {l : List Op} (valid : l.all Op.valid) (h : l.foldl Op.run s = v) : (block l).Runs s v := by
  subst h
  induction l generalizing s with
  | nil => exact (Runs.inc.seq .dec).congr (by simp)
  | cons o l ih =>
    rw [List.all_cons, Bool.and_eq_true] at valid
    exact (o.runs valid.1 s).seq (ih valid.2)

/-- Checks a run of a block on the first five counters. -/
scoped macro "run_block" : tactic =>
  `(tactic| (refine runs_block (by decide) (funext fun r => ?_); rcases r with _ | _ | _ | _ | _ | r <;> simp <;> omega))

end WhileProgram

end Complexity
