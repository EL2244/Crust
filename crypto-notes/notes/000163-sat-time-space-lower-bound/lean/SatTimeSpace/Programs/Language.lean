import SatTimeSpace.Definitions.RAM
/-!
# A structured language for the RAM

The few concrete programs of this project are written with `branch` and `loop` in place of jumps.
`Runs` is a program logic for them, which keeps track of time and space. `Compiler.lean` shows that
what it proves is true of the RAM.
-/
namespace SatTimeSpace.Programs
open RAM Function

/-- What one instruction can store. -/
inductive Source where
  | const (c : ℕ)
  | op (o : Operation) (a b : Operand)
  | read (a : Operand)
  | length
  | guess

inductive Stmt where
  | skip
  | set (dst : Operand) (e : Source)
  | seq (p q : Stmt)
  /-- Run `zero` if the register `r` holds 0, and `nonzero` otherwise. -/
  | branch (r : ℕ) (zero nonzero : Stmt)
  /-- Repeat the body until the register `r` holds 0. -/
  | loop (r : ℕ) (body : Stmt)

scoped instance : Coe ℕ Operand := ⟨.direct⟩
scoped infix:40 " ≔ " => Stmt.set
scoped infixr:30 " ;; " => Stmt.seq

/-- The input, the bit that a guess gives at each time, and the limits on space: only the first
`registers` registers are written, and no number exceeds `bound`. -/
structure Setting where
  input : List Bool
  guesses : ℕ → Bool
  (registers bound : ℕ)

attribute [scoped simp] update_apply

/-- The register that an operand names. -/
@[simp] def named (R : ℕ → ℕ) : Operand → ℕ
  | .direct r => r
  | .indirect r => R r

@[simp] def Source.eval (E : Setting) (R : ℕ → ℕ) (t : ℕ) : Source → ℕ
  | .const c => c
  | .op o a b => o.eval (R (named R a)) (R (named R b))
  | .read a => E.input[R (named R a)]?.elim 2 Bool.toNat
  | .length => E.input.length
  | .guess => (E.guesses t).toNat

/-- `Runs E p R t post`: started at time `t` with the registers `R`, the program keeps to the limits
of `E` and ends, and its registers and the time then satisfy `post`. Register 1 is never written, so
that a jump on it is unconditional. A loop comes with its number of rounds and an invariant. -/
def Runs (E : Setting) : Stmt → (ℕ → ℕ) → ℕ → ((ℕ → ℕ) → ℕ → Prop) → Prop
  | .skip, R, t, post => post R t
  | .set dst e, R, t, post =>
    named R dst ≠ 1 ∧ named R dst < E.registers ∧ e.eval E R t ≤ E.bound ∧
      post (update R (named R dst) (e.eval E R t)) (t + 1)
  | .seq p q, R, t, post => Runs E p R t fun R t => Runs E q R t post
  | .branch r zero nonzero, R, t, post =>
    if R r = 0 then Runs E zero R (t + 1) post else Runs E nonzero R (t + 1) fun R t => post R (t + 1)
  | .loop r body, R, t, post =>
    ∃ (rounds : ℕ) (I : ℕ → (ℕ → ℕ) → ℕ → Prop), I 0 R t ∧
      (∀ i < rounds, ∀ R t, I i R t → R r ≠ 0 ∧ Runs E body R (t + 1) fun R t => I (i + 1) R (t + 1)) ∧
      ∀ R t, I rounds R t → R r = 0 ∧ post R (t + 1)

variable {E : Setting} {p q : Stmt} {R : ℕ → ℕ} {t r : ℕ} {post post' : (ℕ → ℕ) → ℕ → Prop}

/-! With the next four lemmas, `simp` executes a program as far as its next loop. -/

@[simp] theorem runs_skip : Runs E .skip R t post ↔ post R t := Iff.rfl

@[simp] theorem runs_set {dst : Operand} {e : Source} : Runs E (dst ≔ e) R t post ↔
    named R dst ≠ 1 ∧ named R dst < E.registers ∧ e.eval E R t ≤ E.bound ∧
      post (update R (named R dst) (e.eval E R t)) (t + 1) := Iff.rfl

@[simp] theorem runs_seq : Runs E (p ;; q) R t post ↔ Runs E p R t fun R t => Runs E q R t post :=
  Iff.rfl

@[simp] theorem runs_branch : Runs E (.branch r p q) R t post ↔
    if R r = 0 then Runs E p R (t + 1) post else Runs E q R (t + 1) fun R t => post R (t + 1) := Iff.rfl

theorem Runs.loop (rounds : ℕ) (I : ℕ → (ℕ → ℕ) → ℕ → Prop) (start : I 0 R t)
    (round : ∀ i < rounds, ∀ R t, I i R t → R r ≠ 0 ∧ Runs E p R (t + 1) fun R t => I (i + 1) R (t + 1))
    (exit : ∀ R t, I rounds R t → R r = 0 ∧ post R (t + 1)) : Runs E (.loop r p) R t post :=
  ⟨rounds, I, start, round, exit⟩

theorem Runs.mono (h : Runs E p R t post) (weaker : ∀ R t, post R t → post' R t) :
    Runs E p R t post' := by
  induction p generalizing R t post post' with
  | skip => exact weaker _ _ h
  | set dst e => exact ⟨h.1, h.2.1, h.2.2.1, weaker _ _ h.2.2.2⟩
  | seq p q ihp ihq => exact runs_seq.2 (ihp (runs_seq.1 h) fun _ _ h => ihq h weaker)
  | branch r p q ihp ihq =>
    rw [runs_branch] at h ⊢
    split_ifs at h ⊢
    exacts [ihp h weaker, ihq h fun _ _ => weaker _ _]
  | loop r p =>
    obtain ⟨rounds, I, start, round, exit⟩ := h
    exact .loop rounds I start round fun R t h => (exit R t h).imp_right (weaker _ _)

end SatTimeSpace.Programs
