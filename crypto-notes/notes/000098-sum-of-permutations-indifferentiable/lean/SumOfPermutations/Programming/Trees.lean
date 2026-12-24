import SumOfPermutations.Procedures

/-!
# Comparing a program with a procedure

A program unfolds into a procedure, with one tick for each pass through a loop. It will not be the very tree that we wrote
by hand, since it builds each random draw out of several and works on encoded values. So we compare trees by their mean
payoffs, however queries and ticks are interpreted.
-/

noncomputable section
namespace SumOfPermutations

namespace Proc
variable {X Y X' Y' α β α' β' σ : Type}

/-- A way to answer queries, with a state `σ`: it turns the payoff after the answer into the payoff before the query. -/
abbrev Oracle (X Y σ : Type) : Type := X → (Y → σ → ℝ) → σ → ℝ

/-- The mean of the payoff `φ`, if `O` interprets the queries and `clock` the ticks. -/
def mean (O : Oracle X Y σ) (clock : (σ → ℝ) → σ → ℝ) : Proc X Y α → (α → σ → ℝ) → σ → ℝ
  | ret a, φ => φ a
  | tick next, φ => clock (next.mean O clock φ)
  | ask x next, φ => O x fun y => (next y).mean O clock φ
  | draw μ next, φ => fun s => μ.ex fun b => (next b).mean O clock φ s

section
variable {O : Oracle X Y σ} {clock : (σ → ℝ) → σ → ℝ} {φ : α → σ → ℝ}

@[simp] theorem mean_pure (a : α) : (pure a : Proc X Y α).mean O clock φ = φ a := rfl
@[simp] theorem mean_sample (μ : Law α) : (sample μ).mean O clock φ = fun s => μ.ex (φ · s) := rfl

@[simp] theorem mean_bind (p : Proc X Y β) (f : β → Proc X Y α) :
    (p >>= f).mean O clock φ = p.mean O clock fun b => (f b).mean O clock φ := by
  induction p <;> simp [mean, *]

end

/-- `p'` does what `p` does, with queries, answers and results written by `wX`, `wY` and `w`. -/
def Mirrors (wX : X → X') (wY : Y → Y') (w : α → α') (p' : Proc X' Y' α') (p : Proc X Y α) : Prop :=
  ∀ (σ : Type) (O : Oracle X Y σ) (O' : Oracle X' Y' σ) clock, (∀ x k, O' (wX x) k = O x fun y => k (wY y)) →
    ∀ φ, p'.mean O' clock φ = p.mean O clock fun a => φ (w a)

namespace Mirrors
variable {wX : X → X'} {wY : Y → Y'} {w : α → α'} {p' : Proc X' Y' α'} {p : Proc X Y α}

protected theorem pure (a : α) : Mirrors wX wY w (pure (w a)) (pure a) := fun _ _ _ _ _ _ => rfl

protected theorem tick (h : Mirrors wX wY w p' p) : Mirrors wX wY w (tick p') (tick p) :=
  fun σ O O' clock same φ => congrArg clock (h σ O O' clock same φ)

protected theorem bind {v : β → β'} {f' : α' → Proc X' Y' β'} {f : α → Proc X Y β} (h : Mirrors wX wY w p' p)
    (next : ∀ a, Mirrors wX wY v (f' (w a)) (f a)) : Mirrors wX wY v (p' >>= f') (p >>= f) := fun σ O O' clock same φ => by
  simp only [mean_bind, h σ O O' clock same, next _ σ O O' clock same]

protected theorem loop {test' : α' → Proc X' Y' Bool} {body' : α' → Proc X' Y' α'} {test : α → Bool} {body : α → Proc X Y α}
    (ht : ∀ a, Mirrors wX wY id (test' (w a)) (pure (test a))) (hb : ∀ a, Mirrors wX wY w (body' (w a)) (body a)) (c : ℕ)
    (a : α) : Mirrors wX wY (Prod.map id w) (countDown test' (fun a => tick (body' a)) c (w a)) (loop test body c a) := by
  induction c generalizing a with
  | zero => exact .pure (0, a)
  | succ c ih =>
    refine (ht a).bind fun go => ?_
    cases go
    exacts [.pure (c + 1, a), (hb a).tick.bind ih]

end Mirrors
end Proc

/-- A program as a procedure. -/
def Program.toProc (G K : Type) [AddGroup G] [Fintype G] {X Y : Shape} :
    {s t : Shape} → Program X Y s t → s.Value G K → Proc (X.Value G K) (Y.Value G K) (t.Value G K)
  | _, _, .operation o, a => .sample (o.run G K a)
  | _, _, .query, x => .query x
  | _, _, .andThen p p', a => p.toProc G K a >>= p'.toProc G K
  | _, _, .both p p', a => do pure (← p.toProc G K a, ← p'.toProc G K a)
  | _, _, @Program.switch _ _ _ _ _ _ test branch, a => do (branch (← test.toProc G K a)).toProc G K a
  | _, _, .loop test body, a => countDown (test.toProc G K) (fun a => .tick (body.toProc G K a)) a.1 a.2

/-- The program `S`, run over `G` and `K`, does what the procedure `P` does, on some encoding of its memory. -/
def SimulatorProgram.Implements {X Y Q R : Shape} {M : Type} (S : SimulatorProgram X Y Q R) (G K : Type)
    [AddGroup G] [Fintype G] (P : Procedure (X.Value G K) (Y.Value G K) (Q.Value G K) (R.Value G K) M) : Prop :=
  ∃ write : M → S.memory.Value G K, Proc.Mirrors id id write (S.start.toProc G K ()) (pure P.start) ∧
    ∀ m a, Proc.Mirrors id id (Prod.map id write) (S.answer.toProc G K (write m, a)) (P.answer m a)

end SumOfPermutations
