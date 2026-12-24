import SumOfPermutations.Definitions
import Shared.Cryptography.Ideal.Basic
import Shared.Probability.Basic

/-!
# Procedures

The simulators are first written in Lean's own language, as *procedures*: trees of random draws, queries and ticks,
where a tick marks one pass through a loop. The folder `Programming` turns them into programs, which take a constant
number of steps for each tick.
-/

noncomputable section
namespace SumOfPermutations
open Cryptography

/-- A random procedure with an oracle from `X` to `Y`. -/
inductive Proc (X Y α : Type) : Type 1
  | ret (a : α)
  | tick (next : Proc X Y α)
  | ask (x : X) (next : Y → Proc X Y α)
  | draw {β : Type} (μ : Law β) (next : β → Proc X Y α)

variable {X Y Q R α β : Type}

namespace Proc

protected def bind : Proc X Y α → (α → Proc X Y β) → Proc X Y β
  | ret a, f => f a
  | tick next, f => tick (next.bind f)
  | ask x next, f => ask x fun y => (next y).bind f
  | draw μ next, f => draw μ fun b => (next b).bind f

instance : Monad (Proc X Y) where
  pure := ret
  bind := Proc.bind

@[simp] theorem ret_bind (a : α) (f : α → Proc X Y β) : ret a >>= f = f a := rfl
@[simp] theorem tick_bind (p : Proc X Y α) (f : α → Proc X Y β) : tick p >>= f = tick (p >>= f) := rfl
@[simp] theorem ask_bind (x : X) (k : Y → Proc X Y α) (f : α → Proc X Y β) : ask x k >>= f = ask x fun y => k y >>= f := rfl
@[simp] theorem draw_bind {γ : Type} (μ : Law γ) (k : γ → Proc X Y α) (f : α → Proc X Y β) :
    draw μ k >>= f = draw μ fun b => k b >>= f := rfl

instance : LawfulMonad (Proc X Y) := LawfulMonad.mk'
  (id_map := fun p => by
    show p >>= ret = p
    induction p <;> simp [*])
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun p _ _ => by induction p <;> simp [*])

def query (x : X) : Proc X Y Y := ask x ret
def sample (μ : Law α) : Proc X Y α := draw μ ret

/-- Run the body while the test holds, paying one unit of credit and one tick each time. Returns the credit that is
left. -/
def loop (test : α → Bool) (body : α → Proc X Y α) : ℕ → α → Proc X Y (ℕ × α) :=
  countDown (fun a => pure (test a)) fun a => tick (body a)

theorem loop_succ (test : α → Bool) (body : α → Proc X Y α) (c : ℕ) (a : α) :
    loop test body (c + 1) a = if test a then tick (body a >>= loop test body c) else pure (c + 1, a) := rfl

/-- The law of the result when the oracle is `F`. -/
def run (F : X → Y) : Proc X Y α → Law α
  | ret a => .pure a
  | tick next => next.run F
  | ask x next => (next (F x)).run F
  | draw μ next => μ.bind fun b => (next b).run F

@[simp] theorem run_pure (F : X → Y) (a : α) : (pure a : Proc X Y α).run F = .pure a := rfl
@[simp] theorem run_tick (F : X → Y) (p : Proc X Y α) : (tick p).run F = p.run F := rfl
@[simp] theorem run_query (F : X → Y) (x : X) : (query x).run F = .pure (F x) := rfl
@[simp] theorem run_sample (F : X → Y) (μ : Law α) : (sample μ : Proc X Y α).run F = μ := rfl

@[simp] theorem run_bind (F : X → Y) (p : Proc X Y α) (f : α → Proc X Y β) :
    (p >>= f).run F = (p.run F).bind fun a => (f a).run F := by
  induction p <;> simp [run, *]

/-- The procedure never overdraws the budget `r`, if a tick costs `a`, a query costs `b`, and `reserve` must be left at
the end. -/
def Within (a b : ℝ) (reserve : α → ℝ) : Proc X Y α → ℝ → Prop
  | ret x, r => reserve x ≤ r
  | tick next, r => next.Within a b reserve (r - a)
  | ask _ next, r => ∀ y, (next y).Within a b reserve (r - b)
  | draw _ next, r => ∀ c, (next c).Within a b reserve r

/-- Answer each query by calling a subroutine, which has a memory of its own. -/
def handle {X' Y' σ : Type} (sub : σ → X → Proc X' Y' (Y × σ)) : Proc X Y α → σ → Proc X' Y' (α × σ)
  | ret a, s => ret (a, s)
  | tick next, s => tick (next.handle sub s)
  | ask x next, s => sub s x >>= fun r => (next r.1).handle sub r.2
  | draw μ next, s => draw μ fun b => (next b).handle sub s

/-- Ask `f x` in place of `x`. -/
def rename {X' : Type} (f : X → X') : Proc X Y α → Proc X' Y α
  | ret a => ret a
  | tick next => tick (next.rename f)
  | ask x next => ask (f x) fun y => (next y).rename f
  | draw μ next => draw μ fun b => (next b).rename f

end Proc

/-- A simulator written as a procedure, with memory `M`. -/
structure Procedure (X Y Q R M : Type) : Type 1 where
  start : M
  answer : M → Q → Proc X Y (R × M)

namespace Procedure
variable {M : Type} (S : Procedure X Y Q R M)

/-- The distinguisher and the simulator together, as one procedure. -/
def interact : QueryAlg (X ⊕ Q) (Y ⊕ R) Bool → M → Proc X Y Bool
  | .ret b, _ => pure b
  | .ask (.inl x) next, m => Proc.query x >>= fun y => interact (next (.inl y)) m
  | .ask (.inr a) next, m => S.answer m a >>= fun r => interact (next (.inr r.1)) r.2

/-- If a tick costs `a` and a query costs `b`, the simulator can live on some initial savings and a fixed income for
each answer. -/
def LivesOn (a b savings income : ℝ) : Prop :=
  ∃ credit : M → ℝ, (∀ m, 0 ≤ credit m) ∧ credit S.start ≤ savings ∧
    ∀ m q, (S.answer m q).Within a b (fun r => credit r.2) (credit m + income)

/-- The simulator answers `q` queries with at most `2 q + n` queries and `c (q + n)` ticks. -/
def IsFast (n c : ℝ) : Prop := S.LivesOn 0 1 n 2 ∧ S.LivesOn 1 0 (c * n) c

/-- As `SimulatorProgram.Simulates`. -/
def Simulates [Finite X] [Finite Y] [Nonempty Y] (C : Construction X Y Q R) (q : ℕ) (ε : ℝ) : Prop :=
  ∀ D, D.AtMost q → |C.primitive.pr (fun P => D.run (Sum.map (C.function P) P) = true) -
    (randomOracle X Y).ex fun F => ((S.interact D S.start).run F).pr (· = true)| ≤ ε

end Procedure

/-- The expected number of ticks when the oracle is `F`. -/
def Proc.meanTicks (F : X → Y) : Proc X Y α → ℝ
  | .ret _ => 0
  | .tick next => 1 + next.meanTicks F
  | .ask x next => (next (F x)).meanTicks F
  | .draw μ next => μ.ex fun b => (next b).meanTicks F

/-- As `SimulatorProgram.IsPrompt`, in ticks. -/
def Procedure.IsPrompt {M : Type} [Finite X] [Finite Y] [Nonempty Y] (S : Procedure X Y Q R M) (q : ℕ) (c : ℝ) : Prop :=
  ∀ A : QueryAlg (X ⊕ Q) (Y ⊕ R) Q, A.AtMost q →
    (randomOracle X Y).ex (S.interact (A.bind fun a => .ask (.inr a) fun _ => .ret true) S.start).meanTicks ≤
      (randomOracle X Y).ex (S.interact (A.bind fun _ => .ret true) S.start).meanTicks + c

end SumOfPermutations
