import EitherKEM.Definitions.Assumptions
import EitherKEM.Programs.Classical
import OneInstance.Statements
import Shared.Probability.Basic
/-!
# The solver may run tests that are programs

The hybrid argument of the companion paper (note 000059) holds for every class of algorithms whose costs add. Here the class consists
of the circuits that make random choices and run tests. Every run gets its own part of the random function.
-/
noncomputable section
namespace EitherKEM
open Classical ShannonKEM.KEM
open ShannonKEM (Bits)
open Complexity (HasCirc IsProj Idx bits len)

/-- Each run of a test has its own label. -/
abbrev Label : Type := Bits (Fin 600)

/-- The random function of one run. -/
abbrev RunFunction : Type := Bits (Fin 2664) → Bits (Fin 1088)

/-- The part of the solver's random function whose inputs begin with the label `z`. -/
def runFunction (R : Bits (Fin (3 * 1088)) → Bits (Fin 1088)) (z : Label) : RunFunction :=
  fun x => R (Fin.append (m := 600) (n := 2664) z x)

/-- For every label, a program of cost `c` performs the test with that part of the random function. -/
def IsTest (classical : Prop) {X : Type} [Wired X] (test : X → Law Bool) (c : ℕ) : Prop :=
  ∃ F : RunFunction → X → ℝ, (∀ x, (unif RunFunction).ex (F · x) = (test x).mass true) ∧
    ∀ z, ∃ M : QuantumProgram randomFunction (Idx X) Unit, M.classicalCost + 2 ^ 12 * M.gates ≤ c ∧
      (classical → M.gates = 0) ∧ ∀ R x, M.accepts (fun _ => R) (bits x) = F (runFunction R z) x

/-- The algorithms that are put together from circuits, tests and random choices. -/
inductive Solver (classical : Prop) : ∀ {X Y : Type} [Wired X] [Wired Y], (X → Law Y) → ℕ → Prop
  | circuit {X Y : Type} [Wired X] [Wired Y] {f : X → Y} {c : ℕ} :
    HasCirc f c → Solver classical (fun x => .pure (f x)) c
  | test {X : Type} [Wired X] {test : X → Law Bool} {c : ℕ} :
    IsTest classical test c → Solver classical test (c + len X + 2)
  | share {X Y Z : Type} [Wired X] [Wired Y] [Wired Z] {f : X → Law Y} {g : X × Y → Law Z} {c d : ℕ} :
    Solver classical f c → Solver classical g d → Solver classical (fun x => (f x).bind fun y => g (x, y)) (c + d)
  | comp_proj {X Y Z : Type} [Wired X] [Wired Y] [Wired Z] {f : Y → Law Z} {w : X → Y} {c : ℕ} :
    Solver classical f c → IsProj w → Solver classical (fun x => f (w x)) c
  | draw {Ω X Y : Type} [Wired X] [Wired Y] (μ : Law Ω) {f : Ω → X → Law Y} {c : ℕ} :
    (∀ ω, Solver classical (f ω) c) → Solver classical (fun x => μ.bind (f · x)) c
  | mono {X Y : Type} [Wired X] [Wired Y] {f : X → Law Y} {c d : ℕ} :
    Solver classical f c → c ≤ d → Solver classical f d

/-- If `classical` holds, the tests have no quantum gates. -/
def solvers (classical : Prop) : OneInstance.Algorithms := ⟨Solver classical⟩

theorem solvers_costsAdd (classical : Prop) : (solvers classical).CostsAdd := by
  intro Q R X Y _ _ _ _ F A runs gates T box (inside : Solver classical A T)
  induction box with
  | output h => exact (Solver.circuit h).mono (Nat.le_add_left _ _)
  | draw μ _ each => exact Solver.draw μ each
  | run h _ rest =>
    have whole := (Solver.circuit h).share <| (inside.comp_proj IsProj.id.snd.fst).share <|
      Solver.comp_proj rest (IsProj.id.snd.prodMk IsProj.id.fst.snd.snd)
    simp only [Law.pure_bind] at whole
    exact whole.mono (by rw [Nat.succ_mul]; omega)

end EitherKEM
