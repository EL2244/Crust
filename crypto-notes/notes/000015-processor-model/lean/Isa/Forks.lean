import Isa.Run
/-!
# Which way a branch goes

An event does not say whether a branch is taken.  The address of the next event does, unless the target of the branch is the
next instruction of the program.  The audit tests every program for such a branch (`forks`); `ForksSound.lean` shows that
without one the trace fixes the way of every branch.
-/
namespace Isa
open Core X86

/-- The words that the step loads. -/
def Core.Micro.loaded (μ : Micro) (sym : Sym → W) (nx : W) (s : State) : Nat → W :=
  match μ.acc with
  | some x => if x.load then s.mem.word (x.addr.eval sym nx s.reg fun _ => 0) x.size else fun _ => 0
  | none => fun _ => 0

/-- Whether the instruction at hand, if it is a conditional branch, jumps. -/
def taken (env : Env) (s : State) : Option Bool := do
  let (i, nx) ← env.code s.rip
  let μ ← sem i
  match μ.next with
  | .branch c _ => some (c.eval env.sym nx s.reg (μ.loaded env.sym nx s) != 0)
  | _ => none

/-- The same for each step of a run. -/
def ways (env : Env) : Nat → (Nat → Loc → W) → State → List (Option Bool)
  | 0, _, _ => []
  | n + 1, u, s => taken env s :: match step env (u 0) s with
    | some (s', _) => ways env n (fun t => u (t + 1)) s'
    | none => []

/-- The target of each conditional branch is an instruction of the program, and not the one that follows the branch. -/
def forks (p : Program) : Bool :=
  let n := p.code.length
  p.code.zipIdx.all fun (ins, i) => match ((sem ins).map Micro.next : Option Next) with
    | some (.branch _ (.sym (.code j))) => j != i + 1 && j < n
    | some (.branch ..) => false
    | _ => true

/-- The environment holds the code of the program, each instruction at an address of its own, and no other code. -/
structure Alone (env : Env) (p : Program) : Prop where
  loaded : Loaded env p
  apart : ∀ i j, i ≤ p.code.length → j ≤ p.code.length → env.sym (.code i) = env.sym (.code j) → i = j
  only : ∀ a x, env.code a = some x → ∃ i, i < p.code.length ∧ a = env.sym (.code i)

/-- The address lies outside the program. -/
def Outside (env : Env) (p : Program) (a : W) : Prop := ∀ j, j ≤ p.code.length → a ≠ env.sym (.code j)

end Isa
