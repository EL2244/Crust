import NodeHiding.ProofDraws
/-! Operations, releases, the branch. -/
open Finset Classical
noncomputable section
namespace NodeHiding
open Reproofs Law

/-- an operation: inner steps with any laws (none: the step fails), then the input of the last hiding step -/
inductive Op (Ob In : Type)
  | last (i : In)
  | inner (μ : Law (Option Ob)) (k : Ob → Op Ob In)
def Op.run {Ob In : Type} : Op Ob In → Law (Option In)
  | last i => ret (some i)
  | inner μ k => μ.bind fun o => match o with
    | none => ret none
    | some o => (k o).run
/-- the last step is valid unless an earlier one fails -/
def Op.Ok {Ob In : Type} (V : In → Prop) : Op Ob In → Prop
  | last i => V i
  | inner μ k => ∀ o, μ.w (some o) ≠ 0 → (k o).Ok V

/-- The release game on one side.  After a failure the answer is bad q; else it is rel q of the last
step (the object, its seal, a wrapper with own coins).  State: attempts left, whether an inner step failed. -/
def releases {Req In Rc Ob Ans : Type} (A : Adversary Req Ans) (inn : Req → Law (Option In)) (bad : Req → Law Ans)
    (att : Req → In → Law Rc) (res : Req → Rc → Option Ob) (rel : Req → List Rc × Option Ob → Law Ans)
    (cap N Q : ℕ) : Law (Bool × ℕ × Bool) :=
  playS A (fun s q => (inn q).bind fun o => o.elim ((bad q).map fun a => (a, s.1, true)) fun i =>
    (retry (att q i) (res q) (min cap s.1)).bind fun r => (rel q r).map fun a => (a, s.1 - r.1.length, s.2))
    N (Q, false) []

/-- the application step with the branch: the root is the app's output, or 𝖥(td) = τ and the root is free -/
def branch {Id Rt Dt Td Tau : Type} (app : Id → List Rt → Dt → Rt → Prop) (Fn : Td → Tau) (τ : Tau)
    (i : Id) (rs : List Rt) (d : Dt × Option Td) (r : Rt) : Prop :=
  d.2.elim (app i rs d.1 r) fun td => Fn td = τ ∧ ∃ r', app i rs d.1 r'
/-- Sim's input: the base input with ψ = 1 -/
def simIn {Ch Dt Td : Type} (td : Td) (base : Ch × Dt × Option Td) : Ch × Dt × Option Td := (base.1, base.2.1, some td)
/-- the advantage of B in telling 𝖥(td) from uniform -/
def prg {Td Tau : Type} [Finite Td] [Nonempty Td] [Finite Tau] [Nonempty Tau] (Fn : Td → Tau) (B : Tau → Law Bool) : ℝ :=
  adv ((unif Tau).bind B) ((unif Td).bind fun td => B (Fn td))
end NodeHiding
