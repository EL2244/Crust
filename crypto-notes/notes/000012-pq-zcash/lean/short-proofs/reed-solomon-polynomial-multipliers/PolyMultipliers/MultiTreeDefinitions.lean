import PolyMultipliers.ArgumentDefinitions
/-!
# Definitions for the non-interactive argument with several Merkle trees

Only definitions. Round `i + 1` is the query `chain i`. The query `first`, which carries the root when
there is a single tree, is not needed here.
-/
open scoped NNReal
namespace PolyMultLevels
variable {Tr Tr' Str Ans Col Lab Ext Pos Word : Type}

/-- A public-coin oracle proof: a protocol in which the prover may add ONE oracle word to the messages
before a challenge (`oracle = true`). The tree cannot depend on the words. -/
inductive IOP (Tr : Type) : Type 1
  | done (tr : Tr)
  | send (Msg : Type) (next : Msg → IOP Tr)
  | coin (oracle : Bool) (ε : ℝ≥0) (Ch : Type) [Fintype Ch] (next : Ch → IOP Tr)

namespace IOP
/-- The clear part. -/
def clear : IOP Tr → Proto Tr
  | done tr => .done tr
  | send Msg next => .send Msg fun m => (next m).clear
  | @coin _ _ ε Ch _ next => .coin ε Ch fun c => (next c).clear

/-- The interactive proof: the words are prover messages; `Us` holds those sent so far, oldest first.
So its bad sets may depend on the words sent so far, and on no later one. -/
def full : IOP Tr → List Word → Proto (Tr × List Word)
  | done tr, Us => .done (tr, Us)
  | send Msg next, Us => .send Msg fun m => (next m).full Us
  | @coin _ false ε Ch _ next, Us => .coin ε Ch fun c => (next c).full Us
  | @coin _ true ε Ch _ next, Us => .send Word fun U => .coin ε Ch fun c => (next c).full (Us ++ [U])

/-- Run `π`, then `f` on its clear output. -/
def bind : IOP Tr → (Tr → IOP Tr') → IOP Tr'
  | done tr, f => f tr
  | send Msg next, f => send Msg fun m => (next m).bind f
  | @coin _ b ε Ch _ next, f => coin b ε Ch fun c => (next c).bind f
end IOP

/-- A protocol as an oracle proof that sends no word. -/
def Proto.plain : Proto Tr → IOP Tr
  | done tr => .done tr
  | send Msg next => .send Msg fun m => (next m).plain
  | @coin _ ε Ch _ next => .coin false ε Ch fun c => (next c).plain

/-- Prover messages alone lead to the output `tr` (messages after the last challenge are not hashed). -/
def IOP.Ends (tr : Tr) : IOP Tr → Prop
  | done tr' => tr' = tr
  | send _ next => ∃ m, Ends tr (next m)
  | @coin .. => False

/-- A position: what is left to run, its format, and the roots read so far, oldest first. -/
structure Place (Tr Str Ans Lab : Type) : Type 1 where
  π : IOP Tr
  fmt : π.clear.Format Str Ans
  roots : List Lab

/-- One round: parse the messages from `s`, decode the challenge from `a`, and record the root `l` if
the round has an oracle. -/
def IOP.step (l : Lab) (s : Str) (a : Ans) (roots : List Lab) :
    (π : IOP Tr) → π.clear.Format Str Ans → Option (Place Tr Str Ans Lab)
  | done _, _ => none
  | send _ next, f => (f.1 s).bind fun m => step l s a roots (next m) (f.2 m)
  | @coin _ b _ _ _ next, f => (f.1 a).map fun c => ⟨next c, f.2 c, bif b then roots ++ [l] else roots⟩

variable (log : Log Col Lab Ext Str) (root : Str → Lab) (start : Place Tr Str (Lab × Ext) Lab)

/-- The log holds a chain of `i` rounds that ends in the given label and position; `root s` is the
root inside the string `s` (anything if the round has no oracle). -/
inductive Links : ℕ → Lab → Place Tr Str (Lab × Ext) Lab → Prop
  | init {a} : (.init, a) ∈ log → Links 0 a.1 start
  | round {i l p s a p'} : Links i l p → (.chain i l s, a) ∈ log →
      p.π.step (root s) s a p.roots p.fmt = some p' → Links (i + 1) a.1 p'

/-- The log holds a proof that the verifier accepts: a complete chain with transcript `tr` and the given
roots, and for each `(j, x)` that it reads a path from root `j` to a column, such that `acc` holds. -/
def AcceptsTrees (path : Pos → List Bool) (reads : Tr → Set (ℕ × Pos))
    (acc : Tr → (ℕ → Pos → Col) → Prop) (roots : List Lab) (tr : Tr) : Prop :=
  (∃ i l p, Links log root start i l p ∧ p.π.Ends tr ∧ p.roots = roots) ∧
    ∃ cols : ℕ → Pos → Col, (∀ q ∈ reads tr, ∃ l ∈ roots[q.1]?, Path log 0 l (path q.2) (cols q.1 q.2)) ∧
      acc tr cols

/-- The oracle under a root can be read at any chain query that carries the root: the queries `old`
made before it give the same word as the whole log. -/
def Settled [Inhabited Col] (path : Pos → List Bool) : Prop :=
  ∀ i l s a old, (.chain i l s, a) :: old <:+ log → descent log path (root s) = descent old path (root s)

section Verifier
open scoped Classical
variable {Inp Out Out' : Type}

/-- A deterministic oracle algorithm with an output. -/
inductive Alg (Inp Ans Out : Type)
  | stop (o : Out)
  | ask (x : Inp) (next : Ans → Alg Inp Ans Out)

def Alg.bind : Alg Inp Ans Out → (Out → Alg Inp Ans Out') → Alg Inp Ans Out'
  | stop o, f => f o
  | ask x next, f => ask x fun a => (next a).bind f

/-- Its queries. -/
def Alg.prog : Alg Inp Ans Out → Prog Inp Ans
  | stop _ => .stop
  | ask x next => .ask x fun a => (next a).prog

/-- Its output for the oracle `H`. -/
def Alg.out (H : Inp → Ans) : Alg Inp Ans Out → Out
  | stop o => o
  | ask x next => (next (H x)).out H

/-- A proof string: one string a round, the transcript, the opened columns and their sibling labels. -/
structure Argument (Tr Str Col Lab Pos : Type) where
  strs : List Str
  tr : Tr
  cols : ℕ → Pos → Col
  sib : ℕ × Pos → List Lab

variable (tag : Inp → Query Col Lab Str) (path : Pos → List Bool)

/-- Hash the query `x` and go on with `k`; reject (`none`) if no input encodes it. -/
noncomputable def hashThen (x : Query Col Lab Str) (k : Ans → Alg Inp Ans (Option Out)) :
    Alg Inp Ans (Option Out) := if h : ∃ y, tag y = x then .ask h.choose k else .stop none

/-- Recompute the label at depth `d` from the column `c`, the bits and the siblings below it. -/
noncomputable def checkPath (c : Col) : ℕ → List Bool → List Lab →
    (Lab → Alg Inp (Lab × Ext) (Option Out)) → Alg Inp (Lab × Ext) (Option Out)
  | _, [], _, k => hashThen tag (.leaf c) fun a => k a.1
  | _, _ :: _, [], _ => .stop none
  | d, b :: bits, l' :: sib, k => checkPath c (d + 1) bits sib fun l =>
      hashThen tag (.node d (bif b then l' else l) (bif b then l else l')) fun a => k a.1

/-- Check the paths of all positions that are read. -/
noncomputable def checkPaths (pf : Argument Tr Str Col Lab Pos) (roots : List Lab) :
    List (ℕ × Pos) → Alg Inp (Lab × Ext) (Option (List Lab × Tr))
  | [] => .stop (some (roots, pf.tr))
  | q :: qs => checkPath tag (pf.cols q.1 q.2) 0 (path q.2) (pf.sib q) fun l =>
      if roots[q.1]? = some l then checkPaths pf roots qs else .stop none

/-- Recompute the chain. -/
noncomputable def checkChain (k : Place Tr Str (Lab × Ext) Lab → Alg Inp (Lab × Ext) (Option Out)) :
    List Str → ℕ → Lab → Place Tr Str (Lab × Ext) Lab → Alg Inp (Lab × Ext) (Option Out)
  | [], _, _, p => k p
  | s :: strs, i, l, p => hashThen tag (.chain i l s) fun a =>
      (p.π.step (root s) s a p.roots p.fmt).elim (.stop none) (checkChain k strs (i + 1) a.1)

/-- The verifier. It outputs the roots and the transcript if it accepts. -/
noncomputable def verify (reads : Tr → List (ℕ × Pos)) (acc : Tr → (ℕ → Pos → Col) → Prop)
    (pf : Argument Tr Str Col Lab Pos) : Alg Inp (Lab × Ext) (Option (List Lab × Tr)) :=
  hashThen tag .init fun a => checkChain root tag (fun p => if p.π.Ends pf.tr ∧ acc pf.tr pf.cols then
    checkPaths tag path pf p.roots (reads pf.tr) else .stop none) pf.strs 0 a.1 start
end Verifier

section Stacked
open Polynomial
variable {B K L W M Ch Q St Pa O : Type} [Field B] [Field K] [Field L] [Algebra B K] [Algebra B L]
  [Fintype W] [Fintype M] [Fintype Ch] [Fintype Q] {Dom : Finset B} {s N : ℕ}

/-- The clear transcript of `stacked`. -/
structure Record (K M Ch Q St Pa O : Type) [Field K] (s N : ℕ) where
  past : Pa
  χ : Ch
  g : Fin s → M → degreeLT K N
  st : St
  out : O
  q : Q

/-- Any oracle proof `past` (it may be a bare statement), then the compiled proof with its oracle. -/
noncomputable def stacked (K M : Type) [Field K] (s N : ℕ) (past : IOP Pa) (ε₁ : ℝ≥0)
    (π : Pa → Ch → St → Proto O) (εq : ℝ≥0) (Q : Type) [Fintype Q] :
    IOP (Record K M Ch Q St Pa O s N) :=
  past.bind fun a =>
  .coin true ε₁ Ch fun χ =>
  .send (Fin s → M → degreeLT K N) fun g =>
  .send St fun st =>
  (π a χ st).plain.bind fun o =>
  .coin false εq Q fun q => .done ⟨a, χ, g, st, o, q⟩

/-- The state of the verifier for the oracles `U`: the last oracle has number `idx`, its column at the
point `x` sits at `pos x`, and the final checks `fin` may read the oracles. -/
noncomputable def Record.state (tr : Record K M Ch Q St Pa O s N) (z : Ch → Fin s → W → K[X])
    (off : Col → Fin s → M → K) (row : Col → W → M → B) (idx : Pa → ℕ) (pos : Dom → Pos)
    (fin : Pa → O → (ℕ → Pos → Col) → Final (W × M) L) (U : ℕ → Pos → Col) : State St W M L Dom :=
  Transcript.state ⟨tr.χ, tr.g, tr.st, fin tr.past tr.out U, tr.q⟩ z off row
    fun x => U (idx tr.past) (pos x)
end Stacked
end PolyMultLevels
