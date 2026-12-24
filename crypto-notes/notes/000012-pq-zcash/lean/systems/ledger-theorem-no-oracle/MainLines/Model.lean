import Extraction.Filter
import Extraction.Tree
import Extraction.Merkle
/-! IOPs with column knowledge, proof systems, main lines, the extractor Ext and the finders F_i. Rounds and positions count from 0:
round i counted from 1 is i - 1 here, and last = r - 1. All proof types share carrier types. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
namespace TapeTheorems

/-- No challenge of the prefix is bad. A prefix lists (ρ_i, m_(i+1)), newest first. -/
def Good {Chal Msg : Type} (B : List (Chal × Msg) → Chal → Prop) : List (Chal × Msg) → Prop
  | [] => True
  | e :: c => ¬ B c e.1 ∧ Good B c

/-- An IOP with one oracle and column knowledge. -/
structure IOP (Inst Msg Sym Chal Wit : Type) [Fintype Chal] where
  last : ℕ
  ℓ : ℕ
  law : ℕ → Law Chal
  pos : Chal → Finset ℕ
  pos_ne : ∀ ρ, (pos ρ).Nonempty
  pos_sub : ∀ ρ, pos ρ ⊆ range ℓ
  V : Inst → List (Chal × Msg) → Chal → (ℕ → Sym) → Prop
  V_local : ∀ X c ρ f f', (∀ p ∈ pos ρ, f p = f' p) → V X c ρ f → V X c ρ f'
  R : Inst → Wit → Prop
  ε : ℕ → ℝ
  ε0 : ∀ i, 0 ≤ ε i
  B : Inst → (ℕ → Sym) → List (Chal × Msg) → Chal → Prop
  B_small : ∀ X f c, c.length < last → (law c.length).P (B X f c) ≤ ε c.length
  Dec : Inst → List (Chal × Msg) → (ℕ → Option Sym) → Wit
  CK : ∀ X f c, c.length = last → Good (B X f) c → ∀ A ⊆ range ℓ,
    ε last < (law last).P (fun ρ => pos ρ ⊆ A ∧ V X c ρ f) →
    R X (Dec X c fun p => if p ∈ A then some (f p) else none)

/-- τ_1 = (y, rt, ν_1) and τ_i = (τ_(i-1), m_i, ν_i). -/
inductive Tau (Port Hash Nonce Msg : Type) where
  | first (y : Port) (rt : Hash) (ν : Nonce)
  | next (τ : Tau Port Hash Nonce Msg) (m : Msg) (ν : Nonce)

/-- The proof types, the fixed function h, digests, grinding lengths; also the K_i and the
label rule (none: labels are empty; some g: a label is a preimage under h of g(ports)). -/
structure Sys where
  (Ty Stmt Port Msg Sym Chal Wit Nonce Salt Str Hash Dig Link : Type)
  [finTy : Fintype Ty] [finChal : Fintype Chal] [finLink : Fintype Link] [neLink : Nonempty Link]
  [inhSym : Inhabited Sym]
  iop : Ty → IOP (Stmt × Port) Msg Sym Chal Wit
  h : Str → Hash
  leaf : Salt × Sym → Str
  leaf_inj : Function.Injective leaf
  node : Hash × Hash → Str
  node_inj : Function.Injective node
  depth : Ty → ℕ
  D : Ty → ℕ → Tau Port Hash Nonce Msg → Dig
  b : Ty → ℕ → ℕ
  K : Ty → ℕ → ℕ
  lab : Ty → Option (Port → Hash)
attribute [instance] Sys.finTy Sys.finChal Sys.finLink Sys.neLink Sys.inhSym

namespace Sys
variable (S : Sys)
/-- q_i = (id, i, x, d_1..d_i, lk_(i-1)); digests newest first. -/
structure Query where
  id : S.Ty
  i : ℕ
  x : S.Stmt
  ds : List S.Dig
  lk : Option S.Link
abbrev Ans := S.Link × S.Chal
abbrev Val := Tau S.Port S.Hash S.Nonce S.Msg × Option S.Str
/-- Sampling: g = 0 with probability 2^-b, then a uniform link and a challenge. -/
noncomputable def oracle : Oracle S.Query S.Ans where
  γ q := (1 / 2) ^ S.b q.id q.i
  γ0 _ := by positivity
  γ1 _ := pow_le_one₀ (by norm_num) (by norm_num)
  law q := (Law.uniform S.Link).prod ((S.iop q.id).law q.i)
structure Opening where
  col : S.Sym
  salt : S.Salt
  path : List S.Hash
/-- An opened proof: record (id, x, d, ρ), the links that Derive saw, body (y, rt, ν, m, opn), label β. -/
structure Proof where
  id : S.Ty
  x : S.Stmt
  d : ℕ → S.Dig
  ρ : ℕ → S.Chal
  lk : ℕ → S.Link
  y : S.Port
  rt : S.Hash
  ν : ℕ → S.Nonce
  m : ℕ → S.Msg
  opn : ℕ → S.Opening
  β : Option S.Str
/-- Sum over all kinds (type, round). -/
noncomputable def sumKinds (f : S.Ty → ℕ → ℝ) : ℝ := ∑ id, ∑ i ∈ range ((S.iop id).last + 1), f id i
/-- The values in U solve problem S_i: K_i + 1 inputs of D_i with one output, or two labels that collide. -/
def Solves (id : S.Ty) (i : ℕ) (U : Finset S.Val) : Prop :=
  (S.K id i + 1 ≤ #(U.image Prod.fst) ∧ ∃ d, ∀ u ∈ U, S.D id i u.1 = d) ∨
  ∃ u ∈ U, ∃ u' ∈ U, ∃ a a', u.2 = some a ∧ u'.2 = some a' ∧ Coll S.h (a, a')

namespace Proof
variable {S} (π : S.Proof)
def last : ℕ := (S.iop π.id).last
def τ : ℕ → Tau S.Port S.Hash S.Nonce S.Msg
  | 0 => .first π.y π.rt (π.ν 0)
  | i+1 => .next (τ i) (π.m (i+1)) (π.ν (i+1))
def ds : ℕ → List S.Dig
  | 0 => [π.d 0]
  | i+1 => π.d (i+1) :: ds i
def q : ℕ → S.Query
  | 0 => ⟨π.id, 0, π.x, π.ds 0, none⟩
  | i+1 => ⟨π.id, i+1, π.x, π.ds (i+1), some (π.lk i)⟩
/-- The prefix before challenge i, without the instance. -/
def c : ℕ → List (S.Chal × S.Msg)
  | 0 => []
  | i+1 => (π.ρ i, π.m (i+1)) :: c i
def pos : Finset ℕ := (S.iop π.id).pos (π.ρ π.last)
def val (i : ℕ) : S.Val := (π.τ i, π.β)
/-- The queries of Derive with their answers. -/
def trace : List (S.Query × S.Ans) := (List.range (π.last + 1)).map fun i => (π.q i, π.lk i, π.ρ i)
/-- Check: digests, paths, IOP verifier. -/
def Check : Prop :=
  (∀ i ≤ π.last, π.d i = S.D π.id i (π.τ i)) ∧
  (∀ p ∈ π.pos, (π.opn p).path.length = S.depth π.id ∧
    climb S.h S.node (S.h (S.leaf ((π.opn p).salt, (π.opn p).col))) p (π.opn p).path = π.rt) ∧
  (S.iop π.id).V (π.x, π.y) (π.c π.last) (π.ρ π.last) fun p => (π.opn p).col
def LabelOK : Prop :=
  match S.lab π.id with
  | none => π.β = none
  | some g => ∃ a, π.β = some a ∧ S.h a = g π.y
def Witness (w : S.Wit) : Prop := (S.iop π.id).R (π.x, π.y) w
end Proof
end Sys

/-- The sampled queries with g = 0 on a run, in order, with their answers. -/
def Tree.qlog {Qry Ans : Type} (t : Tree Qry Ans) (H : t.Run) : List (Qry × Ans) :=
  (t.log H).map fun e => (t.qry e.1, e.2)

/-- A main line. -/
structure MainLine (S : Sys) where
  t : Tree S.Query S.Ans
  Out : t.Run → Finset S.Proof
  /-- only new queries are sampled -/
  fresh : ∀ H, ((t.qlog H).map Prod.fst).Nodup
  check : ∀ H, ∀ π ∈ Out H, π.Check
  /-- the record is the output of Derive and its queries were sampled in order -/
  order : ∀ H, ∀ π ∈ Out H, π.trace.Sublist (t.qlog H)
  firsts : ∀ H, ∀ π ∈ Out H, ∀ π' ∈ Out H, π.q 0 = π'.q 0 → π = π'
  label : ∀ H, ∀ π ∈ Out H, π.LabelOK

/-- What the extractor returns for one proof. -/
inductive Res (S : Sys) where
  | nothing
  | coll (x : S.Str × S.Str)
  | wit (w : S.Wit)

namespace MainLine
variable {S : Sys} (M : MainLine S)
abbrev Run := M.t.Run
abbrev Fork := M.t.Fork
abbrev Tapes := M.Fork → List M.Run
noncomputable abbrev law : Law M.Run := M.t.law S.oracle
/-- N_i: expected number of fork points of kind (id, i) on a run. -/
noncomputable def N (id : S.Ty) (i : ℕ) : ℝ :=
  M.law.E fun H => ((M.t.qlog H).map fun e => ind (e.1.id = id ∧ e.1.i = i)).sum
/-- H goes through s. -/
def On (s : M.Fork) (H : M.Run) : Prop := ∃ a, (s, a) ∈ M.t.log H
/-- π ∈ Out(H) has one of its queries at s. -/
def At (s : M.Fork) (H : M.Run) (π : S.Proof) : Prop :=
  M.On s H ∧ π ∈ M.Out H ∧ (M.t.qry s).i ≤ π.last ∧ π.q (M.t.qry s).i = M.t.qry s
/-- The proof at s, if any (it is unique: prf_eq). -/
noncomputable def prf (s : M.Fork) (H : M.Run) : Option S.Proof :=
  if h : ∃ π, M.At s H π then some h.choose else none
/-- The value of H at s. -/
noncomputable def val (s : M.Fork) (H : M.Run) : Option S.Val := (M.prf s H).map fun π => π.val (M.t.qry s).i
/-- The positions that the proof at s opens. -/
noncomputable def posAt (s : M.Fork) (H : M.Run) : Finset ℕ := (M.prf s H).elim ∅ fun π => π.pos
/-- s_i(π) (it exists and is unique: node_spec, node_eq). -/
noncomputable def node (H : M.Run) (π : S.Proof) (i : ℕ) : Option M.Fork :=
  if h : ∃ s, M.On s H ∧ M.t.qry s = π.q i then some h.choose else none
/-- The opening at p in the first draw of value u that opens p. -/
noncomputable def table (s : M.Fork) (u : S.Val) (p : ℕ) : List M.Run → Option S.Opening
  | [] => none
  | a :: l => if M.val s a = some u ∧ p ∈ M.posAt s a then (M.prf s a).map fun π => π.opn p else table s u p l

/-- Draws that Ext reads for π on the tape l of s. -/
noncomputable def reads (s : M.Fork) (π : S.Proof) (l : List M.Run) : ℕ :=
  eReads (M.val s) (S.K π.id 0) (M.posAt s) (π.val 0) π.pos l
/-- Compare the columns of π with the table of the draws seen: a collision from two paths, or Dec. -/
noncomputable def close (s : M.Fork) (π : S.Proof) (seen : List M.Run) : Res S :=
  if h : ∃ z : ℕ × S.Opening, z.1 ∈ π.pos ∧ M.table s (π.val 0) z.1 seen = some z.2 ∧ z.2.col ≠ (π.opn z.1).col then
    let p := h.choose.1; let o := h.choose.2; let o' := π.opn p
    .coll (clash S.h S.node (S.leaf (o.salt, o.col)) (S.leaf (o'.salt, o'.col)) p o.path o'.path)
  else .wit ((S.iop π.id).Dec (π.x, π.y) (π.c π.last) fun p => (M.table s (π.val 0) p seen).map (·.col))
/-- What Ext returns for π from the draws it has seen. -/
noncomputable def finish (s : M.Fork) (π : S.Proof) (seen : List M.Run) : Res S :=
  if filt (M.val s) (S.K π.id 0) (π.val 0) ∅ seen = .pass ∧ π.pos ⊆ opened (M.val s) (M.posAt s) (π.val 0) seen then
    M.close s π seen
  else .nothing
/-- Extractor Ext on π. -/
noncomputable def Ext (H : M.Run) (tp : M.Tapes) (π : S.Proof) : Res S :=
  (M.node H π 0).elim .nothing fun s => M.finish s π ((tp s).take (M.reads s π (tp s)))
/-- Ext outputs a collision of h or a witness for every opened proof. -/
def ExtOk (H : M.Run) (tp : M.Tapes) : Prop :=
  (∃ π ∈ M.Out H, ∃ x, M.Ext H tp π = .coll x ∧ Coll S.h x) ∨
  ∀ π ∈ M.Out H, ∃ w, M.Ext H tp π = .wit w ∧ π.Witness w
/-- Runs of M that Ext makes. -/
noncomputable def ExtRuns (H : M.Run) (tp : M.Tapes) : ℕ :=
  1 + ∑ π ∈ M.Out H, (M.node H π 0).elim 0 fun s => M.reads s π (tp s)

/-- Finder F_i on π: the filter for the value of π at s_i(π). -/
noncomputable def Fil (i : ℕ) (H : M.Run) (tp : M.Tapes) (π : S.Proof) : Verdict S.Val :=
  (M.node H π i).elim .undecided fun s => filt (M.val s) (S.K π.id i) (π.val i) ∅ (tp s)
/-- A filter of F_i fails. -/
def FWin (id : S.Ty) (i : ℕ) (H : M.Run) (tp : M.Tapes) : Prop :=
  ∃ π ∈ M.Out H, π.id = id ∧ ∃ U, M.Fil i H tp π = .fail U
/-- Runs of M that F_i makes. -/
noncomputable def FRuns (id : S.Ty) (i : ℕ) (H : M.Run) (tp : M.Tapes) : ℕ :=
  1 + ∑ π ∈ M.Out H with π.id = id,
    (M.node H π i).elim 0 fun s => fReads (M.val s) (S.K π.id i) (π.val i) ∅ (tp s)

/-- The probability space: the main run and, independently, n draws for every fork point. -/
noncomputable def space (n : ℕ) : Law (M.Run × (M.Fork → Fin n → M.Run)) :=
  M.law.prod (Law.pi fun s => Law.pi fun _ => M.t.draw S.oracle s)
/-- Mean and probability over the main run and tapes of length n. -/
noncomputable def Mean (n : ℕ) (f : M.Run → M.Tapes → ℝ) : ℝ :=
  (M.space n).E fun ω => f ω.1 fun s => List.ofFn (ω.2 s)
noncomputable def Pr (n : ℕ) (A : M.Run → M.Tapes → Prop) : ℝ := M.Mean n fun H tp => ind (A H tp)
end MainLine
end TapeTheorems
