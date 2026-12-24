import PrunedLedger.Caches
import PrunedLedger.LinkedFileTokens
import Mathlib.Data.Nat.Log
/-! Derivations, stamps, derived chains and true words, for rows of all four files; Eo rows use cid = br. -/
namespace PrunedLedger.M
variable (T : Table) (H : Hash Nat) (S : Scheme Nat) (G : Tokens) (dc : Nat) (r : Row)
def jt (b : Bool) : Tag := if b then .jn else .ls
/-- what a node takes besides 0 and the words of its children -/
inductive Take | join (b : Bool) (u v : Nat) | split (b : Bool) (u v : Nat)
  | ok (p : Pol) (m : Nat) (src : Option (Nat × List Nat)) (l : List Slot) (need : Nat) (set : List Nat)
  | grow (need m avk : Nat) (set set' : List Nat)
  | si (A tx j Ap : Nat) (a : Au) (set : List Nat) | dl (A cc : Nat) (k : LinkedMode.Lk) | dr (s ot t : Nat)
  deriving DecidableEq
def Take.adds : Take → List Nat
  | .join b u v => [H (jt b) [u, v]] | .split _ u v => [u, v] | .ok p m _ _ n t => [okW H n t m (p.avk H)]
  | .si A tx j Ap .. => [sItem H A tx j Ap] | .dl A cc _ => [H .dl [A, cc]]
  | .dr s ot _ => [H .dr [s, ot]] | .grow n m avk _ t => [okW H n t m avk]
def Take.Ok (tk : List Nat) : Take → Prop
  | .join _ u v => u ∈ tk ∧ v ∈ tk | .split b u v => H (jt b) [u, v] ∈ tk
  | .ok p m none l n t => r.file = .Cy ∧ 1 ≤ p.thr ∧ Adds H S p.root m l p.thr [] n t
  | .ok p m (some x) l n t => r.file = .Cy ∧ okW H x.1 x.2 m (p.avk H) ∈ tk ∧ Adds H S p.root m l x.1 x.2 n t
  | .si A tx j Ap a t => r.file = .Q ∧ a.Q (T.par r) H S r.lam A j tx ∨ r.file = .Sp ∧ a.Sp (T.par r) H S r.lam A Ap j tx ∨
      r.file = .Cy ∧ a.SRange (T.par r) H A j ∧ okW H 0 t (a.msg H tx) (a.avk H) ∈ tk
  | .dl A cc k => r.file = .Eo ∧ k.Ok (T.par r) H G r.br A cc
  | .dr s ot t => r.file = .Eo ∧ G.ver ot s t = true
  | .grow n m avk t t' => okW H n t m avk ∈ tk ∧ t ⊆ t'
def Takes (W : Nat) : List Take → List Nat → Prop
  | [], tk => W ∈ tk | t :: l, tk => t.Ok T H S G r tk ∧ Takes W l (t.adds H ++ tk)
def Au.calls (a : Au) (j : Nat) : List Call := a.calls1 H ++ a.slots.flatMap (·.calls H) ++
  if r.file = .Sp ∨ r.file = .Eo then a.callsW H r.lam j else []
def Take.calls : Take → List Call
  | .join b u v | .split b u v => [(jt b, [u, v])]
  | .ok p m x l n t => (.ok, n :: m :: p.avk H :: t) :: x.toList.map (fun x => (.ok, x.1 :: m :: p.avk H :: x.2)) ++
      p.calls ++ l.flatMap (·.calls H)
  | .si A tx j Ap a t => (.is, [A, tx, j, Ap]) :: (.msg, [tx, a.lo, a.hi]) :: a.calls H r j ++
      if r.file = .Cy then [(.ok, 0 :: a.msg H tx :: a.avk H :: t)] else []
  | .dl A cc k => (.dl, [A, cc]) :: k.calls H r.br
  | .dr s ot _ => [(.dr, [s, ot])]
  | .grow n m avk t t' => [(.ok, n :: m :: avk :: t'), (.ok, n :: m :: avk :: t)]
def Take.slots : Take → List Slot | .ok _ _ _ l .. => l | .si _ _ _ _ a _ => a.slots | .dl _ _ k => k.a.slots | _ => []

/-- pay has no cache, val has one with its lifts; a child of a node is (W_i, an_i, lifts) -/
inductive Step | pay (x : Inst) (w : Wit) (sp : Nat) (c : Option (Child × List Lift))
  | node (an : Nat) (kids : List (Nat × Nat × List Lift)) (l : List Take) (W : Nat) | cache (s : CStep)
  deriving DecidableEq
def Step.call : Step → Call
  | .pay x .. => (.it, [H .iv x.body, x.an]) | .node an _ _ W => (.it, [W, an])
  | .cache s => (.cr, (s.cache H).args H dc)
def Step.out (s : Step) : Nat := (s.call H dc).val H
def Step.Ok (outs : List Nat) : Step → Prop
  | .pay x w sp none => VRest H (T.par r) x w sp ∧ V8 (T.par r) H x w
  | .pay x w sp (some c) => VRest H (T.par r) x w sp ∧ c.1.Ok H dc outs ∧ Lifts T H c.1.an c.2 x.an ∧
      ∀ s ∈ w.spends, s.2.birth T.P < x.e → ∃ f0 ≤ s.2.birth T.P, .un f0 x.e (s.1.mk' H) ∈ c.1.facts
  | .node an kids l W => (∀ k ∈ kids, H .it [k.1, k.2.1] ∈ outs ∧ ((k.2.1 = 0 ∨ Lifts T H k.2.1 k.2.2 an) ∨
        ∃ n m avk t t', .grow n m avk t t' ∈ l ∧ k.1 = okW H n t m avk)) ∧   -- any anchor, if the word opens as an ok
      Takes T H S G r W l (0 :: kids.map (·.1))
  | .cache s => s.Ok T H dc outs
def Step.calls (s : Step) : List Call := s.call H dc :: match s with
  | .pay x w sp c => (.iv, x.body) :: (.an, [x.e, w.rt, w.hist, sp]) :: (w.calls (T.par r) H x).tail ++
      c.toList.flatMap fun c => c.1.calls H ++ c.2.flatMap (·.calls H)
  | .node _ kids l _ => kids.flatMap (fun k => (.it, [k.1, k.2.1]) :: k.2.2.flatMap (·.calls H)) ++
      l.flatMap (·.calls H r)
  | .cache s => s.calls H dc
def Step.takes : Step → List Take | .node _ _ l _ => l | _ => []
/-- a derivation of row r, the last step first -/
def Der : List Step → Prop | [] => True | s :: ds => s.Ok T H S G dc r (ds.map (·.out H dc)) ∧ Der ds
def derCalls (ds : List Step) : List Call := ds.flatMap (·.calls T H dc r)
def slotsOf (ds : List Step) : List Slot := (ds.flatMap (·.takes)).flatMap (·.slots)

/-! True words. Every clause reads a call of D. -/
section
variable (D : List Call) (ds : List Step)
def OkP (n : Nat) (t : List Nat) (m avk : Nat) : Prop := ∃ (p : Pol) (l : List Slot), avk = p.avk H ∧ 1 ≤ p.thr ∧
  n + l.length = p.thr ∧ l.map (·.place) ⊆ t ∧ (l.map (·.place)).Nodup ∧ (∀ s ∈ l, s.Signed H S p.root m) ∧
  p.calls ++ l.flatMap (·.calls H) ⊆ D ∧ l ⊆ slotsOf ds
def SP (A tx j Ap : Nat) (a : Au) : Prop := (r.file = .Q ∧ a.Q (T.par r) H S r.lam A j tx ∨
    r.file = .Sp ∧ a.Sp (T.par r) H S r.lam A Ap j tx ∨ r.file = .Cy ∧ a.Cy (T.par r) H S A j tx) ∧
  (.msg, [tx, a.lo, a.hi]) :: a.calls H r j ⊆ D ∧ a.slots ⊆ slotsOf ds
/-- the clause of a call, tr being the true words -/
def Clause (an : Nat) (tr : Nat → Prop) : Call → Prop
  | (.jn, [u, v]) | (.ls, [u, v]) => tr u ∧ tr v
  | (.iv, b) => ∃ x w sp c ls, .pay x w sp c ∈ ds ∧ x.body = b ∧ Lifts T H x.an ls an ∧ ∀ l ∈ ls, l.calls H ⊆ D
  | (.ok, n :: m :: avk :: t) => r.file = .Cy ∧ OkP H S D ds n t m avk
  | (.is, [A, tx, j, Ap]) => ∃ a, SP T H S r D ds A tx j Ap a
  | (.dl, [A, cc]) => ∃ k, .dl A cc k ∈ ds.flatMap (·.takes) ∧ k.Ok (T.par r) H G r.br A cc
  | (.dr, [s, ot]) => ∃ t, .dr s ot t ∈ ds.flatMap (·.takes) ∧ G.ver ot s t = true
  | _ => False
/-- the least set with 0 that is closed under the clauses -/
def Tru (an W : Nat) : Prop := ∀ tr : Nat → Prop, tr 0 →
  (∀ c ∈ D, Clause T H S G r D ds an tr c → tr (c.val H)) → tr W
end

/-! Stamps; ot gives the ot of each form, read by its dl, cc and dr calls in Eo -/
variable (ot : Form → Nat)
def itemCalls (Y : Form) : List Call := (List.range Y.eff.c).flatMap fun j => [(.iv, (Y.inst (T.par r) 0 j).body),
  if r.file = .Eo then (.dl, [Y.eff.a j, LinkedMode.cc H (ot Y) (Y.eff.s H 0) Y.eff.c r.br])
  else (.is, [Y.eff.a j, Y.eff.tx H, j, Y.eff.prev j])]
def items (Y : Form) : List Nat := (itemCalls T H r ot Y).map (·.val H)
def word (Y : Form) : Nat := tree (H .jn) (Nat.clog 2 (2 * Y.eff.c)) (items T H r ot Y)
def drCalls (Y : Form) : List Call :=
  if r.file = .Eo then [(.dr, [Y.eff.s H 0, ot Y])] else []
def chain (W : Nat) : List Nat → Nat | [] => W | u :: l => chain (H .ls [W, u]) l
def chainCalls (W : Nat) : List Nat → List Call | [] => [] | u :: l => (.ls, [W, u]) :: chainCalls (H .ls [W, u]) l
/-- a stamp of block h, with a derivation -/
structure Stamp where (h ℓ : Nat) (forms : List Form) (ot : Form → Nat) (ds : List Step)
def words (l : List Form) : List Nat := l.flatMap fun Y => word T H r ot Y :: (drCalls H r ot Y).map (·.val H)
def top : List Nat → Nat | [u] => u | l => chain H 0 l
def Stamp.W (s : Stamp) : Nat := top H (words T H (T.row s.h) s.ot s.forms)
def Stamp.Ok (ch : Chain) (s : Stamp) : Prop := s.ℓ ≤ s.h ∧ s.h ≤ ch.length ∧ Der T H S G dc (T.row s.h) s.ds ∧
  H .it [s.W T H, an T H ch s.ℓ] ∈ s.ds.map (·.out H dc)
def wordCalls (Y : Form) : List Call := (.tx, Y.eff.args) :: itemCalls T H r ot Y ++ drCalls H r ot Y ++
  treeCalls H .jn (Nat.clog 2 (2 * Y.eff.c)) (items T H r ot Y) ++ if r.file = .Eo then
    (.cc, [ot Y, Y.eff.s H 0, Y.eff.c, r.br]) :: LinkedMode.sCalls H Y.eff else []
def Stamp.calls (ch : Chain) (s : Stamp) : List Call := let r := T.row s.h
  (.it, [s.W T H, an T H ch s.ℓ]) :: chainCalls H 0 (words T H r s.ot s.forms) ++ s.forms.flatMap (wordCalls T H r s.ot) ++
  derCalls T H dc r s.ds
/-- a chain with its stamps and the κ of its mints -/
structure DChain where (ch : Chain) (st : List Stamp) (κs : List Nat)
abbrev IsMint (Y : Form) (κ : Nat) : Prop := Y.eff.id ≠ 0 ∧ Y = (mint H κ Y.eff.id (-Y.eff.vb).toNat).toForm
def DChain.Ok (d : DChain) : Prop := N4 T.P d.ch ∧ N6 d.ch ∧ (∀ s ∈ d.st, s.Ok T H S G dc d.ch) ∧
  ∀ x ∈ forms d.ch, (∃ κ ∈ d.κs, IsMint H x.2 κ) ∨ Pub T x.1 x.2 ∧
    ∃ s ∈ d.st, s.h = x.1 ∧ x.2 ∈ s.forms
/-- cell j of Y has a pay or val step at an anchor at or below h -/
def Stamp.Pays (ch : Chain) (s : Stamp) (Y : Form) (j : Nat) : Prop :=
  ∃ ℓ ≤ s.h, ∃ w sp c, .pay (Y.inst (T.at s.h) (an T H ch ℓ) j) w sp c ∈ s.ds
/-- witnessed, files aside; roots are not read -/
def DChain.Paid (d : DChain) : Prop := N4 T.P d.ch ∧ N6 d.ch ∧
  (∀ s ∈ d.st, s.h ≤ d.ch.length ∧ Der T H S G dc (T.row s.h) s.ds) ∧
  ∀ x ∈ forms d.ch, (∃ κ ∈ d.κs, IsMint H x.2 κ) ∨ Pub T x.1 x.2 ∧
    ∀ j < x.2.eff.c, ∃ s ∈ d.st, s.h = x.1 ∧ s.Pays T H d.ch x.2 j
def DChain.calls (d : DChain) : List Call := anCalls T H d.ch ++ d.st.flatMap (·.calls T H dc d.ch)
def DChain.steps (d : DChain) (h : Nat) : List Step := (d.st.filter (·.h = h)).flatMap (·.ds)
/-- the witness of the first pay or val step of block h on the body b at an anchor at or below h -/
def DChain.find (d : DChain) (h : Nat) (b : List Nat) : Wit := ((d.steps h).findSome? fun
  | .pay x w .. => if x.body = b ∧ x.an ∈ ancs T H d.ch (h + 1) then some w else none | _ => none).getD default
def DChain.form (d : DChain) (h : Nat) (Y : Form) : WForm := match d.κs.find? (IsMint H Y) with
  | some κ => mint H κ Y.eff.id (-Y.eff.vb).toNat
  | none => { Y with vw := (List.range Y.eff.c).map fun j => d.find T H h (Y.inst (T.at h) 0 j).body, sw := [] }
/-- the witnessed chain read from the steps -/
def DChain.wit (d : DChain) : WChain := d.ch.zipIdx.map fun b => b.1.map (d.form T H b.2)
/-- evidence of the file of the row, made of slots and tokens of the steps, with its calls in D -/
def Backed (D : List Call) (ds : List Step) (x : Eff Nat) (o : Nat) : Prop := if r.file = .Eo then
    ∃ e : LinkedMode.Ev, e.ot = o ∧ LinkedMode.Pass (T.par r) H G r.br x e ∧ e.calls H r.br x ⊆ D ∧
      (∀ j < x.c, (e.k j).a.slots ⊆ slotsOf ds) ∧ .dr (x.s H 0) o e.tok ∈ ds.flatMap (·.takes)
  else ∃ e : Ev, Pass (T.par r) H S G r.file r.lam x e ∧ e.calls H r.file r.lam x ⊆ D ∧ ∀ j < x.c, (e.a j).slots ⊆ slotsOf ds
end PrunedLedger.M
