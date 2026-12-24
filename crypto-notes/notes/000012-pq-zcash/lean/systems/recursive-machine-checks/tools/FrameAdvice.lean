import RecursiveGate.RegistryGate
import tools.ToProg
import tools.Advice
/-! Advice for the three checks of a circuit's frame: the frame itself, and the two texts of the children's verifiers and the fold.
    The prover's set-up lists the columns and blocks that it took, in order. Each text notes where it takes a word, a call or an adder, in the same order. The checks do not trust the result. -/
namespace Tools
open CompiledCircuits TowerField LedgerRules.BackendDecider
/-- the file t.ID: free words, calls, adders, calls with an upper half, named variables, ports -/
structure Trace where
  (words calls adders : Array Nat)
  xb : Nat → Bool
  vars : Std.HashMap Nat Kv
  ports : List Nat
/-- a wide file is read as a narrow one (WideChildrenModel.ren) -/
def readTrace (wide : Bool) (b : ByteArray) : Trace := (((do
  let w ← many word; let c ← many word; let a ← many word; let u ← many word; let v ← many do pure (← word, ← form)
  let p ← many word; let s := Std.HashSet.ofArray u; let xb := fun i => wide && s.contains i
  let rn := fun x => if xb (x / 256) then (if 180 ≤ x % 256 ∧ x % 256 < 184 then x + 60 else if 190 ≤ x % 256 ∧ x % 256 < 194 then x - 10 else x) else x
  pure ⟨w.map rn, c, a, xb, .ofList (v.toList.map fun x => (x.1, (x.2.map fun e => (rn e.1, e.2)).mergeSort fun a b => a.1 ≤ b.1)), p.toList.map rn⟩ : Rd Trace) b).run 0).1
/-- the form of argument i of a call in block B, for a word that the call holds -/
def place (node : Bool) (B i : Nat) : Kv := let c := 256 * B
  if i = 0 then vr (c + 166) else if i < 5 then vr (c + 175 + i) else if !node then vr (c + 163 + i) else if i < 10 then vr (c + 174 + i) else [(c + 158 + i, 1), (c + 162 + i, 1), (c + 170 + i, 1)]
variable (t : Trace)
/-- the frame's own variables that the texts note as words, but that set-up takes apart from the list -/
def apart (v : Nat) : Bool := 300 ≤ v ∧ v < 312
/-- The frame. A call that hashes a header is found by a word that it holds, a parent call follows its right child, and the trapdoor's call is the last. -/
def frameAd (s : Stm) : Prog × Lay := Id.run do
  let p := toProg s t.ports; let pos := Std.HashMap.ofList t.calls.toList.zipIdx; let mut blk : Array Nat := .replicate p.ops.size 0; let mut n := 0
  for h : r in [0:p.ops.size] do match p.ops[r] with
    | .app .alu _ => blk := blk.set! r t.adders[n]!; n := n + 1
    | .app (.call _ f hi) a =>
      if hi then blk := blk.set! r t.calls.back!
      else if f = 28 then
        if let .out _ q := p.ops[a.getD 9 0]! then blk := blk.set! r t.calls[pos.getD blk[q]! 0 + 1]!
      else for i in [5:13] do
        if let .app (.var v) _ := p.ops[a.getD i 0]! then
          if let [(c, _)] := t.vars.getD v [] then
            if c % 256 = 163 + i then blk := blk.set! r (c / 256)
    | _ => pure ()
  pure (p, ⟨(t.vars.getD · []), (blk.getD · 0), fun _ _ => []⟩)
/-- The first text (WideChildrenModel). -/
def textLay (b : WideChildrenModel.B) : Lay := Id.run do
  let mut var := t.vars; let mut blk : Array Nat := .replicate b.ops.size 0; let mut f : Array (Nat × Nat × Nat) := .replicate b.ops.size (0, 0, 0); let mut w := 0; let mut c := 0
  for e in b.ev do match e with
    | .w v => var := var.insertIfNew v (vr t.words[w]!); w := w + 1
    | .e r lo n => f := f.set! r (lo, n, w); w := w + n
    | .c r _ => blk := blk.set! r t.calls[c]!; c := c + 1
    | _ => pure ()
  for h : r in [0:b.ops.size] do match b.ops[r] with
    | .app o a => if GenericNodeText.isC o then
      for (x, i) in a.zipIdx do match b.ops[x]! with
        | .app (.var v) _ => var := var.insertIfNew v (place (match o with | .node _ => true | _ => false) blk[r]! i)
        | _ => pure ()
    | _ => pure ()
  pure ⟨(var.getD · []), (blk.getD · 0), fun r j => let x := f.getD r (0, 0, 0); if x.1 ≤ j ∧ j < x.1 + x.2.1 then vr t.words[x.2.2 + j - x.1]! else []⟩
/-- the copy of the first variable in a term that lies in a copy, plus 1 -/
partial def copyOf (k : Nat → Nat) : Tm → Nat
  | .nil => 0
  | .cons h u => let x := copyOf k h; if x = 0 then copyOf k u else x
  | .app (.var v) _ | .app (.bit v) _ => k v
  | .app _ a => copyOf k a
  | .out _ u => copyOf k u
/-- The second text (GenericNodeText). A call or an adder carries a number of its own as its last argument. -/
def genericAd (s : RecursiveVerifier.NodeText.S) : GenericNodeText.AdC := Id.run do
  let mut var : Array Kv := .replicate s.nv []; let mut set : Array Bool := .replicate s.nv false; let mut blk : Array Nat := .replicate s.nv 0; let mut cp : Array Nat := .replicate s.nv 0
  for (v, x) in t.vars do var := var.set! v x; set := set.set! v true; cp := cp.set! v (v / 1000)
  let mut w := 0; let mut c := 0; let mut n := 0; let mut k := 0
  for e in s.ev do match e with
    | .w v => if !apart v then
        if !set[v]! then var := var.set! v (vr t.words[w]!); set := set.set! v true; cp := cp.set! v k
        w := w + 1
    | .d v _ | .p v => if 99000 ≤ v then cp := cp.set! v k
    | .a v => blk := blk.set! v t.adders[n]!; n := n + 1
    | .s j => k := if k = 0 then j + 1 else 0
    | .c _ _ _ _ [] => pure ()
    | .c v _ nd m a =>
      let B := t.calls[c]!; c := c + 1; blk := blk.set! v B; cp := cp.set! v k
      for i in [0:m] do var := var.set! (v + i) (vr (256 * B + if i < 4 then 184 + i else 176 + i)); set := set.set! (v + i) true
      for (x, i) in a.zipIdx do match x with
        | .app (.var u) _ => if !set[u]! then var := var.set! u (place nd B i); set := set.set! u true
        | _ => pure ()
    | _ => pure ()
  let (var', blk', cp') := (var, blk, cp)
  let cls := fun (u : Tm) => (match u with | .app (.cst x) .nil => cp'.getD x.toNat 0 | _ => copyOf (cp'.getD · 0) u) - 1
  let prog := fun (u : Stm) (pc : List Nat) => let p := toProg u pc
    let b := p.ops.map fun o => match o with
      | .app o a => if GenericNodeText.isC o ∨ o = .alu then (match p.ops[a.getLastD 0]! with | .app (.cst x) _ => blk'.getD x.toNat 0 | _ => 0) else 0
      | _ => 0
    (p, (b.getD · 0))
  pure ⟨(var'.getD · []), cls, prog⟩
open DerivationTables in
/-- the frame's statement for id i, as frOk and wideOk read it -/
def frameStm [Shp] (c : Cfg) (i : Nat) : Stm := if wide i then FrameRows.stmW (fr c i) (kn i) else if i < 5 then FrameRows.stm (fr c i) else FrameRows.stmK (fr c i) (kn i)
open DerivationTables in
/-- the first text for id i, as txOk reads it -/
def textOf [Shp] (i : Nat) : WideChildrenModel.B := if wide i ∨ i = 19 then WideChildrenModel.buildW (kind i) (nd i) else WideChildrenModel.build (nd i)
end Tools
