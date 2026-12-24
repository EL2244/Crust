import Verifier.NodeLayerFrontWeights
import Verifier.KeccakLayerSystem
import Verifier.IntegerBoundCertificates
/-! The checker: image, pin, list, table, proof in; verdict out. -/
namespace TerminalVerifier
def lift {α} (e : Except String α) : M α := match e with
  | .ok a => pure a
  | .error s => throw s
def rest (nx : Next) : M Next := do run (← KeccakLayerWeights.make nx.jobs nx.extra)
def layer (nx : Next) (pre : ByteArray) : M Next := do index pre nx.e; rest nx
/-- the hidden layers -/
def upper (q : Prog) : M Next := do
  let c ← get
  if (← get64 1) = 1 then let ep ← getB 256; need (!isZ ep) "zero salt"; modify ({ · with ep })
  let s ← (q.cy.elim [] (·.sg)).mapM getF; let (q, pub) ← lift (pubs q c.list c.table s.toArray)
  begin (← eff .pre)
  let mut nx ← run (← if c.par.ly[0]!.i "jc" = 0 then level1 q pub else level2 q pub)
  for _ in [2:c.par.ly.size] do nx ← layer nx (← eff .pre)
  return nx
def setup (img list table : ByteArray) : Pg (Next × Ch) := match (do
    let f ← image img
    let some i := f.findIdx? fun e : Fm => list.size / (if e.kind = 4 then 1024 else 64) ≤ e.room | throw "list too long"
    bad (!certOk f[i]!.par) "bounds"
    pure (upper (← load f[i]! (img.extract 8 24)) { img, list, table, ep := zeros 32, fmt := i, par := f[i]!.par })) with
  | Except.error s => .fail s
  | .ok p => p
def St.done (s : St) : Bool := let k := 8 * s.pf.size - s.rd; k < 8 ∧ bits s.pf s.rd k = 0
def hid (H : In → Cell) (img list table pf : ByteArray) := ((setup img list table).op { pf, top := false, gl := 1 }).run H
/-- H answers the parts of the hidden layers; the last layer is a program on part 0 -/
def fin (H : In → Cell) (img list table pf : ByteArray) : OP (Except String (Next × Ch) × St) :=
  if list.size = 0 ∨ list.size ≥ 4294967296 ∨ table.size % 32 ≠ 0 ∨ table.size ≥ 1048576 ∨ pf.size ≥ 65536 then .ret (.error "length", { pf, top := true }) else
  match hid H img list table pf with
  | (.ok a, s) => (layer a.1 s.pre { a.2 with list, table }).op { s with top := true, gl := 0 }
  | r => .ret r
/-- none = accept; and the log of draws -/
def check (img pin list table pf : ByteArray) : Option String × Array String :=
  match (((fd { img, list, table, ep := pf, fmt := 0, par := default }).op { pf, top := true }).run real).1 with
  | .ok a => if a.1.bytes.data ≠ pin.data then (some "image differs from the pin", #[]) else
    match (fin real img list table pf).run real with
    | (.ok _, s) => (if s.done then none else some "trailing bits", s.log)
    | (.error e, s) => (some e, s.log)
  | .error e => (some e, #[])
end TerminalVerifier
