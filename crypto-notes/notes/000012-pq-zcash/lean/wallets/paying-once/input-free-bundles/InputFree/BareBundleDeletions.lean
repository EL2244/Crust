import InputFree.BareBundleExample
/-! Deletion tests for bundles with no input: with a check deleted, one txid is mined twice, or one note is spent twice. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits List
set_option maxRecDepth 100000
def offP (l : List Nat) : Par := { kitL.P with off := fun c => l.any (c == .slot ·) }
/-- witnesses at the tip, edited by ev; the body, edited by eb; V and the node under the checks of Q -/
def putG (Q : Par) (ch : List (Blk Nat)) (p : Plan Nat) (ev : VWit Nat U Bool → VWit Nat U Bool := id) (eb : Body Nat → Body Nat := id) (lend := true) : Option (List (Blk Nat)) := do
  let o := kitL.o; let Hs := hGap Q false 4; let a := arch o Q Hs ch; let an ← a.ancs[ch.length]?
  let ws ← p.wits o Q (nks kitL 1) an (a.find o Q an.n) (fun ps => Hs.build o a.views (if lend then ps else ps.map fun y => (false, y.2))) []
  let ws := ws.map fun w => (ev w.1, w.2); let b := eb (p.body o Q Hs (Q.x an.n) 0 ws)
  guard (ws.zipIdx.all fun (w, k) => (R o Q Hs box (.v (b.vpub o Q (an.word o Q) k)) (.v [] w.1)).isSome)
  let _ ← (apply o Q Hs a.st [[(b, an.n, an.word o Q)]]).toOption
  pure ([[(b, an.n, an.word o Q)]] :: ch)
/-- a plan with no input and no action: mined, then offered again w blocks later -/
def replay (off : List Nat) (w : Nat) (ev : VWit Nat U Bool → VWit Nat U Bool := id) (eb : Nat → Body Nat → Body Nat := fun _ => id) (lend := true) (second := true) : Bool := Option.isSome do
  let k := kitL; let Q := offP off
  let (q, _) ← Scn.plan k {} 1 (pay k [] [] 0 0 ((key k 1 0).pk k.o k.P) 0)
  let ch ← putG Q [] q ev (eb 1) lend
  if second then putG Q (replicate w [] ++ ch) q ev (eb 2) lend else some ch
def tries : List (List Nat × Nat × (VWit Nat U Bool → VWit Nat U Bool) × (Nat → Body Nat → Body Nat) × Bool) := [
  ([151], 9, id, fun _ => id, false),                                                   -- no proof that the key was unused in closed epochs
  ([149, 146], 9, ({ · with db := 9 }), fun _ => id, false),                            -- a first index after the proof's epoch
  ([149], 9, fun w => { w with db := w.e }, fun _ => id, false),                        -- the first index is not in the key
  ([145, 152], 0, id, fun _ b => { b with pairs := [] }, true),                          -- the pair is left out
  ([143, 144], 0, id, fun i b => { b with pairs := [(100 + i, 200 + i)] }, true)]        -- the pair is free
theorem bare_dels : replay [] 0 (second := false) = true ∧ [0, 3, 9].all (fun w => !replay [] w && !replay [] w (lend := false)) = true ∧
    tries.all (fun (off, w, ev, eb, l) => replay off w ev eb l && !replay [] w ev eb l) = true := by decide +kernel
/-- a note spent at height 1 is spent again nine blocks on: the bare key takes the spend's place in the history check -/
def respendG (off : List Nat) (first := true) : Bool := Option.isSome do
  let k := kitL; let Q := offP off; let pk (sd j : Nat) := (key k sd j).pk k.o k.P
  let (p, s) ← Scn.plan k {} 1 (pay k [] [(pk 1 1, 60)] (-60) 0 (pk 1 0) 2); let n ← p.dr.outs[0]?
  let (q, _) ← s.plan k 1 (pay k [(1, n)] [(pk 2 1, 60)] 0 0 (pk 1 0) 0)
  let ch ← putG Q [] p; let ch ← if first then putG Q ch q else some ch
  let d ← draft k.o k.P (fun _ => true) (fun a => key k 1 a.2) 2 (pay k [(1, n)] [(pk 2 2, 60)] 0 0 (pk 1 0) 0) 78
  let e ← { d with bz := true }.close k.o k.P box (fun x => .ofNat x) [0, 1]
  let r ← { d with gr := e.dr.gr, rho := e.dr.rho, acts := d.acts.take 1 ++ e.dr.acts.drop 1 }.close k.o k.P box (fun x => .ofNat x) [0, 1]
  putG Q (replicate 9 [] ++ ch) { r with dr.bz := true, hx := r.hx.map (·.map fun y => (y.1, y.2.1, false)) }
theorem del_used : respendG [150] = true ∧ respendG [] = false ∧ respendG [] false = false := by decide +kernel
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.bare_dels
#print axioms LedgerRules.Safe.Demo.del_used
