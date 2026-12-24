import LedgerRules.StaticMemoExample
import LedgerRules.SpreadHostsDevices
import LedgerRules.Press
open LedgerRules LedgerRules.ChainCircuits LedgerRules.ChainCircuits.PS LedgerRules.Safe.Demo
def KL (s : Nat) : Nat × Nat := (mix 310 [s], mix 311 [s])
def ros (t : UInt64) : Roster Nat := let o := kS.o
  let ms := ((List.range 5).map fun i => (myLeaf o KL (i+1) 9, i+1)).mergeSort fun a b => !(o.lt b.1.1 a.1.1)
  let R0 : Roster Nat := ⟨9, 0, t, ms.map (·.1), []⟩
  { R0 with cs := ms.map fun m => myShare o m.2 R0 }
/-- t of 5 with the static memo (toy KEM): buildW, five presses, S on tight bounds for every quorum, the payee's and the account's scan -/
def main : IO Unit := do
  let o := kS.o; let P := kS.P
  for t in [3, 4, 5] do
    let R := ros (.ofNat t); let cs := (List.range 5).filterMap fun i => (enrolW o P 2 4 (i + 1) KL true (fun _ _ => true) R).map (i + 1, ·)
    let some (_, c, _) := cs.head? | return
    let a := c.avk o 4 1; let v := c.view o 1; let n : Note Nat := ⟨(pakV o a v 5).pk o P, 1000, 2000, 100⟩
    let qs := (List.range 32).map (fun m => (List.range 5).filter (m.testBit ·)) |>.filter (·.length == t)
    let rs := qs.filterMap fun s => do
      let sf := fun i => s.getD i (s.headD 0); let bs := tight 2 sf
      let (p0, p, ys) ← toy.buildW o P byWord 2 false .ofNat (fun _ => true) a v 0 t bs ⟨[((0, 5), n)], [(toy.adr o P (au 2) (vr 2) jB, 30, [42])], 0, 5, 65, {}, 0, 78⟩
      let ws ← p.wits o P (fun j => (pakV o a v j).nk) ⟨0, 0, 0, 0⟩ (fun _ => some []) (fun _ => some []) []
      let b := p.body o P (hGap P false 4) 0 2 ws
      guard (cs.all fun (sd, c, en) => c.fits 2 p.q && (press o P 4 sd (toy.chk o P ys) c en none p.q).isSome)
      guard (ws.zipIdx.all fun (w, k) => (RS o P (hGap P false 4) 2 4 1 (.s (b.spub o P k)) (.s { w.2 with auth := p0.rowsAt o P 2 4 (R.quo o) sf bs k })).isSome)
      pure (ws.length, ((toy.scan o P a v b).map (·.nt.v.toNat)).sum, ((toy.scan o P (au 2) (vr 2) b).map (·.nt.v.toNat)).sum)
    IO.println s!"C {P.C}, {t} of 5: enrolled {cs.length} (rule off: {(enrolW o P 2 4 1 KL false (fun _ _ => true) R).isSome}); quorums {rs.length} of {qs.length}; (cells, restored, payee) {rs.eraseDups}"
