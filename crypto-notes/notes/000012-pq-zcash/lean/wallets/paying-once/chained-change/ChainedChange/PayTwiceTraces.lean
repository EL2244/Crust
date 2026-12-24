import ChainedChange.KeyedDeletionTraces
import ChainedChange.KeyedLineExample
import ChainedChange.DatedDummyExample
/-! payX and payN fail without a device check or a premise: the user respects the count shown, and the chain pays more than the debts. The dated dummy runs twice without its date test. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.LineRules List
set_option maxRecDepth 100000
def cl1 (y : It Nat) : Bool := KR.kx y == 1 && KR.isL y
/-- the premise duty of payX on key 1 -/
def duty (s : Sk) (n : Nat) : Bool := s.KL.all fun p => p.2.ms.all fun m => KR.kx m.1.2 != 1 || m.items.countP cl1 == 0 || m.2.2.past.countP cl1 + m.items.countP cl1 ≤ n
/-- mined outputs to payee 1 -/
def paid1 (s : Sk) : Nat := ((bodies s.ch).flatMap fun b => (((s.KL ++ s.OL).find? (·.1.hd == b.toHd)).map (·.1.acts false)).getD []).countP (·.pk == pkk 2 1)
def over (off : List Nat) (f : Kt) (n := 1) : Bool := (ends off f).any fun s => duty s n && n < paid1 s
/-- one debt, paid twice with the check deleted (154: two debts, three payments); with all checks the device refuses or the page shows the first payment -/
theorem twice : (delK.filter fun t => t.2.1.any ([155, 80, 156, 162, 159, 161, 157, 173, 163, 174, 175, 177, 178, 179, 180, 184, 189, 196, 201, 171].contains ·)).all
    (fun t => over t.2.1 t.2.2 && !over [] t.2.2) = true ∧
    (delK.filter (·.2.1 == [154])).map (fun t => over t.2.1 t.2.2 2 && !over [] t.2.2 2) = [true] := by decide +kernel
/-- all checks on. cover: windows of two numbers, five payments, four debts. home: the second payment is entered on key 2. Approvals off the log are not counted. -/
theorem premises : over [] (seq (replicate 4 { pay := [1] })) 4 = true ∧
    (ends [] (seq [{ orgs := [2], pay := [2] }])).any (fun s => s.KL.all (fun p => p.2.ms.all fun m => m.2.2.past.countP KR.isL + m.items.countP KR.isL ≤ 1) &&
      (s.KL.flatMap (·.2.lines)).countP KR.isL == 2) = true ∧
    over [] (fun off s n => do let (_, s) ← s.go off { ins := [n 2], pay := [1], offl := true, rule := false, memo := 99 }; seq [] [] off s n) = true := by decide +kernel
/-- the output goes to payee 1 and its line to the log of payee 2 -/
def misfiled : Kt := seq [{ orgs := [2], pay := [2], dr := fun d => { d with acts := d.acts.map (Option.map fun y : Act Nat × Nat × HX Nat =>
  if y.1.nt.pk == pkk 2 2 then ({ y.1 with nt := { y.1.nt with pk := pkk 2 1 } }, y.2) else y) } }]
theorem misfiled_runs : over [171] misfiled = true ∧ (ends [] misfiled).isNone = true := by decide +kernel
/-- prove at the tip with no wallet test, and mine, under the checks of P -/
def mineD (P : Par) (ch : List (Blk Nat)) (p : Plan Nat) : Option (List (Blk Nat)) := do
  let o := kitD.o; let Hs := hGap P false 4; let a := arch o P Hs ch; let an ← a.ancs[ch.length]?
  let r ← proveWith o P Hs an (a.find o P an.n) (Hs.build o a.views) (fun _ => true) (nks kitD 1) p [] 0
  let _ ← (apply o P Hs a.st [r.1]).toOption
  pure ([r.1] :: ch)
/-- two plans on different notes with one dummy dated b, mined w blocks apart -/
def dummyTwice (off : Bool) (b : U) (w : Nat) (same := true) : Bool := Option.isSome do
  let k := kitD; let P := { k.P with off := fun c => off && c == .slot 39 }; let pk (sd j : Nat) := (key k sd j).pk k.o k.P
  let (p, s) ← Scn.plan k {} 1 (pay k [] [(pk 1 1, 60), (pk 1 2, 30)] (-90) 0 (pk 1 0) 2)
  let (q, s) ← s.plan k 1 (pay k [(1, ← p.dr.outs[0]?)] [(pk 2 1, 60)] 0 0 (pk 1 0) 0) (vs := [(8, ⟨[9, 10, 11], [b], [], []⟩)])
  let (r, _) ← s.plan k 1 (pay k [(2, ← p.dr.outs[1]?)] [(pk 2 1, 30)] 0 0 (pk 1 0) 0) (vs := [(8, ⟨[9, if same then 10 else 12, 11], [b], [], []⟩)])
  mineD P (replicate w [] ++ (← mineD P (← mineD P [] p) q)) r
theorem dummy_date : [0, 5, 9].all (fun w => !dummyTwice false 0 w && dummyTwice false 0 w false) = true ∧ dummyTwice false 7 5 = false ∧ dummyTwice true 7 5 = true := by decide +kernel
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.misfiled_runs
#print axioms LedgerRules.Safe.Demo.twice
#print axioms LedgerRules.Safe.Demo.premises
#print axioms LedgerRules.Safe.Demo.dummy_date
