import FeeChannel.InstanceScenes
/-! A duty of the table of memo versions is forced (interpreter run): two codes with ONE par word strand a thin payment; with another par the device refuses it. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay List
/-- fb's keys and par, first byte 3 -/
def twin3 : FeePay Nat := { fb with prs := fun h => fb.prs { h with memo := h.memo.modifyHead (· - 1) } }
def both3 : FeePay Nat := { fb with prs := fun h => (fb.prs h).or (twin3.prs h) }
def ver3 : FeePay Nat := PS.pf kF.o { toy with ver := 3 } fun _ => 2
/-- fat under Y (host's reader R), then thin under fb on that baton: (both checks pass, credits of fb's and Y's readers) -/
def cross (Y R : FeePay Nat) (ed : List Nat → List Nat) : Option (Bool × Bool × Bool × List (List Nat)) := do
  let s ← Sc.send {} depositAsk 3
  let pass (X : FeePay Nat) (r : FeePay.Ask Nat) (p : Plan Nat) := (X.chk kF.o kF.P r.to (au 1) (vr 1) p.q).isSome
  let r := s.ask 30 5 [] 5 78 (full kF.o kF.P Y aB)
  let p ← Y.build kF.o kF.P box .ofNat (fun _ => true) (au 1) (vr 1) s.x r; let p := p.withMemo (ed p.q.hd.memo)
  let t ← s.run r p 2
  let held := [fb, R].flatMap fun X : FeePay Nat => X.found kF.o kF.P (HS kF) (au 1) (vr 1) (rows t.ch) []
  let g ← (R.walk kF.o kF.P (HS kF) (R.outgoing kF.o kF.P (R.ovk kF.o (vr 1))) (rows t.ch)).head?
  let a := full kF.o kF.P fb aB; let ins := [← held.find? (·.2.v == 3), ← held.find? (·.2.v == 55)]
  let r' : FeePay.Ask Nat := ⟨ins, [⟨a.pk, dg kF.o a, (20, []), .inr (← R.evid kF.o kF.P (HS kF) (au 1) (vr 1) held g.1.2 g.2)⟩], 0, 4, 34, {}, 0, 79⟩
  let p' ← (fb.plan kF.o kF.P box .ofNat (fun _ => true) (au 1) (vr 1) t.x r').bind (fb.memo kF.o kF.P (au 1) (vr 1) r'.to)
  let u ← t.run r' p' 1
  pure (pass Y r p, pass fb r' p', bareOk kF u.toScn, [fb, Y].map fun X : FeePay Nat => (X.got kF.o kF.P (HS kF) (au 2) (vr 2) (rows u.ch)).map (·.2.v.toNat))
#guard cross fb fb id == some (true, true, true, [[30, 20], [30, 20]])
#guard cross twin3 both3 (·.modifyHead (· + 1)) == some (true, true, true, [[], [30]])
#guard cross ver3 ver3 id == some (true, false, true, [[], [30]])
end LedgerRules.Safe.Demo
