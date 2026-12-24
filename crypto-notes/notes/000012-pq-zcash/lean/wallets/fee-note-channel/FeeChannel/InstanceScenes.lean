import FeeChannel.MemoBuild
import FeeChannel.ChannelBytes
import LedgerRules.StaticMemoExample
/-! Scenes for the instance and the mutants: mix hash, toy KEM, one-word window, the byte parser. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay List
def kF : Kit Nat := { kitN mix false with P := { P0 with own := false, win := 1 }, ok := { P0_ok with }, hl := nofun, slot := fun N => .plain N rfl }
def fb : FeePay Nat := PS.pf kF.o { toy with ver := 2 } fun _ => 2
def aB : Nat × Nat × Nat := (au 2, vr 2, 77)
structure Sc extends Scn Nat where
  lg : List (SReq Nat × List (PyF Nat)) := []
/-- sign (the box logs the message), prove at the tip, mine -/
def Sc.run (s : Sc) (r : FeePay.Ask Nat) (p : Plan Nat) (fee : Nat) (sd := 1) : Option Sc := do
  let (b, t) ← { s.toScn with log := (p.au, p.q.msg kF.o kF.P) :: s.log }.prove kF (HS kF) (fun i => (r.ks kF.o (au sd) (vr sd) i).nk) p fee
  pure ⟨t.mine [b], (p.q, r.to) :: s.lg⟩
def Sc.x (s : Sc) := kF.P.x s.ch.length
/-- for a restore: whether the chain's archive accepts a key and note; held gives what keys and chain give -/
def Sc.live (s : Sc) (y : PK Nat × Note Nat) := accept kF.o kF.P (HS kF) (arch kF.o kF.P (HS kF) s.ch) y.1 y.2
def Sc.held (s : Sc) (sd := 1) := (fb.found kF.o kF.P (HS kF) (au sd) (vr sd) (rows s.ch) []).filter s.live
/-- A pays v from its held notes above 20 and the baton that Send picks -/
def Sc.ask (s : Sc) (v x : Nat) (text : List Nat) (cap z : Nat) (a := full kF.o kF.P fb aB) : FeePay.Ask Nat :=
  let y := fb.lead kF.o kF.P (HS kF) (au 1) (vr 1) (rows s.ch) [] s.live (s.x + 1) a (v + 2 ^ 56 * x, text)
  let ins := y.2 ++ s.held.filter (·.2.v > 20)
  ⟨ins, [y.1], 0, .ofNat cap, .ofNat ((ins.map (·.2.v.toNat)).sum - v - cap), {}, 0, z⟩
def Sc.send (s : Sc) (r : FeePay.Ask Nat) (fee : Nat) : Option Sc := do s.run r (← fb.build kF.o kF.P box .ofNat (fun _ => true) (au 1) (vr 1) s.x r) fee
def depositAsk : FeePay.Ask Nat := ⟨[], [], -100, 10, 90, { coin := 2 }, 0, 77⟩
def taleF : Sc := Option.getD (do
  let s ← Sc.send {} depositAsk 3
  let s ← s.send (s.ask 30 5 [42] 5 78) 2
  let s ← s.send (s.ask 20 6 [43] 4 79) 1
  s.send (s.ask 10 7 [] 3 80) 1) {}
end LedgerRules.Safe.Demo
