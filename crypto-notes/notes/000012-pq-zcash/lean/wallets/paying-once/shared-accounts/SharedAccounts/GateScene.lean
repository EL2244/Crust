import SharedAccounts.GateToChain
import SharedAccounts.GateKernelRun
import SharedAccounts.HostsExample
/-! Scene for gate_end: two joins, two found presses and a show leave the gate; F (sealed text, dated) and the payment are mined on the node. -/
namespace LedgerRules.Safe.GateInstances
open LedgerRules.ChainCircuits LedgerRules.Safe.Demo LedgerRules.Safe.SetupScenes List
set_option maxRecDepth 100000
def sScene : Option (Sc × Jn Nat × Fp Nat) := do
  let s ← scene 0 9; let f := (← g0).f; let c1 := s.ch.drop 3
  let kF := pakV o (avkF o P0 2 s.w.t s.w.lv s.w.vf) s.w.vf; let kA := pakV o (s.w.avk o 2) (s.w.vr o)
  let p0 ← plan [] hot (pay kk [] [((kF 0).pk o P0, 10), ((kF 1).pk o P0, 11), ((hot 1).pk o P0, 60), ((hot 2).pk o P0, 9)] (-100) 10 ((hot 0).pk o P0) 2)
  let r0 ← prv [] hot p0 (Au.sign o p0.tmp p0.tmp)
  let p1 ← plan c1 kF (pay kk [(0, ← p0.dr.outs[0]?)] [((kA 1).pk o P0, 6)] 0 4 ((kA 0).pk o P0) 0)
  let r1 ← prv c1 kF { p1 with q := f.q } (rowsL o 3 2 3 s.w.lv (o.H DomainTagNumber.hv [s.w.vf]) (fun i => myLeaf o KL (11 + i) lab) [0, 1, 2])
  let Lf ← [11, 12].mapM fun d => (pressFd o P0 KL 2 d xm chkO f.q f.b f.nk).map ((⟨0, d, f.q, f.b, f.nk⟩ : Fp Nat), ·)
  let c3 := [] :: [r1.1] :: c1; let pk := (kA (adr 1 2 15)).pk o P0
  let p3 ← plan c3 hot (pay kk [(1, ← p0.dr.outs[2]?)] [(pk, 50)] 0 10 ((hot 0).pk o P0) 0)
  let r3 ← prv c3 hot p3 (Au.sign o 1 1)
  pure ({ s with ch := [r3.1] :: c3, X := r0.2 ++ r1.2 ++ r3.2, Lf, pk, y := ← r3.1.head?, n := ← p3.dr.outs[0]? }, (← s.js.head?).2, f)
deriving instance Lean.ToExpr for LedgerRules.ChainCircuits.Jn
deriving instance Lean.ToExpr for LedgerRules.ChainCircuits.Op
deriving instance Lean.ToExpr for Fp
deriving instance Lean.ToExpr for Pr
deriving instance Lean.ToExpr for Sc
def s3 : Option (Sc × Jn Nat × Fp Nat) := eval% sScene
abbrev E0 (sd : Nat) := E sd
variable (s : Sc) (J : Jn Nat) (f : Fp Nat)
def aJ (d : Nat) : GateAct (E0 d) := { kind := 9, who := some (false, 70), words := [s.x.avk o 2 11, 2, 3, 71, 72] }
def aF (d : Nat) : GateAct (E0 d) := { kind := 7, who := some (false, 70), cap := 10, till := 9 }
def aS : GateAct (E0 11) := { kind := 2, who := some (false, 70) }
def Jd (d : Nat) : Jn Nat := { J with p := d - 11 }
def Jt (d : Nat) := (Jd J d).withText o d (E0 d).X tx0
def cdd (d : Nat) := (Jt J d).card o P0 KL 2 d
def isAdr (pk fp : Nat) : Rep (E0 11) → Bool | .adr a b => a == pk && b == fp | _ => false
def seat (d : Nat) : Bool := (gateRelease o (E0 d) d (aJ s d) 1 (.join (Jd J d) tx0)).any (fun y => y.tags.map (·.1) == [cdd J d] && y.pool == []) &&
  (gateRelease o (E0 d) d (aF d) 1 (.found f.q f.b f.nk ([], []))).any (fun y => y.tags == [] && s.Lf[d - 11]?.map (·.2) == some y.pool) &&
  ((d, Jt J d) ∈ s.js && Small (cdd J d) && (opn o 2 xm (findKey o d) f.q.hd).all fun u => u.card o KL 2 d == cdd J d)
def allSeats : Bool := s.sl && seat s J f 11 && seat s J f 12 && (gateRelease o (E0 11) 11 aS 1 (.shw s.x s.en tx0 1 2 15 s.vf s.mk0 s.e s.pt)).any (isAdr s.pk (fpS o P0 250 s.pk 1 s.X0)) &&
  (cdd J 11 == s.x && s.Lg.isEmpty)
def aM : GateAct (E0 11) := { kind := 0, who := some (false, 70), base := some () }
def kM : GateAsk (E0 11) := .base (s.x, s.en, f.q, some true) tx0 (some ⟨1, s.vf, s.mk0, s.e, s.pt⟩)
def yM : Rep (E0 11) := .base ([], o.H 77 [s.x.vr]) (some (fpS o P0 250 (o.H 77 [s.x.vr]) 1 s.X0))
def isM : Rep (E0 11) → Bool | .base (a : List (Nat × Nat) × Nat) b => a == ([], o.H 77 [s.x.vr]) && b == some (fpS o P0 250 (o.H 77 [s.x.vr]) 1 s.X0) | _ => false
def extra : List (Call Nat) := ((250, [o.H 77 [s.x.vr], (val o).n 1, s.X0]) :: devC NS.sc (s.x.avk o 2 11) f.q) ++ s.E ++ [11, 12].flatMap fun d => (opn o 2 xm (findKey o d) f.q.hd).toList.flatMap (Fp.calls FF 2 KL ⟨0, d, f.q, f.b, f.nk⟩)
def tbSeats : BT Nat := eval% (s3.map fun s => BT.of kk (s.1.D ++ extra s.1 s.2.2)).getD .nil
theorem sSeats_ok : s3.any (fun s => allSeats s.1 s.2.1 s.2.2 && (tbSeats.ok kk (s.1.D ++ extra s.1 s.2.2) && (gateRelease o (E0 11) 11 aM 1 (kM s.1 s.2.2)).any (isM s.1) && !s.1.x.single)) = true := by decide +kernel
end LedgerRules.Safe.GateInstances
