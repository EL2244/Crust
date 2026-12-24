import LedgerRules.SingleDevice
import SharedAccounts.SeveralHosts
import SharedAccounts.LabelNameText
/-! THE ONE DEVICE: one screen an ask, one test of the user; shared accounts are named by the name under their label; lz and the lane are the recursive design's. Checks 135 (name), 125 (row by the body's branch). -/
namespace LedgerRules.ChainCircuits
/-- the recursive design's device: ceded = asks that the gate's asks replace; dated = asks on a group's card that let value in (mint, lane Show); word: what the reply tells; give (some avk) reads the act under that account -/
structure BaseDev (W : Type) where
  (Ask Act Ans : Type)
  card : Ask → Option (Card W × W)
  req : Ask → Option (SReq W)
  ceded : Ask → Bool
  dated : Ask → Bool
  word : Ans → W
  give : Option W → Act → U → Ask → Option Ans
  pool : Ans → List (W × W)
  tags : Ans → List (Card W × W)
/-- firmware: table, key makers, readers; shape: the test of a header against its row; alg: the kind of leaf that a label names; off: a check deleted -/
structure Firm (W : Type) where
  O : BaseDev W
  T : Table W
  KL : Nat → W → W × W
  X : Txt W
  m : Mask W
  tf : Nat
  Hs : Hist
  Y : Type
  chkF : Branch W → Y → W → W → SReq W → Option (List (Shown W))
  shape : Branch W → Hd W → Bool
  alg : W → Nat
  off : Nat → Bool
variable {W : Type} [DecidableEq W] (o : Ops W) (E : Firm W) (sd : W)
/-- the scan key: it makes hints, and opens nothing -/
def fs : W := sub o sd 9 []
/-- slot, openings of vr, path of the seed key's nullifier -/
structure Dt (W : Type) where
  k : U
  (vf mk0 : W)
  e : U
  pt : Path W Bool
inductive GateAsk
  | base (a : E.O.Ask) (tx : List W) (g : Option (Dt W) := none) | pair (label : W) (tx : List W) | join (J : Jn W) (tx : List W) | found (q : SReq W) (b nk : W) (y : E.Y)
  | shw (c : Card W) (en : W) (tx : List W) (k : U) (p ct : Nat) (vf mk0 : W) (e : U) (pt : Path W Bool) | shwCard (c : Card W) (en : W) (j : Nat) (k : U) (X : W)
  | all | see (h : Hd W)
inductive Rep | base (y : E.O.Ans) (told : Option W) | sigs (ps : List (W × W)) (lane : Option W) (tk : W) | adr (pk fp : W) | pair (key tk lk part hint : W) | card (c : Card W × W) | find (f : W) | seen (c : Card W × W) (vf : W)
/-- kind: 0 is any ask passed to the base part, whose screens have kinds 0-9; show 2, pair 6, found 7 and join 9 take the numbers of the base asks that can be ceded; see all 11 and see 12 follow. who: a single by its label, a group by its name; words: what the users compare; told: the fingerprint -/
structure GateScr (W : Type) where
  kind : Nat
  who : Option (Bool × W) := none
  (words told : List W := [])
  cap : Int := 0
  life : Option (Nat × List Nat) := none
structure GateAct where
  kind : Nat
  who : Option (Bool × W) := none
  words : List W := []
  cap : Int := 0
  (till last : Nat := 0)
  base : Option E.O.Act := none
/-- check 135: the name is opened from the card -/
def whoOf (c : Card W) (tx : List W) : Option (Bool × W) := if c.single then some (true, c.label) else if E.off 135 || E.X.names o c.label tx then tx.head?.map (false, ·) else none
/-- check 150: read as kept, or of value 0 -/
def voidK (P : Par) (chk : W → W → SReq W → Option (List (Shown W))) (au vr : W) (q : SReq W) : Option (List (Shown W)) :=
  ((chk au vr q).filter (·.length == (q.paid o P).length)).map fun ls => ((q.paid o P).zip ls).map fun y => { y.2 with kept := y.2.kept || y.1.v == 0 }
def lifeOf (q : SReq W) : Option (Nat × List Nat) := some (q.hd.till.toNat, q.cells.map (·.x1.toNat))
/-- key, root and kind of leaf are made again, and check 103, as in the recursive design -/
def cardFits (b : Branch W) (c : Card W) : Bool := let y := E.KL b.alg (c.seed o sd)
  c.key == y.1 && (!c.single || c.root == root o DomainTagNumber.kn b.d [o.H DomainTagNumber.kl [y.1, y.2]]) && E.alg (if c.single then c.lz else c.label) == b.alg && DefaultFormat.lim o b.par E.T.tab c
/-- checks 125 and 77, and the shape of the header -/
def rowFits (br : U) (b : Branch W) (q : SReq W) : Bool := (E.off 125 || br == q.hd.branch) && q.ends && E.shape b q.hd
/-- check 74: no lane, or the recursive design's test on the text with the own key put in -/
def laneFits (J : Jn W) (tx : List W) : Bool := let t := J.text sd E.X tx
  tx.length == 2 || tx.length == 2 + E.X.nt + J.lv.length && (E.off 74 || E.X.ok J.t J.lv.length (t.drop 2)) && E.X.dig o t != zero o
def Dt.X (g : Dt W) : W := (val o).climb DomainTagNumber.nd (E.Hs.Nf (val o) g.mk0 g.e) g.pt
/-- check 152 beside a base ask -/
def Dt.ok (b : Branch W) (k : Card W) (g : Dt W) : Bool := k.vr == o.H DomainTagNumber.vr [g.vf, g.mk0] && g.pt.length == b.par.dI + b.par.dH
def gateDevice (br : U) (a : GateAsk E) : Option (GateScr W × Rep E) := (E.T.at? br).bind fun b => let K := E.KL b.alg
  match a with
  | .base .. => none
  | .pair lb tx => if (E.off 135 || E.X.names o lb tx) && (E.alg lb == b.alg && E.X.pr (tx.drop 2)) then some ({ kind := 6, who := tx.head?.map (false, ·) },
      .pair (myLeaf o K sd lb).1 (myLeaf o K sd lb).2 (E.X.LK sd lb (tx.drop 2)) (partOf o (findKey o sd) (nu o lb)) (partOf o (fs o sd) (nu o lb))) else none
  | .join J tx => ((join o b.par K b.r b.d sd (J.withText o sd E.X tx)).filter fun _ => (E.off 135 || E.X.names o J.label tx) && (laneFits o E sd J tx && E.alg J.label == b.alg)).map fun y =>
      ({ kind := 9, who := tx.head?.map (false, ·), words := y.1.avk o b.d sd :: (val o).n J.t :: o.num J.lv.length :: E.X.terms tx }, .card y)
  | .found q bl nk y => (opn o b.d E.m (findKey o sd) q.hd).bind fun u =>
    ((pressFx o b.par K b.d sd E.m E.X (voidK o b.par (E.chkF b y)) q bl nk).filter fun _ => rowFits E br b q && u.lv.length ≤ b.r && (q.paid o b.par).countP (·.v != 0) ≤ 4).map fun ps =>
      ({ kind := 7, who := (readTx o E.m E.X q.hd u).head?.map (false, ·), cap := sumV (q.acts true), life := lifeOf q }, .sigs ps none (myLeaf o K sd u.label).2)
  | .shw c en tx k p ct vf mk0 e pt => (whoOf o E c tx).bind fun w => ((shwDevice o b.par E.Hs b.d E.tf sd c en k p ct vf mk0 e pt).filter fun _ => cardFits o E sd b c).map fun y =>
      ({ kind := 2, who := some w, told := [y.2] }, .adr y.1 y.2)
  | .shwCard c en j k X => let pk := c.pk o b.par b.d sd j
    if c.single && c.ok o b.par b.d sd en && cardFits o E sd b c then some ({ kind := 2, who := some (true, c.label), told := [fpS o b.par E.tf pk k X] }, .adr pk (fpS o b.par E.tf pk k X)) else none
  | .all => some ({ kind := 11 }, .find (fs o sd))
  | .see h => ((opn o b.d E.m (findKey o sd) h).filter fun u => (E.off 149 || u.tag o == (u.card o K b.d sd).tag o b.d sd) && txOk o E.m E.X h u).map fun u =>
      ({ kind := 12, who := (readTx o E.m E.X h u).head?.map (false, ·) }, .seen (u.card o K b.d sd, u.tag o) u.vf)
def gateYes (s : GateScr W) (a : GateAct E) : Bool := s.kind == a.kind && s.who == a.who && s.words == a.words && s.cap ≤ a.cap &&
  s.life.all (fun l => l.1 != 0 && l.1 ≤ a.till || l.2.any (· ≤ a.last))
/-- THE RELEASE -/
def gateRelease (act : GateAct E) (br : U) : GateAsk E → Option (Rep E)
  | .base a tx t => (act.base.filter fun _ => act.kind == 0 && !E.O.ceded a).bind fun g => match (E.O.card a).filter (!·.1.single) with
    | none => if act.who.isNone then (E.O.give none g br a).map (.base · none) else none
    | some k => (E.T.at? br).bind fun b => if ((act.who.isSome && whoOf o E k.1 tx == act.who) && (!E.O.dated a || E.off 152 || t.any (·.ok o b k.1))) && (E.off 151 || k.2 == k.1.tag o b.d sd) then
        (E.O.give (some (k.1.avk o b.d sd)) g br a).map fun y => .base y ((t.filter fun _ => E.O.dated a).map fun t => fpS o b.par E.tf (E.O.word y) t.k (t.X o E)) else none
  | a => ((gateDevice o E sd br a).filter (gateYes E ·.1 act)).map (·.2)
variable {E}
def Rep.pool : Rep E → List (W × W) | .base y _ => E.O.pool y | .sigs ps .. => ps | _ => []
def Rep.tags : Rep E → List (Card W × W) | .base y _ => E.O.tags y | .card c => [c] | _ => []
open LedgerRules.ChainCircuits.SingleDevice TransparentLane _root_.Lane in
/-- the recursive design's device as the base part: its pair, part and shared enrolment are ceded. dt on (dated strings): pool Show goes too; mint and lane Show need a path (check 70 fails at a lane input or the host's key).
    With dt off, every Show is the recursive design's, a group's by name and tag -/
def oneBase (dt : Bool) (net : Prim) (o : Ops W4) (T' : Table W4) (KL : Nat → W4 → W4 × W4) (c : Cf W4 Bytes) (occ : W4 → Card W4 → SReq W4 → Bool) (seed : Nat) : BaseDev W4 where
  Ask := SingleDevice.Ask
  Act := Who × SingleDevice.Act
  Ans := SingleDevice.Ans
  card := SingleDevice.Ask.card
  req | .press _ _ _ q _ => some q | _ => none
  ceded | .leaf .. | .share _ | .join .. => true | .shw .. => dt | _ => false
  dated | .shwM .. | .shwL .. => dt | .press _ _ _ q _ => dt && (q.hd.coin != 0 || q.tau.isSome) | _ => false
  word | .words l => l.headD .z | _ => .z
  give w g := SingleDevice.give net o T' KL c occ seed ((w.map .avk).getD g.1) g.2
  pool | .sigs p _ => p | _ => []
  tags | .card y => [y] | _ => []
end LedgerRules.ChainCircuits
