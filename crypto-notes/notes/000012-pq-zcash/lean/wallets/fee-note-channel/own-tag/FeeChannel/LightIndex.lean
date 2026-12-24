import FeeChannel.FeeNoteChannel
import FeeChannel.LightReader
/-! The fee-note protocol's Index and light Sync. A row stands for its head; entries and lists are the reads ent and lst. -/
namespace LedgerRules.ChainCircuits
deriving instance DecidableEq for PK
abbrev Rwf (W : Type) := Nat × Body W
/-- facts: a receipt (watched), a sent payment, a held note -/
inductive It (W : Type) | rcv (b : Rwf W) (g : GoF W) | snt (b : Rwf W) (g : GoF W) | hld (t : Nat) (y : PK W × Note W)
  deriving DecidableEq
abbrev Etr (W : Type) := Rwf W × (Fat W × W) × Nat
/-- the server of one session: digests and lists by window, mint rows with heights, private reads (none = void or owed) -/
structure Srv (W : Type) where
  tip : Nat
  dig : Nat → W
  lst : Nat → Option (List (Nat × Nat))
  mints : List (Nat × Nat × Nat × W × U)
  ent : Nat → Nat → Option (Etr W)
  nf : Nat → W → Option (Option (Rwf W))
/-- advice; of a list read the wallet keeps the window and the list, and uses the list only through its digest dg -/
structure Wal (W : Type) extends LightReaderBox.Adv (It W) where
  seen : List (Nat × List (Nat × Nat)) := []
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (X : FeePay W) (au vr : W) (G : Nat) (dg : List (Nat × Nat) → W)
namespace FeePay
def ix (bs : List (Rwf W)) : List (Etr W) := bs.flatMap fun b => (X.ents o b.2.toHd).zipIdx.map (b, ·)
def row (y : Etr W) : Nat × Nat := (X.cut 8 y.2.1.2, y.2.1.1.tau)
def rcvI (b : Rwf W) (g : GoF W) : List (It W) := [.rcv b g, .hld b.1 (X.pub o au vr g.j, X.note o g)]
def sntI (b : Rwf W) (g : GoF W) : List (It W) := .snt b g :: (X.kept o P au vr b.2 [g]).map (.hld b.1)
def own (b : Rwf W) : List (It W) := (X.kept o P au vr b.2 []).map (.hld b.1) ++ (X.outgoing o P (X.ovk o vr) b.2).flatMap (X.sntI o P au vr b)
def sys : LightReaderBox.Sys (It W) (Rwf W) W where
  E := P.E
  ht := (·.1)
  t | .rcv b _ | .snt b _ => b.1 | .hld t _ => t
  key | .rcv b g | .snt b g => X.mkB o P g (b.2.A o) | .hld _ y => y.1.mkk o P y.2
  lim | .rcv _ g, f | .snt _ g, f => P.off (.slot 120) || 0 < g.x && f ≤ endE g.x | _, _ => true
  files := files o P Hs
  next | .rcv a g, b => ((X.thin o P g b.2).filter fun _ => X.hits o P Hs (a, g) b).toList.flatMap (X.rcvI o au vr b)
       | .snt a g, b => ((X.thin o P g b.2).filter fun _ => X.hits o P Hs (a, g) b).toList.flatMap (X.sntI o P au vr b)
       | _, b => X.own o P au vr b
def seed (y : Etr W) : List (It W) := let ik := X.ik o vr
  ((List.range (X.q ik)).filterMap (X.recv o P ik (fun j => (X.pub o au vr j).pk o P) y.1.2 y.2.1)).flatMap (X.rcvI o au vr y.1) ++
  if y.2.1.1.tau == X.tag o (X.ck o vr) (X.cut 8 y.2.1.2) then X.own o P au vr y.1 else []
def mintI (ms : List (Nat × Nat × Nat × W × U)) : List (It W) := ms.filterMap fun m => (X.mv.minted o P au vr m.2).map fun y => .hld m.1 (pakV o au vr y.j, y.nt)
def pass (r : Nat × Nat) : Bool := (X.ck o vr :: (List.range (X.q (X.ik o vr))).map (X.tagKey o (X.ik o vr))).any fun k => r.2 == X.tag o k r.1
/-- window w (G blocks): the list, and a tested row for each pass; none = owed -/
def window (s : Srv W) (w : Nat) : Option ((Nat × List (Nat × Nat)) × List (Etr W)) := do
  let l ← s.lst w; let ys ← (l.zipIdx.filter (X.pass o vr ·.1)).mapM (s.ent w ·.2)
  guard (cks P [(123, ys.map X.row == l.filter (X.pass o vr)), (124, ys.Nodup), (125, ys.all (·.1.1 / G == w))]); pure ((w, l), ys)
def ask (s : Srv W) (f : Nat) (k : W) : Option (Option (Rwf W)) :=
  (s.nf f (Hs.Nf (val o) k (.ofNat f))).filter (·.all fun b => P.off (.slot 126) || b.1 / P.E == f && files o P Hs k b)
/-- Sync: read the windows whose digest is new, then walk; up x: epochs asked; h: height below which absence was final -/
def sync (up : It W → Nat) (h : Nat) (s : Srv W) (a : Wal W) : Option (Wal W) :=
  let rs := ((List.range (s.tip / G + 1)).filter fun w => !a.seen.any fun y => y.1 == w && (P.off (.slot 127) || dg y.2 == s.dig w)).filterMap (X.window o P vr G s)
  ((X.sys o P Hs au vr).sync (ask o P Hs s) up (fun _ => a.h) h s.tip a.toAdv (rs.flatMap (·.2.flatMap (X.seed o P au vr)) ++ X.mintI o P au vr s.mints) (P.off (.slot 134))).map
    (⟨·, a.seen ++ rs.map (·.1)⟩)
/-- the same with no step counter: the session ends in a' -/
def SyncK (up : It W → Nat) (h : Nat) (s : Srv W) (a a' : Wal W) : Prop :=
  let rs := ((List.range (s.tip / G + 1)).filter fun w => !a.seen.any fun y => y.1 == w && (P.off (.slot 127) || dg y.2 == s.dig w)).filterMap (X.window o P vr G s)
  ∃ v, (X.sys o P Hs au vr).Sync (ask o P Hs s) up (fun _ => a.h) h a.toAdv (rs.flatMap (·.2.flatMap (X.seed o P au vr)) ++ X.mintI o P au vr s.mints) (P.off (.slot 134)) v ∧
    ⟨v, a.seen ++ rs.map (·.1)⟩ = a'
/-- a fork at height h -/
def back (h : Nat) (a : Wal W) : Wal W := ⟨(X.sys o P Hs au vr).cut h a.toAdv, a.seen.filter fun y => P.off (.slot 128) || (y.1 + 1) * G ≤ h⟩
def win (bs : List (Rwf W)) (w : Nat) : List (Etr W) := (X.ix o bs).filter (·.1.1 / G == w)
/-- Index: the true server -/
def index (tip : Nat) (bs : List (Rwf W)) (ms : List (Nat × Nat × Nat × W × U)) : Srv W :=
  ⟨tip, fun w => dg ((X.win o G bs w).map X.row), fun w => some ((X.win o G bs w).map X.row), ms, fun w => ((X.win o G bs w)[·]?),
    fun f w => some (bs.find? fun b => b.1 / P.E == f && (filed P b).contains w)⟩
/-- balance of a light wallet: held notes with no hit -/
def unspent (a : Wal W) : List (Note W) := ((a.S.filter fun x => !a.dead.any (·.2 == x)).filterMap fun | .hld _ y => some y.2 | _ => none).eraseDups
end FeePay
end LedgerRules.ChainCircuits
