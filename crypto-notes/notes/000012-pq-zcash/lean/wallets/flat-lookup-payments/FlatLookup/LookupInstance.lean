import FlatLookup.FlatModel
import FlatLookup.LookupDebts
/-! FL as an instance of the abstract session: what servers index, how keys are tried, what the wallet learns, and the test that a send makes on its inputs. One row here stands for all the rows of a body that the wallet reads. -/
namespace LedgerRules.ChainCircuits
abbrev Rwb (W : Type) := Nat × Body W
/-- a receipt, a row of Sent, a note, its spend -/
inductive Fl (W : Type) | rcv (b : Rwb W) (g : Got W) | snt (b : Rwb W) (g : Got W) | hld (t : Nat) (g : Got W) | spt (t : Nat) (g : Got W)
  deriving DecidableEq
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (F : FL W) (pg t0 kd : Nat) (au vr : W)
namespace FL
def filed (b : Rwb W) : List W := b.2.pairs.map fun g => if b.2.x.toNat = b.1 / P.E then g.1 else g.2
def files (k : W) (b : Rwb W) : Bool := (filed P b).contains (Hs.Nf (val o) k (.ofNat (b.1 / P.E)))
def nk (g : Got W) : W := (pakV o au vr g.j).mkk o P g.nt
def raw (h : Hd W) : List (List W) := (F.X.parse o (F.sH o h).memo).toList.flatMap (·.2)
/-- Index files the mark (0) and the tag of entry a (a + 1) -/
def fld (h : Hd W) (r : Nat) : Option Nat := ((F.ents o P F.ix h).find? (·.2 == r - 1)).map fun e => if r = 0 then F.mark o h else F.top o e.1
def seed (b : Rwb W) : Nat → List (Fl W)
  | 0 => if F.marked o P au vr b.2 then (F.own o P kd au vr b.2).map (.hld b.1) ++ (F.sent o P kd vr b.2).map (.snt b) else []
  | r + 1 => ((F.ents o P kd b.2.toHd).filter (·.2 == r)).flatMap fun e => (F.reads o P kd (F.ik o vr) (pkJ o P au vr) b.2 e).flatMap fun g => [.rcv b g, .hld b.1 g]
/-- a need: the run of (mark, nu), passed by a key -/
def sy : LookupSessions.Sy (Fl W) (Rwb W) W W ((Bool × Nat) × W) where
  E := P.E
  ht := (·.1)
  t | .rcv b _ | .snt b _ => b.1 | .hld t _ | .spt t _ => t
  key | .hld _ g => nk o P au vr g | _ => zero o
  lim | .hld .., _ => true | _, _ => false
  files := files o P Hs
  next | .hld _ g, b => [.spt b.1 g] | _, _ => []
  word k f := Hs.Nf (val o) k (.ofNat f)
  filed := filed P
  ents b := List.range ((F.raw o b.2.toHd).length + 1)
  name b r l := (F.fld o P b.2.toHd r).isSome && l.1 == (r == 0, F.nuA o b.2.toHd (r - 1))
  seed := F.seed o P kd au vr
  marks b r := r == 0 && F.marked o P au vr b.2
  lazy | .hld .. => true | _ => false
  opens _ := false
  pg
  t0
  tag _ b r := (F.fld o P b.2.toHd r).getD 0
  pass _ l t := t == F.tag l.1.1 l.2 l.1.2 % 2 ^ 64
  off c := P.off (.slot (203 + c))
variable (pre : LookupSessions.Tab → Bool × Nat → Nat → Nat)
/-- the filter, in clear under the tie: (mark, nu) and salted top bits of the tag -/
def occ (bs : List (Rwb W)) (T : LookupSessions.Tab) : List ((Bool × Nat) × Nat) := (bs.filter (LookupSessions.inT T ·.1)).flatMap fun b => (List.range ((F.raw o b.2.toHd).length + 1)).filterMap fun r =>
  (F.fld o P b.2.toHd r).map fun t => let n := (r == 0, F.nuA o b.2.toHd (r - 1)); (n, pre T n t)
/-- the trials: k_0 on marks, the q keys on entries -/
def names (T : LookupSessions.Tab) (l : List ((Bool × Nat) × Nat)) : List ((Bool × Nat) × W) := let ks := (List.range (F.q kd)).map fun i => F.tk o (F.X.ek (F.X.dk o (F.ik o vr) i))
  l.flatMap fun y => ((if y.1.1 then [F.k0 o vr] else ks).filter fun k => pre T y.1 (F.tag y.1.1 k y.1.2 % 2 ^ 64) == y.2).map (y.1, ·)
/-- a part of a need: by any rule on (mark, nu); mu: with mints -/
def part (pi : Bool × Nat → Bool) (mu : Bool) : Option (Rwb W × Nat) → Bool | none => mu | some (b, r) => pi (r == 0, F.nuA o b.2.toHd (r - 1))
def mintI (m : PS W) (ms : List (Nat × Nat × Nat × W × U)) : List (Fl W) := ms.filterMap fun y => (m.minted o P au vr y.2).map (.hld y.1)
variable (w : LookupSessions.Fs (Fl W) (Rwb W) W) (b : Nat)
/-- notes held below b and not seen spent; those that Send may take -/
def notes : List (Fl W) := let S := (F.sy o P Hs pg t0 kd au vr).close w.met b
  S.filter fun | .hld _ g => S.all (fun | .spt _ y => y != g | _ => true) | _ => false
def funds : List (Fl W) := (F.notes o P Hs pg t0 kd au vr w b).filter ((F.sy o P Hs pg t0 kd au vr).clean w b)
end FL
end LedgerRules.ChainCircuits
