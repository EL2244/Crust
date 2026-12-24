import LedgerRules.BuiltLaneNode
import WalletProgram.RunUniverse
import WalletGames.RecursiveNet
/-! LawL.page on OnceLinks.net S: the shared ground. -/
namespace LedgerRules.HushGames.OnceLinks
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe
variable (S : Setup)
/-- blocks and mints as the node read them; lane bytes -/
def chOf : List Blk → List (ChainCircuits.Blk W4 × List (Mt W4)) | [] => [] | b :: c => ((next S (state S c) b).map (·.2)).getD ([], []) :: chOf c
def lzOf (c : List Blk) : List Bytes := c.map fun b => (cutG b.2.2).1
/-- what an accepted chain c gives off collisions. D, D2: pool calls; BL: lane calls; Sh: sections shown; Sg: the authority fact (page needs none) -/
structure Ground (Sg : W4 × W4 → Prop) (D D2 : List (Safe.Call W4)) (BL : List (_root_.Lane.Cl Nat)) (Sh : List (Safe.Scr Bytes)) (c : List Blk) where
  F : Fam S.o S.b0.par S.Hs
  par : ∀ t, F.at' t = (br S t).par
  blk : ∀ b r, b :: r <:+ c → b.1.ht = r.length ∧ (next S (state S r) b).isSome ∧ ∀ x ∈ (chOf S (b :: r)).head?, x.1.flatten.map (·.1) = bodies S b
  cs : ChainS S.o S.b0.par S.Hs F.sch ((chOf S c).map (Fam.mb S.o)) (state S c).1
  fr : Fresh (chOf S c)
  w : WitClean F Sg (chOf S c) D D2
  run : LaneRun S.o S.b0.par (laneBuilt S.o S.c) (lzOf c) (chOf S c) (state S c).2.1
  nc : NC S.net.H (zero S.o) (BL.map toW)
  lane : LaneSafe S.o S.b0.par S.c (S.c.lim BL) Sh (lzOf c) (chOf S c) (state S c).2.1
/-- the two halves of a tx's reading: pool notes; mints and lane coins -/
def madeP (k : Key) (c : List Blk) (b : Blk) (x : Tx) : List (Item W4) := made S k c b { x with sec := none }
def madeL (k : Key) (c : List Blk) (b : Blk) (x : Tx) : List (Item W4) := (made S k c b x).drop (madeP S k c b x).length
/-- one half of page: lines l shown, extra value e that may leave, s notes more than due -/
def Half (k : Key) (own : Prop) (strs : List (List W4)) (y gone mk : List (Item W4)) (l : List (To W4)) (e : Int) (s : Nat) : Prop :=
  let new := mk.filter fun i => y.all (·.id != i.id); let due := l.filter fun t => t.2.1 != 0 && strs.any fun s => fpOf S s == t.1 && owns S k s
  sub due (new.map (·.to)) = true ∧ (own → sumV (N := net S) gone - sumV (N := net S) new + (due.map fun t => (t.2.1 : Int)).sum ≤ (l.map fun t => (t.2.1 : Int)).sum + e ∧
    new.countP (fun e => e.to.2.1 != 0 && e.kind == 0) ≤ due.length + s)
end LedgerRules.HushGames.OnceLinks
