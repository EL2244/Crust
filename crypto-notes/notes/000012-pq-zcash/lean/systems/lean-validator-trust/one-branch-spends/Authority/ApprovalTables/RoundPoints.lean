import Validator.ValidatorParts.Main
import Authority.ApprovalTables.ApprovalPlaces
/-! The three round points of an approval, and the approvals of a chain. -/
namespace ByteValidator
/-- The digests sent up to round i (from 0), 64 bytes apart; the input of round i. -/
def ads (as : Str) : Nat → Str
  | 0 => sl as 0 60
  | i + 1 => ads as i ++ zero 4 ++ sl as (60 * (i + 1)) 60
def aq (aty : Str) (x : Stmt) (lk : Str) (i : Nat) : Str := aty ++ x.m ++ lk ++ le 4 (i + 1) ++ le 28 x.g ++ ads x.as i
/-- The first n rounds, with the link and the calls so far. -/
def arnds (g : Log) (aty : Str) (x : Stmt) : Nat → Option (List Rnd × Str × List Pt)
  | 0 => some ([], zero 32, [])
  | i + 1 => (arnds g aty x i).bind fun u => (gb g 4 rQa (aq aty x u.2.1 i)).bind fun z => (g z.1).map fun a =>
    let d := z.2 ++ u.2.2; (u.1 ++ [⟨z.1, d, a⟩], lnk a, z.1 :: d)
structure Apx where
  x : Stmt
  rs : List Rnd
def apx (g : Log) (aty : Str) (x : Stmt) : Option Apx := (arnds g aty x 3).map (⟨x, ·.1⟩)
/-- What round i adds to the coins; all coins. -/
def acoin (i : Nat) (a : Ans) : Str := a.out [416, 816, 222][i]! 1
def Apx.ac (o : Apx) : Str := o.rs.zipIdx.flatMap fun z => acoin z.2 z.1.ans
/-- The places that the last coin s (222 bytes) opens, in the order drawn (apPlaces: the same, rising). -/
def aplaces (s : Str) : List Nat := let w := tab 37 fun i => val (sl s (6 * i) 4)
  (List.range 37).map fun i => 16 * arrN (w[·]!) (i + 1) i + val (sl s (6 * i + 4) 1) % 16
def Apx.pub (o : Apx) : Octet := let ac := o.ac; ⟨o.rs.map (·.pt), o.rs.map (·.deps), o.x.g, apPlaces (ac.drop 1232), o.x.m ++ ac.take 1232⟩
def seats (ks : List Blk) : List Stmt := ((ks.flatMap (·.ys)).flatMap (·.st)).filter fun x => x.g < x.R
def appsOf {X : Type} (c : Cfg) (fl : Files X) (g : Log) (bs : List Str) : List Apx :=
  ((ledgerV c fl.net g bs).map fun r => (seats r.2).filterMap (apx g fl.aty)).getD []
end ByteValidator
