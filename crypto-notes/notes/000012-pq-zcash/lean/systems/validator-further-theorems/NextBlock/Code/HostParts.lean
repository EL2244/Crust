import NextBlock.Code.ChainLimits
import NextBlock.Code.OctetProver
import NextBlock.Code.HeldItems
import NextBlock.Code.SealItems
import NextBlock.Code.GroupPaths
import Acceptance.WalletRows.Payer
import Hiding.Code.FastForms
/-! The host from its parts. -/
namespace ByteValidator
/-- The kit, the deal, stubs, coins and strings by group, the replies for groups that no seat signs. -/
structure HX where
  (fl : Files Lib) (d : Deal) (u : Nat → Str × Str × GS) (fs : List (List Str))
/-- Tape h of a group: bits of its words from 2^17 on; words 16 + p are salts. -/
def tape (f : Nat → Wd 32) (h : Nat) : Mk.Tp := fun q => .ofNat 2 ((f (2 ^ 17 + 2 ^ 20 * h + q.1 / 256)).1[q.1 / 8 % 32]!.1 >>> (q.1 % 8))
open Mk in
def Deal.gr (c : Cfg) (fl : Files Lib) (d : Deal) (g : Nat) : Gr := let T := (fl.at (d.x 0).step).tb; let po := d.O.po c d.ch fl.x.ap.hm g; let x := d.x g
  let X := fill2 T.K c x po (d.O.wit c d.ch g) (d.O.seat c d.ch g) (d.O.more c d.ch g); let f := d.O.fr g; let s := close T (tape f 0)
  let y := shownF T x (xr (xr (bitsS T X) (on (spare T) (tape f 1))) (xr (on (free T) (tape f 0)) (put 4 s)))
  ⟨x, po, f 4, fun p => f (16 + p) ++ y.1 p, fun s i => if i = 0 then [] else y.2 s i⟩
def Deal.req (fl : Files Lib) (d : Deal) (g : Nat) : Req 1 := let f := d.O.fr g; ⟨0, .ofNat _ g, wdOf 32 fl.aty, f 1, wdOf 32 (d.x g).m, wdOf 96 (f 7 ++ f 8 ++ f 9)⟩
def luck0 : Luck := ⟨wdOf _ [], wdOf _ [], wdOf _ [], wdOf _ [], fun _ => wdOf _ [], fun _ => wdOf _ [], fun _ _ => wdOf _ []⟩
def hostAt (c : Cfg) (fl : Files Lib) (t : Nat) (d : Deal) : Q (HX × List (Req 1)) := let A := fl.x.ap; (formQ (fl.at (d.x 0).step).tb d.O.C (d.gr c fl)).bind fun u =>
  ((List.range' t ((d.x 0).R - t)).map fun i => (d.req fl i, d.O.fr i 5, d.O.fr i 6)).foldr
    (fun (q, z, tn) e l => press A.dev 0 A.hm z tn (vk z) luck0 q fun y => e (l ++ [y])) (fun l => .done (⟨fl, d, u, l⟩, (List.range t).map (d.req fl))) []
def hostQ (c : Cfg) (nf : Nets Lib) (g : Log) (bs : List Str) (w : Wish) : Q (HX × List (Req 1)) :=
  (deal c nf.net g bs w).bind fun d => hostAt c (nf.kit (d.x 0).br) w.a.t d
/-- The coins of approvals, asked again; the calls of an item. -/
def askAc (aty : Str) (x : Stmt) : Q Str := callQ 4 "q a" (aq aty x (zero 32) 0) none fun a => callQ 4 "q a" (aq aty x (lnk a) 1) none fun b =>
  callQ 4 "q a" (aq aty x (lnk b) 2) none fun c => .done (acoin 0 a ++ (acoin 1 b ++ (acoin 2 c ++ [])))
def acs (aty : Str) (st : Nat → Stmt) : Nat → Q (List Str)
  | 0 => .done []
  | n + 1 => (acs aty st n).bind fun l => (askAc aty (st n)).bind fun a => .done (l ++ [a])
def Held.lay (fl : Files Lib) (h : Held) (i : Item) : List St := let T := (fl.at i.st.step).tb
  layOf T i (h.b.gp (placesOf 40 (i.co.drop T.n6))) (shownA h.y.toArray (apPlaces (i.ac.drop 1232)))
namespace HX
variable (z : HX × List (List Str))
def y (g : Nat) : List Str := (z.2 ++ z.1.fs).getD g []
def as (g : Nat) : Str := if g < (z.1.d.x g).R then asOf (z.1.u g).2.2.pc (z.1.d.x g) (y z g) else []
def st (g : Nat) : Stmt := {z.1.d.x g with stub := (z.1.u g).1, as := as z g}
def held (g : Nat) : Held := ⟨(st z g).cut, (z.1.u g).2.1, (z.1.u g).2.2, y z g⟩
def it (ac : Nat → Str) (g : Nat) : Item := ⟨(st z g).cut, (z.1.u g).2.1, ac g⟩
def shut (l : List Item) : Q Str := (shutP z.1.fl l.toArray (fun i => (held z i.st.g).lay z.1.fl i) (List.range l.length)).play (·.u.elim0) fun s =>
  .done (z.1.d.blk (fun g => (z.1.u g).1) (as z) s)
def close : Q Str := (acs z.1.fl.aty (st z) (z.1.d.x 0).R).bind fun l => shut z ((List.range z.1.d.O.C).map (it z (l.getD · [])))
end HX
/-- One seal holds 512 groups. -/
def limH (c : Cfg) (nf : Nets Lib) (r : Coin) (b : Br) : Option Lim := if (nf.k0 :: nf.ks).all (fun f => f.testHonest r && (f.tb.blind && f.tb1.blind)) then
  (limL c nf (2 ^ 20) b).map fun e => {e with n := min e.n 1024} else none
/-- With no wish: the empty block. -/
def payH (c : Cfg) (nf : Nets Lib) (g : Log) (bs : List Str) : Option Wish → Q ((HX ⊕ Str) × List (Req 1))
  | some w => (hostQ c nf g bs w).bind fun x => .done (.inl x.1, x.2)
  | none => (quietQ c nf.net g bs).bind fun b => .done (.inr b, [])
def closeH : HX ⊕ Str → List (List Str) → Q Str
  | .inl x, y => HX.close (x, y)
  | .inr b, _ => .done b
/-- The same closer for the payer of the statement. -/
def closeZ (f : List ByteArray) (x : PX × List Str) : Q Str := let fl := (Raws.of f).load.k0; let s := (PX.st x).cut; (askAc fl.aty (PX.st x)).bind fun ac =>
  (shutP fl #[⟨s, x.1.u.2.1, ac⟩] (Held.lay fl ⟨s, x.1.u.2.1, x.1.u.2.2, x.2⟩) [0]).play (·.u.elim0) .done
def theH : Host theZ := ⟨HX ⊕ Str, fun c f => limH c (Raws.of f).load, fun c f => payH c (Raws.of f).load, closeH⟩
end ByteValidator
