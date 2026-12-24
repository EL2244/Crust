import NextBlock.Code.GroupPaths
import Hiding.GroupProver
/-! Bodies and wires as the prototype lays them; Derive and Check on them; the calls that a seal makes of them. -/
namespace ByteValidator
open ReferenceRows LaidStrings
def Q.pg {α : Type} : Q α → Pg 0 α
  | done a => .out a
  | ask p _ k => .ask p fun a => (k a).pg
def segs (n : Nat) (w : Nat → Nat) (s : Str) : Array Str := (cut ((List.range n).map w) s).toArray
def sized (n : Nat) (w : Nat → Nat) (s : Str) (S : Array Str) : Bool := s.length = ((List.range n).map w).sum ∧ ∀ k < n, S[k]!.length = w k
def shutT (D : Nat) (pl : List Nat) : List Nat := (List.range 64).filter (· ∉ pl.map (· / 2 ^ D))
def Opn.of (D : Nat) (pl : List Nat) (col : Nat → Str) (path : Nat → Nat → Str) (rs : Nat → Str) : Opn := let st := pl.map (· / 2 ^ D)
  let t := tab 64 fun t => if t ∈ st then let q := st.idxOf t; upTo (col q) (path q) pl[q]! D else rs ((shutT D pl).idxOf t); ⟨col, path, (t[·]!)⟩
def Opn.ok (o : Opn) (D : Nat) (pl : List Nat) : Bool := (∀ t < 64, (o.top t).length = 64) ∧ (pl.map (· / 2 ^ D)).Nodup
namespace GP
variable (b : GP) (x : Stmt) (T : Tables)
def alg (w : V) : Bool := let c1 := b.c x 0; let rt := b.o.rt b.pc; let m2 := b.ms x 2; let m3 := b.ms x 3; let m4 := b.ms x 4; let m5 := b.ms x 5
  let z := val (b.ms x 6); let X := tab T.m3 fun n => Xt (wt n) 1 10; let e := tab 1664 fun n => (entIx n).elim 0 (kw m5)
  kw m2 63 + w[33]! + sum 113 (fun j => pw c1 rt j * w[1447 + j]!) = 0 ∧ kw m3 31 + sum 316 (fun j => kw m2 j * w[1560 + j]!) = 0 ∧
  sum T.NP3 (fun j => sum T.m3 (X[·]![j]!) * kw m4 j) + sum 156 (fun j => kw m3 j * w[1876 + j]!) = 0 ∧
  sum 1664 (fun n => e[n]! * w[T.PAL + (n + 64) % 1664]!) + gatesV e (tab 192 (w[T.PRC + ·]!)) (tab 112 (w[T.PW + ·]!)) +
    sum T.NP3 (fun j => kw m4 j * w[2032 + j]!) + sum T.DL (fun j => kw m5 (1624 + j) * w[T.PS + j]!) = 0 ∧
  sum 1752 (fun i => (F.ofBool (z.testBit (256 + 64 * i + 48)) + if i < 1624 then kw m5 i else 0) * w[T.PT + i]!) + sum T.DL (fun j => kw m5 (1624 + j) * w[T.PU + j]!) = 0
/-- key, ports, pc, four messages, v, 0, v0, z, 0, nonces, siblings; a column: salt, symbols, 0, salt, path; shut tops. -/
def wid (k : Nat) : Nat := if k < 12 then [32, 1696, 112, 10240, 5056, 2496, 16 * T.NP3, 25984, 640, 16 * T.DL, 14016, 320][k]! else if k < 19 then 4
  else if 40 ≤ k ∧ k < 600 then [16, 2 * T.ns, 128 * T.NB - 16 - 2 * T.ns, 16].getD ((k - 40) % 14) 64 else 64
def of (pl : List Nat) (S : Array Str) : GP := ⟨S[0]!, S[1]!, S[2]!, fun i => if i < 5 then S[2 + i]! else if i = 5 then S[7]! ++ S[9]! else S[10]!,
  fun i h => S[19 + 3 * i + h]!, fun i => val S[12 + i]!, .of 10 pl (fun q => S[40 + 14 * q]! ++ (S[40 + 14 * q + 3]! ++ S[40 + 14 * q + 1]!))
    (fun q l => S[40 + 14 * q + (4 + l)]!) (S[600 + ·]!)⟩
def seg (rs : Nat → Str) (k : Nat) : Str := if k < 3 then [b.key, b.po, b.pc][k]! else if k < 7 then b.m (k - 2) else if k = 7 then (b.m 5).take 25984 else if k = 9 then (b.m 5).drop 25984
  else if k = 10 then b.m 6 else if k < 12 then zero (wid T k) else if k < 19 then le 4 (b.no (k - 12)) else if k < 40 then b.sib ((k - 19) / 3) ((k - 19) % 3)
  else if k < 600 then let q := (k - 40) / 14; let u := b.o.col q; [u.take 16, u.drop 32, zero (wid T k), sl u 16 16].getD ((k - 40) % 14) (b.o.path q ((k - 40) % 14 - 4)) else rs (k - 600)
end GP
/-- Check of the body s, on the coins co. -/
def testG (T : Tables) (x : Stmt) (co s : Str) : Bool := let S := segs 624 (GP.wid T) s; let pl := placesOf 40 (co.drop T.n6); let i : Item := ⟨x, co, []⟩
  (sized 624 (GP.wid T) s S && (x.Fits ∧ co.length = T.nco) && T.okW i) && let b := GP.of pl S; let G := T.gw T.pre i
  (S[8]! = zero 640 && S[11]! = zero 320 && (List.range 40).all fun q => S[40 + 14 * q + 2]! = zero (GP.wid T 42) &&
    (List.range T.ns).all fun j => j = 55 ∨ 56 + T.g.size ≤ j → sl (b.o.col q) (32 + 2 * j) 2 = zero 2) &&
  b.o.ok 10 pl && (List.range 7).all (fun i => sl x.stub (60 * i) 60 = (H (b.sh x i 3)).take 60) && b.tie x && b.alg x T G.w && (b.hints x T G).all (·.toNat % 2 ^ 16 = 0)
def rndQ (hd stub : Str) (no : Nat) : Nat → Q (Option (List Ans × Str))
  | 0 => .done (some ([], zero 32))
  | i + 1 => (rndQ hd stub no i).bind (·.elim (.done none) fun u => callQ 4 "q" (hd ++ (u.2 ++ qs stub no (i + 1))) none fun a =>
    .done (if zbits i a then some (u.1 ++ [a], lnk a) else none))
def coQ (T : Tables) (x : Stmt) : Q (Option Str) := (rndQ (x.ty ++ (x.nx ++ x.nr)) x.stub (x.g / 8) 7).bind fun u => .done (u.bind (T.coins 0 ·.1))
def checkQ (T : Tables) (x : Stmt) (s : Str) : Q Bool := (coQ T x).bind fun co => .done (co.any (testG T x.cut · s))
/-- Group j of what a release shows: key, six messages, leaves, opened columns. -/
def shownG (y : Array Str) (po j : Nat) (pl : List Nat) : GP := let o := 2 + 65583 * j
  ⟨y[o]!, le 1696 po, le 112 (po / 2 ^ 13568), (y[o + ·]!), fun _ _ => [], fun i => val (sl y[1]! (4 * i) 4), .full 10 (y[o + 7 + ·]!) (y[o + 65543 + ·]!) pl⟩
def sibOf (i : Nat) (w : List Str) (j : Nat) : Nat → Str
  | 0 => w.getD (j ^^^ 1) (zero 64)
  | h + 1 => let p := j / 2 ^ (h + 1) ^^^ 1; if p * 2 ^ (h + 1) < w.length then H (sheaf i 0 w h p) else zero 64
def packQ (T : Tables) (J : List (Stmt × Nat)) (y : List Str) (j : Nat) : Q (Str × Str) := let Y := y.toArray; let x := J[j]!.1
  let stub := (List.range 7).flatMap fun i => sl Y[0]! (64 * i) 60
  (coQ T {x with stub := stub}).bind fun co => let pl := placesOf 40 ((co.getD []).drop T.n6); let B := J.zipIdx.map fun z => shownG Y z.1.2 z.2 pl
    let w := tab 7 fun i => B.map fun b => H (b.c x i); let b := {shownG Y J[j]!.2 j pl with sib := fun i => sibOf i w[i]! j}; let r := (shutT 10 pl).toArray
    .done (stub, (List.range 624).flatMap (b.seg T fun k => b.o.top r[k]!))
namespace AP
variable (a : AP) (pc m : Str) (g : Nat)
/-- key, free words; a column: salt, 143 symbols, path; shut tops. -/
def wid (k : Nat) : Nat := if k = 0 then 32 else if k = 1 then 7300 else if k < 224 then [32, 286].getD ((k - 2) % 6) 64 else 64
def of (A : ApTab) (pc ac : Str) (S : Array Str) : AP := let pl := apPlaces (ac.drop 1232)
  let y := ApprovalWords.expand A pc (ac.take 416) (sl ac 416 816) pl (S[1]! ++ (List.range 37).flatMap fun q => S[2 + 6 * q + 1]!)
  ⟨S[0]!, fun i => if i = 1 then y.1 else y.2.1, .of 4 pl (fun q => S[2 + 6 * q]! ++ y.2.2[q]!) (fun q l => S[2 + 6 * q + (2 + l)]!) (S[224 + ·]!)⟩
def free (m2 m3 : Str) : Str := m2.take 3588 ++ ((List.range 132).flatMap (fun i => sl m2 (3600 + 16 * (i + (i + 15) / 33)) 16) ++ (m3.take 496 ++ m3.drop 512))
def seg (rs : Nat → Str) (k : Nat) : Str := if k = 0 then a.key else if k = 1 then free (a.m 1) (a.m 2) else if k < 224 then
  let q := (k - 2) / 6; [(a.o.col q).take 32, sl (a.o.col q) 32 286].getD ((k - 2) % 6) (a.o.path q ((k - 2) % 6 - 2)) else rs (k - 224)
end AP
def testA (A : ApTab) (m : Str) (g : Nat) (pc as ac s : Str) : Bool := let S := segs 251 AP.wid s
  (sized 251 AP.wid s S && ([m, pc, as].map List.length = [32, 112, 180] ∧ g < 4096)) && let a := AP.of A pc ac S
  a.o.ok 4 (apPlaces (ac.drop 1232)) && (List.range 3).all fun i => sl as (60 * i) 60 = (H (a.c pc m g i)).take 60
def acT (ty m : Str) (g : Nat) (as : Str) : Q Str := let x := {(default : Stmt) with m := m, g := g, as := as}
  callQ 4 "q a" (aq ty x (zero 32) 0) none fun a => callQ 4 "q a" (aq ty x (lnk a) 1) none fun b => callQ 4 "q a" (aq ty x (lnk b) 2) none fun c =>
  .done (acoin 0 a ++ (acoin 1 b ++ (acoin 2 c ++ [])))
def chapQ (A : ApTab) (ty m : Str) (g : Nat) (pc : Str) (w : Str × Str) : Q Bool := (acT ty m g w.1).bind fun ac => .done (testA A m g pc w.1 ac w.2)
def wireQ (ty m : Str) (g : Nat) (pc : Str) (y : List Str) : Q (Str × Str) := let Y := y.toArray; let a := shownA Y []
  let as := (List.range 3).flatMap fun i => (H (a.c pc m g i)).take 60
  (acT ty m g as).bind fun ac => let pl := apPlaces (ac.drop 1232); let a := shownA Y pl; let r := (shutT 4 pl).toArray
    .done (as, (List.range 251).flatMap (a.seg fun k => a.o.top r[k]!))
def itemT (T : Tables) (ty : Str) (x : Stmt) : Q (Option Item) := (coQ T x).bind fun co =>
  (if x.g < x.R then acT ty x.m x.g x.as else .done []).bind fun ac => .done (co.map (⟨x.cut, ·, ac⟩))
/-- The inputs of all calls of the item i with body and wire y. -/
def callsP (T : Tables) (A : ApTab) (i : Item) (y : Str × Str) : List St := let b := GP.of (placesOf 40 (i.co.drop T.n6)) (segs 624 (GP.wid T) y.1)
  layOf T i b (if i.pair then .of A b.pc i.ac (segs 251 AP.wid y.2) else ⟨[], b.m, b.o⟩)
end ByteValidator
