import Validator.ValidatorParts.Tab
import Std.Data.HashMap
/-! The census: the bit equations that Sup and Dbl need are among those of the tables. -/
namespace ByteValidator
/-- The constant 1, public words, ports, a row (times p if byp), view q of row (i, s) of the strip at hand. -/
inductive Row where
  | one | pub | port
  | cell (h a i s : Nat) (byp : Bool)
  | loc (i s q : Nat)
  deriving DecidableEq, Hashable
abbrev Atom := Row × Nat
inductive Src where
  | cp (r : Row) (s : Nat)
  | cut (r : Row) (s n : Nat)
  | bc (r : Row) (s : Nat)
  | pre (r : Row) (s : Nat)
  | nm (r : Row) (s : Nat)
  | k (w : Nat)
def kat (w b : Nat) : List Atom := if w.testBit b then [(.one, 0)] else []
def Src.at (j : Nat) : Src → List Atom
  | cp r s => [(r, s + j)]
  | cut r s n => if j < n then [(r, s + j)] else []
  | bc r s => [(r, s)]
  | pre r s => (List.range j).map fun i => (r, s + i)
  | nm r s => [(r, s + max j 1)]
  | k w => kat w j
/-- For j < n the sources add up to 0. -/
abbrev Fact := Nat × List Src
def Fact.at (f : Fact) (j : Nat) : List Atom := f.2.flatMap (·.at j)
def TT.at (z : TT) (n : Nat) : List Atom :=
  if z.sh ≤ n / 64 then (plane z.y (n / 64 - z.sh)).elim [] fun p => [(.loc z.i z.s p.1, 64 * p.2 + n % 64)] else []
def TT.flat (z : TT) : Bool := z.y < 26 && (z.sh = 0 || z.sh < 8 && (List.range 7).all fun u => plane z.y (u + 1) = none)
def TE.row (z : TE) : Row := .cell z.h z.a z.i z.s z.byp
def padw (t w : Nat) : Nat := w + 2 ^ 51 * t + 0x9F * 2 ^ 56
open Src Row
/-- Box k (row 0: input and output, row 3: the chosen half), AND row r. -/
def bx (k s : Nat) : Row := cell 0 (k / 2) (2 * (k % 2)) s false
def an (r : Nat) : Row := cell 0 (30 + r) 0 1 false
def cpy (n : Nat) (r : Row) (s : Nat) (r' : Row) (s' : Nat) : Fact := (n, [cp r s, cp r' s'])
def tag (b t w : Nat) : Fact := (64, [cp (bx b 0) 1024, k (padw t w)])
def rlnk (b s b' : Nat) : Fact := cpy 512 (bx b 0) s (bx b' 0) 1088
def wrd (r : Row) (cm : Nat) : List Fact := [cpy 496 r 512 (bx cm 0) 1088, (16, [cp r 1008, k 4096])]
def yt (b re e : Nat) : List Fact := [cpy 51 (bx b 0) 1024 pub e, (1, [cp (bx b 0) 1075, cp (bx re 3) 512, cp pub (e + 51), k 1]),
  (12, [cp (bx b 0) 1076, cp pub (e + 52), k 0x9F5])]
def pathF (o t : Nat) : List Fact := [cpy 512 (bx (o + t + 1) 3) 0 (bx (o + t) 0) 1088, tag (o + t + 1) 23 (t + 2)]
/-- Input j: boxes from o (ak, nk, pk, ow, cm, k1, k2, y0, y1, path), AND rows from a. -/
def inF (j o a : Nat) : List Fact := [(256, [cp (bx (o + 1) 0) 256]), cpy 256 (bx (o + 1) 0) 512 pub 0, (256, [cp (bx (o + 1) 0) 768]), tag (o + 1) 4 0,
  rlnk (o + 2) 512 (o + 1), tag (o + 2) 5 0, (256, [cp (bx (o + 3) 0) 256]), rlnk (o + 3) 512 (o + 2), tag (o + 3) 6 0,
  rlnk (o + 4) 0 (o + 3), cpy 248 (bx (o + 4) 0) 776 pub 264, (13, [cp (bx (o + 4) 0) 1075, k 0x13E7]),
  cpy 256 (bx (o + 5) 0) 0 (bx (o + 1) 0) 0, (256, [cp (bx (o + 5) 0) 256]), tag (o + 5) 8 0,
  cpy 256 (bx (o + 6) 0) 0 (bx (o + 3) 0) 0, (256, [cp (bx (o + 6) 0) 256]), tag (o + 6) 9 0,
  (512, [cp (an a) 0, bc (bx (o + 7) 3) 512]), cpy 256 (bx (o + 7) 0) 256 pub 0, cpy 512 (bx (o + 7) 0) 512 (an a) 1024,
  cpy 1024 (bx (o + 8) 0) 0 (bx (o + 7) 0) 0, cpy 512 (bx (o + 7) 0) 1088 port (512 * j),
  cpy 512 (cell 0 ((o + 8) / 2) (2 * ((o + 8) % 2)) 0 true) 1088 port (1024 + 512 * j),
  (256, [cp (an (a + 1)) 512, cp (bx (o + 7) 0) 0, cp (bx (o + 5) 0) 1088, cp (bx (o + 6) 0) 1088]),
  (256, [cp (an (a + 1)) 0, bc (bx (o + 7) 3) 512]), (256, [cp (an (a + 1)) 1024]),
  cpy 496 (bx (o + 9) 3) 0 (bx (o + 4) 0) 1088, (4, [cp (bx (o + 9) 3) 508, k 1]), tag (o + 9) 23 1,
  (512, [cp (an (a + 2)) 512, cp (bx (o + 48) 0) 1088, cp pub 2304]), (512, [cp (an (a + 2)) 0, bc (bx (o + 7) 3) 512]), (512, [cp (an (a + 2)) 1024]),
  cpy 51 (an (a + 3)) 512 (bx (o + 4) 0) 1024, (51, [cp (an (a + 3)) 0, bc (bx (o + 7) 3) 512, k (2 ^ 51 - 1)]), (51, [cp (an (a + 3)) 1024]),
  cpy 256 (bx (105 + j) 0) 512 pub 512, (256, [cp (bx (105 + j) 0) 768, cp pub 256, k j]), (13, [cp (bx (105 + j) 0) 1075, k 0x13E7]),
  cpy 496 (bx (105 + j) 0) 1088 pub (1280 + 512 * j)] ++ (wrd (bx (o + 5) 0) (o + 4) ++ (wrd (bx (o + 6) 0) (o + 4) ++ (wrd (an a) (o + 4) ++
  (yt (o + 7) (o + 7) 2816 ++ (yt (o + 8) (o + 7) 2944 ++ (List.range 39).flatMap (pathF (o + 9)))))))
/-- The adder at bit s of AND row r: its sum, its two inputs. -/
def sm (r s : Nat) : List Src := [cp (an r) s, cp (an r) (512 + s), pre (an r) (1024 + s)]
def ad (r s : Nat) (x y : List Src) : List Fact :=
  [(64, cp (an r) s :: pre (an r) (1024 + s) :: x), (64, cp (an r) (512 + s) :: pre (an r) (1024 + s) :: y)]
def balF : List Fact := ad 14 192 [cut (bx 11 0) 1024 51] [cut (bx 60 0) 1024 51] ++ (ad 14 256 (sm 14 192) [cp pub 3456] ++
  (ad 14 320 [cut (bx 106 0) 1024 51] [cut (bx 107 0) 512 51] ++ (ad 14 384 (sm 14 320) [cp pub 3328] ++ (ad 14 448 (sm 14 256) [cp (bx 112 0) 256] ++
  (ad 15 0 (sm 14 384) [cp (bx 111 0) 256] ++ (ad 15 64 [cut (bx 105 0) 1024 51] [cp pub 3072] ++
  [(64, sm 14 448 ++ sm 15 0), (64, sm 15 64 ++ [cut (bx 107 0) 512 51])]))))))
def planF : List Fact := [cpy 512 (bx 108 0) 512 pub 768, tag 108 15 1, rlnk 109 0 108, cpy 512 (bx 109 0) 512 (an 5) 1024, tag 109 14 1,
  rlnk 110 0 109, cpy 512 (bx 110 0) 512 (an 9) 1024, tag 110 14 2, rlnk 113 0 110, tag 113 14 3, rlnk 111 512 113,
  (64, [cp (bx 111 0) 1024, cp pub 3584, k (padw 13 0)]), cpy 512 (bx 111 0) 1088 port 2048,
  (64, [cp (bx 112 0) 1024, cp pub 3712, k (padw 13 0)]), cpy 512 (bx 112 0) 1088 port 2560]
def readF (h a o f : Nat) : List Fact := [cpy 1024 (cell h a 22 0 false) 0 (bx (o + 7) 0) 0, (64, [cp (cell h a 22 0 false) 1280, k f]),
  (64, [cp (cell h a 22 0 false) 1344, cut (bx (o + 9) 3) 496 12])]
/-- A fact on bits n0 .. of the local equation (to, pl). -/
abbrev LFact := (Nat × Nat × Nat) × Fact
def jn (i s : Nat) : List LFact := [((i, 3 * s, 0), cpy 512 (loc i s 1) 0 (loc i (s + 1) 2) 0), ((i, 3 * s + 1, 0), cpy 512 (loc i s 1) 512 (loc i (s + 1) 2) 512),
  ((i, 3 * s + 2, 0), cpy 512 (loc i s 1) 1024 (loc i (s + 1) 2) 1024), ((i, 9, 64 * s), cpy 64 (loc i s 1) 1536 (loc i (s + 1) 2) 1536)]
def callL (i : Nat) : List LFact := jn i 0 ++ (jn i 1 ++ (jn i 2 ++ [((i, 12, 64), 448, [cp (loc i 0 3) 1088]), ((i, 9, 192), 64, [cp (loc i 0 3) 1536])]))
def boxL (i : Nat) : List LFact := callL (i + 1) ++ [((i + 1, 10, 0), cpy 512 (loc (i + 1) 0 3) 0 (loc i 0 0) 0),
  ((i + 1, 11, 0), cpy 512 (loc (i + 1) 0 3) 512 (loc i 0 0) 512), ((i + 1, 12, 0), cpy 64 (loc (i + 1) 0 3) 1024 (loc i 0 0) 1024),
  ((i + 1, 13, 0), cpy 512 (loc (i + 1) 3 4) 0 (loc i 0 0) 1088), ((i + 1, 14, 0), 512, [cp (loc (i + 1) 0 3) 0, cp (loc (i + 1) 0 5) 0, cp (loc i 3 0) 0])]
def andL (i s : Nat) : LFact := ((i, s, 0), cpy 512 (loc i s 8) 0 (loc i s 0) 1024)
def upL (t : Nat) : List LFact := [((t + 3, 12, 0), 64, [cp (loc (t + 3) 0 3) 1024, k (padw 25 (t + 1))]),
  ((t + 3, 10, 0), 512, [cp (loc (t + 3) 0 3) 0, cp (loc (t + 3) 0 5) 0, cp (loc (t + 2) 3 4) 0])]
def readL : List LFact := [((0, 10, 0), cpy 512 (loc 0 0 3) 0 (loc 22 0 0) 0), ((0, 11, 0), cpy 512 (loc 0 0 3) 512 (loc 22 0 0) 512),
  ((0, 12, 0), 64, [cp (loc 0 0 3) 1024, cp (loc 22 0 0) 1280, k (padw 10 0)]), ((1, 10, 0), cpy 512 (loc 1 0 3) 0 (loc 0 3 4) 0),
  ((1, 11, 0), 512, [cp (loc 1 0 3) 512]), ((1, 12, 0), 64, [cp (loc 1 0 3) 1024, k (padw 12 0)]), ((1, 13, 0), cpy 256 (loc 1 3 4) 0 (loc 22 0 0) 1024),
  ((2, 12, 0), 64, [cp (loc 2 0 3) 1024, k (padw 24 0)]), ((2, 9, 320), 1, [cp (loc 2 0 7) 0]),
  ((2, 10, 0), 256, [cp (loc 2 0 3) 0, cp (loc 2 0 5) 0, cp (loc 2 0 6) 0, cp (loc 22 1 0) 0, pre (loc 22 1 0) 1024, k (2 ^ 256 - 1)]),
  ((2, 10, 256), 256, [cp (loc 2 0 3) 256, cp (loc 2 0 5) 256, cp (loc 2 0 6) 256, cp (loc 22 1 0) 768, pre (loc 22 1 0) 1280]),
  andL 22 1, andL 22 2, ((22, 4, 0), 256, [cp (loc 22 1 0) 512, pre (loc 22 1 0) 1024, nm (loc 22 0 0) 1024, k 1]),
  ((22, 4, 256), 256, [cp (loc 22 1 0) 256, pre (loc 22 1 0) 1280, nm (loc 22 0 0) 1024, k (2 ^ 256 - 2)]),
  ((22, 5, 0), 1, [cp (loc 22 1 0) 767, cp (loc 22 1 0) 1279, cp (loc 22 0 0) 1279, k 1]),
  ((22, 5, 64), 1, [cp (loc 22 0 0) 1279, cp (loc 22 1 0) 511, cp (loc 22 1 0) 1535]),
  ((22, 6, 0), 64, [cp (loc 22 2 0) 0, pre (loc 22 2 0) 1024, cp (loc 22 0 0) 1280, k (2 ^ 64 - 1)]),
  ((22, 6, 64), 64, [cp (loc 22 2 0) 512, pre (loc 22 2 0) 1024, cp (loc 22 0 0) 1344]),
  ((22, 9, 0), 343, [pre (loc 22 2 0) 64, cp (loc 22 2 0) 576]), ((22, 10, 0), 342, [cp (loc 22 2 0) 1088]),
  ((22, 11, 0), cpy 1 (loc 22 2 0) 918 (loc 22 2 0) 63)] ++ ((List.range 22).flatMap callL ++ (List.range 19).flatMap upL)
namespace Tables
variable (T : Tables)
def xat (q : Eqn) (b : Nat) : List Atom := q.E.flatMap (fun z => let r := z.row; (srcs T.xp[z.pat]! b).map (r, ·)) ++
  (q.pub.map (fun i => (pub, 128 * i + b)) ++ (q.port.map (fun i => (port, 128 * i + b)) ++ kat q.k b))
def lat (q : Loc) (n : Nat) : List Atom :=
  q.T.flatMap (·.at n) ++ (q.L.flatMap (fun z => let r := Row.loc z.i z.s 0; (srcs T.lp[z.pat]! n).map (r, ·)) ++ kat q.C n)
/-- A hint: pieces of first terms, with their equations. -/
def cands : Std.HashMap Row (List (Nat × Piece)) := T.ne.fold (fun e _ m => match T.E[e]!.E with
  | [] => m
  | z :: _ => m.insert z.row (T.xp[z.pat]!.map (e, ·) ++ m.getD z.row [])) {}
def xhas (m : Std.HashMap Row (List (Nat × Piece))) (f : Fact) : Bool := f.1.all fun j _ => let l := f.at j; let r := l.headD (one, 0)
  (m.getD r.1 []).any fun z => (z.2.s ≤ r.2 && r.2 < z.2.s + z.2.n) && (z.1 < T.ne && z.2.d + (r.2 - z.2.s) < 128 &&
    T.xat T.E[z.1]! (z.2.d + (r.2 - z.2.s)) = l)
def lhas (c : Nat) (f : LFact) : Bool := let q := T.lc c f.1.1 f.1.2.1
  f.1.1 < 32 && f.1.2.1 < 16 && f.1.2.2 + f.2.1 ≤ 512 && q.T.all (·.flat) && f.2.1.all fun j _ => T.lat q (f.1.2.2 + j) = f.2.at j
def has (n : Nat) : Bool := T.slot[n]! < T.g.size && T.g[T.slot[n]!]! = n
def reads (m : Std.HashMap Row (List (Nat × Piece))) (j f : Nat) : Bool := let h := 1 + (j * T.K + f) / 64; let a := (j * T.K + f) % 64
  h < T.be && T.c h a = 4 && T.P[64 * h + a]! = [⟨22, 2, 21, 13, f⟩] && (Nat.all 22 fun i _ => T.has (128 * h + i)) &&
  (readF h a (7 + 49 * j) f).all (T.xhas m)
def census : Bool := let m := T.cands
  (T.TN = 342 && T.has 1 && T.has 3 && T.g.size.all (fun k _ => T.slot[T.g[k]!]! = k) &&
    Nat.all 59 fun a _ => T.c 0 a = (if a < 30 then 1 else 3) && T.P[a]! = []) &&
  ((boxL 0 ++ boxL 2).all (T.lhas 1) && (andL 0 1 :: (boxL 0 ++ boxL 2)).all (T.lhas 3) &&
    (((21, 13, 0), 512, [cp (Row.loc 21 3 4) 0, k T.e0]) :: readL).all (T.lhas 4)) &&
  (inF 0 7 5 ++ (inF 1 56 9 ++ (planF ++ balF))).all (T.xhas m) && T.K.all fun f _ => T.reads m 0 f && T.reads m 1 f
end Tables
end ByteValidator
