import Validator.ValidatorParts.Fast
/-! The tables of the group's rows, grouped by equation. A row is (h, a, i, s): block, strip, place, step; its
number on the third axis is 4h + s. Entries 0-1599 of a row are lanes 0-24, 1600-1663 the extra lane. -/
namespace ByteValidator
/-- Mode 0: bit s + j to d + j; 1: bit s to d + j; 2: the sum of bits s .. s + j - 1 to d + j (j < n); else: bit s to the set bits of d. -/
structure Piece where
  (s d n m : Nat)
  deriving DecidableEq, Inhabited
/-- The source bits that go to bit b. -/
def Piece.src (p : Piece) (b : Nat) : List Nat :=
  if p.m < 3 then
    if p.d ≤ b ∧ b < p.d + p.n then
      if p.m = 0 then [p.s + (b - p.d)] else if p.m = 1 then [p.s] else (List.range (b - p.d)).map (p.s + ·)
    else []
  else if p.d.testBit b then [p.s] else []
def srcs (l : List Piece) (b : Nat) : List Nat := l.flatMap (·.src b)
structure TT where
  (i s y sh : Nat)
  deriving DecidableEq
structure TL where
  (i s pat : Nat)
  deriving DecidableEq
structure TP where
  (i s to pl f : Nat)
  deriving DecidableEq
structure TE where
  (h a i s pat : Nat)
  byp : Bool
  deriving DecidableEq
/-- A local equation (class, to, pl) on 512 bits: symbols, patterns, a constant. -/
structure Loc where
  T : List TT := []
  L : List TL := []
  C : Nat := 0
  deriving Inhabited
/-- A cross equation on 128 bits (the O entries are written as 16 terms each). -/
structure Eqn where
  E : List TE := []
  pub : List Nat := []
  port : List Nat := []
  k : Nat := 0
  deriving Inhabited
/-- cl at 64h + a; loc at 512c + 16to + pl; P at 64h + a; g[k] = 32(4h + s) + i is the group in slot 64 + k, slot its inverse;
the first nO slots carry the word; e0 is the top of the empty file. -/
structure Tables where
  (K be NB TN NPW nO e0 : Nat)
  (cl g slot : Array Nat)
  (lp xp : Array (List Piece))
  loc : Array Loc
  P : Array (List TP)
  E : Array Eqn
namespace Tables
variable (T : Tables)
def ne : Nat := T.E.size
def m3 : Nat := 4 * T.be + 1
/-- Words of the second coin; rows of the oracle (slots 8 ..). -/
def nv : Nat := 480 + T.ne / 64 + 1
def nw : Nat := 64 * T.NB - 8
def c (h a : Nat) : Nat := T.cl[64 * h + a]!
def lc (c to pl : Nat) : Loc := T.loc[512 * c + 16 * to + pl]!
def okP (l : List Piece) : Bool := l.all fun p => p.s + p.n ≤ 1664 && 0 < p.n
def ok : Bool := (0 < T.be && T.be ≤ 32 && T.TN ≤ 1600 && 64 + T.g.size ≤ 64 * T.NB && T.NB ≤ 32 && T.nv ≤ 2044 && T.nO ≤ T.g.size) &&
  T.cl.all (· < 8) && T.g.all (· < 128 * T.be) && (T.lp.all okP && T.xp.all okP) &&
  T.loc.all (fun q => q.T.all (fun t => t.i < 32 && t.s < 4 && t.y < 28 && t.sh < 128) &&
    q.L.all fun t => t.i < 32 && t.s < 4 && t.pat < T.lp.size) &&
  T.P.all (·.all fun t => t.i < 32 && t.s < 4 && t.to < 32 && t.pl < 16 && t.f < T.K) &&
  T.E.all fun q => q.E.all (fun t => t.h < T.be && t.a < 64 && t.i < 32 && t.s < 4 && t.pat < T.xp.size) &&
    q.pub.all (· < 33) && q.port.all (· < T.NPW)
end Tables
/-- Entry n of a row is coordinate entIx n of its polynomial on the basis X_j (none: 0). -/
def entIx (n : Nat) : Option Nat :=
  if n < 1560 then some (n + 64) else if n < 1600 then some (n - 1539) else if n ≤ 1620 ∨ 1661 ≤ n ∧ n < 1664 then some (n - 1600) else none
/-- Plane u of symbol y < 23 is lane l of view q of the row: 1 L(A), 2 chi^-1 x, 3 In = L^-1 chi^-1 x, 4 A = two rounds on,
5 s1 (In_l + In_(8+l)), 6 s2 (In_l + In_(4+l)), 7 s1 s2, 8 x_l x_(8+l). -/
def plane (y u : Nat) : Option (Nat × Nat) :=
  if y < 12 then (if y % 4 < 3 then some (y / 4 + 1, 8 * (y % 4) + u) else if u = 0 then some (y / 4 + 1, 24) else none)
  else if y < 14 then some (y - 7, u)
  else if y = 14 then (if u = 0 then some (7, 0) else none)
  else if y < 22 then
    let lo := [0, 2, 4, 8, 16, 17, 24][y - 15]!; let l := lo / 8 * 8 + u
    if lo ≤ l ∧ l < [2, 4, 8, 16, 17, 24, 25][y - 15]! then some (4, l) else none
  else if y = 22 then some (8, u) else none
/-- Where the 128-bit rows are packed: if bit c = 16p + a of slot j holds bit b of row u, then wideIx j c = 128u + b. -/
def wideIx (j c : Nat) : Option Nat :=
  if j = 62 then (if c = 48 then some 0 else none)
  else if 16 ≤ j ∧ j < 62 ∧ 16 ≤ c ∧ 0 < 48 * (j - 16) + (c - 16) ∧ 48 * (j - 16) + (c - 16) < 2176 then some (48 * (j - 16) + (c - 16)) else none
end ByteValidator
