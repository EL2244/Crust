import Acceptance.WalletRows.Calls
import Acceptance.WalletRows.LoadTests
import Acceptance.WalletRows.Fill
/-! The strings of a group and of an approval, with paths; the calls of an item, in the order of sites. -/
namespace ByteValidator
open ReferenceRows LaidStrings
/-- Opened columns by number, their paths, all tops. -/
structure Opn where
  (col : Nat → Str) (path : Nat → Nat → Str) (top : Nat → Str)
def upTo (u : Str) (s : Nat → Str) (p : Nat) : Nat → Str := climb 29 (fun l => (p.testBit l, s l)) (H (frame 28 0 u))
def Opn.rt (o : Opn) (pc : Str) : Str := frame 31 tRt (pc ++ (List.range 64).flatMap o.top)
def spg (u : Str) : List St := (sponge u).1
def Opn.lay (o : Opn) (D q p : Nat) : List St := spg (frame 28 0 (o.col q)) ++ rng D fun l =>
  let z := pairOf (p.testBit l, o.path q l) (upTo (o.col q) (o.path q) p l); spg (two 29 (l + 1) z.1 z.2)
/-- A group's strings. -/
structure GP where
  (key po pc : Str) (m : Nat → Str) (sib : Nat → Nat → Str) (no : Nat → Nat) (o : Opn)
namespace GP
variable (b : GP) (x : Stmt) (T : Tables)
def c1d : Str := b.key ++ (x.nx ++ (b.po ++ H (b.o.rt b.pc)))
def ms (i : Nat) : Str := msS i x.nx (b.m i)
def c : Nat → Str
  | 0 => frame 30 (2 ^ 32) (b.c1d x)
  | i + 1 => two 30 ((i + 2) * 2 ^ 32) (H (c i)) (H (b.ms x (i + 1)))
def sh (i : Nat) : Nat → Str
  | 0 => b.c x i
  | h + 1 => two 31 (shw i h + if h = 2 then b.no i else 0) (if x.g.testBit h then b.sib i h else H (sh i h)) (if x.g.testBit h then H (sh i h) else b.sib i h)
def hints (G : GW) : V := let m1 := b.ms x 1; let m6 := b.ms x 6; let y1 := tab 640 (kw m1); let y6 := tab 7008 fun k => sym m6 (32 + 2 * k)
  tab 40 fun q => let p := G.w5 (tab 40 fun j => if j = q then 1 else 0); let u := frame 28 0 (b.o.col q)
    phiInv (sum T.ns (fun j => sym u (32 + 2 * j) * G.w[T.PC + 64 * T.NB * q + (8 + j)]!) + (sum 7008 (fun k => y6[k]! * p[k]!) + sum 640 fun k => y1[k]! * p[7008 + k]!))
def tie : Bool := let y := fun t => name (sl b.po (64 * t) 64)
  (x.n00 = y 0 ∧ x.n01 = y 1 ∧ x.a = y 4 ∧ x.a' = y 5) ∧ if x.p = 1 then x.n10 = y 2 ∧ x.n11 = y 3 else sl b.po 128 128 = zero 128
def lay (h : Nat → F) (pl : Nat → Nat) : List St := let up := fun i => rng 3 fun h => spg (b.sh x i (h + 1))
  rng 40 (fun q => b.o.lay 10 q (pl q)) ++ rng 4 (fun m => [.ofFn fun l => hlane h (25 * m + l)]) ++ spg (b.o.rt b.pc) ++ spg (b.c x 0) ++ up 0 ++
  rng 6 (fun i => spg (b.ms x (i + 1)) ++ spg (b.c x (i + 1)) ++ up (i + 1)) ++ rng 6 fun t => spg (two 12 0 (sl (b.c1d x) (64 + 64 * t) 64) [])
end GP
/-- An approval's strings. -/
structure AP where
  (key : Str) (m : Nat → Str) (o : Opn)
namespace AP
variable (a : AP) (pc m : Str) (g : Nat)
def c : Nat → Str
  | 0 => two 30 (g * 2 ^ 36 + 2 ^ 32) (a.key ++ m) (H (a.o.rt pc))
  | i + 1 => two 30 ((i + 2) * 2 ^ 32) (H (c i)) (H (msS (i + 1) m (a.m (i + 1))))
def lay (pl : Nat → Nat) : List St := rng 37 (fun q => a.o.lay 4 q (pl q)) ++ spg (a.o.rt pc) ++ spg (a.c pc m g 0) ++ spg (msS 1 m (a.m 1)) ++ spg (a.c pc m g 1) ++
  spg (msS 2 m (a.m 2)) ++ spg (a.c pc m g 2)
end AP
def layOf (T : Tables) (i : Item) (b : GP) (e : AP) : List St := let h := b.hints i.st T (T.gw T.pre i); let pl := i.pl T; let pa := apPlaces (i.ac.drop 1232)
  b.lay i.st (h[·]!) (pl[·]!) ++ if i.pair then e.lay b.pc i.st.m i.st.g (pa[·]!) else []
/-- Columns, paths and tops from all leaves. -/
def Opn.full (D : Nat) (lv col : Nat → Str) (pl : List Nat) : Opn := let t := tab 64 (tn 29 lv D); ⟨col, fun q l => tn 29 lv l (pl[q]! / 2 ^ l ^^^ 1), (t[·]!)⟩
def shownA (y : Array Str) (pl : List Nat) : AP := ⟨y[0]!, (y[·]!), .full 4 (y[3 + ·]!) (y[1027 + ·]!) pl⟩
def GS.gp (b : GS) (pl : List Nat) : GP := let lv := tab 65536 (H ∘ b.cs); let m := tab 7 b.m; let u := tab 40 (b.col pl[·]!)
  ⟨b.key, b.po, b.pc, (m[·]!), b.sib, b.no, .full 10 (lv[·]!) (u[·]!) pl⟩
end ByteValidator
