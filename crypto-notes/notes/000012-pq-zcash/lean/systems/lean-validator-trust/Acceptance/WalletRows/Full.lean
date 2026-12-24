import Authority.ApprovalTables.Census
import Validator.ValidatorParts.Stmt
import Std.Data.HashSet
/-! The test full: every equation bit of the tables is one of those below, and the defining ones are triangular. -/
namespace ByteValidator
open Src Row
/-- A sum; a product; bit j of the permutation on the first n bits of a row; bit u of the inverse of byte z of a box row. -/
inductive Fop where
  | lin (l : List Atom)
  | and (a b : Atom)
  | out (r : Row) (n j : Nat)
  | inv (n z u : Nat)
  deriving DecidableEq
def Fop.reads : Fop → List Atom
  | lin l => l
  | and a b => [a, b]
  | out r n _ => (List.range n).map (r, ·)
  | inv n z _ => (List.range 8).map fun u => (ar n, 64 * u + z)
def isTest (f : Fact) : Bool := match f.2 with
  | cp _ _ :: cp _ _ :: pre _ _ :: _ => true
  | cp (cell _ _ _ t _) s :: _ => if t = 1 then 1024 ≤ s else t = 0 && s = 1088
  | _ => true
def baseF : List Fact := inF 0 7 5 ++ (inF 1 56 9 ++ (planF ++ (balF ++ factsSeat)))
def dumF (o a : Nat) : List Fact := [(13, [cp (an a) 563]), (13, [cp (an a) 51, bc (bx (o + 7) 3) 512, k (2 ^ 13 - 1)]),
  (64, [cp (an a) 576, cut (bx (o + 9) 3) 496 12, cp pub 2816]), (64, [cp (an a) 64, bc (bx (o + 7) 3) 512, k (2 ^ 64 - 1)])]
def isPath (b : Nat) : Bool := 16 ≤ b && b < 56 || 65 ≤ b && b < 105
def moreD : List Fact := [(1, [cp (bx 2 0) 1024, k 1]), (256, [cp (bx 118 0) 256]), cpy 256 (bx 118 0) 512 port 3072, (256, [cp (bx 118 0) 768]), tag 118 22 1,
  (512, [cp (bx 118 0) 1088]), cpy 32 (an 14) 32 pub 4128, cpy 32 (an 14) 544 pub 4192, (16, [cp (an 14) 112]), (16, [cp (an 14) 624]),
  cpy 47 (an 14) 145 pub 3985, cpy 47 (an 14) 657 pub 4049] ++ (dumF 7 8 ++ (dumF 56 12 ++ (ad 15 192 [cut (bx 107 0) 576 56] [cut (bx 107 3) 576 56] ++
  ((List.range 9).map (fun q => cpy 1600 (bx (118 + (q + 1)) 0) 0 (bx (118 + q) 3) 0) ++
  ((List.range 118).filter (!isPath ·)).map fun b => cpy 512 (bx b 3) 0 (bx b 0) 0))))
def moreT : List Fact := [(13, [cp (an 8) 1075]), (64, [cp (an 8) 1088]), (13, [cp (an 12) 1075]), (64, [cp (an 12) 1088]),
  (64, sm 15 192 ++ [cut (bx 107 0) 512 51]), (8, [cp pub 256]), (16, [cp pub 1776]), (16, [cp pub 2288]), (64, [cp port 13504])] ++
  (List.range 8).map fun i => (64, [cp pub (2816 + 128 * i + 64)])
/-- Free bits: field i of family j is read from the row loc i j 0. -/
def setF (j : Nat) (L : List (Row × Nat × Nat)) : List Fact := L.zipIdx.map fun z => cpy z.1.2.2 z.1.1 z.1.2.1 (loc z.2 j 0) 0
def segI (j o : Nat) : List (Row × Nat × Nat) := [(bx o 0, 0, 256), (bx (o + 1) 0, 0, 256), (bx (o + 3) 0, 0, 256), (bx (o + 7) 0, 0, 256),
  (bx (o + 4) 0, 512, 256), (bx (o + 4) 0, 1024, 51), (bx (o + 9) 3, 496, 12), (bx (o + 7) 3, 512, 1), (bx (105 + j) 0, 0, 512), (bx (105 + j) 0, 1024, 51),
  (bx (o + 4) 0, 768, 8)]
def segG : List (Row × Nat × Nat) := [(bx 2 0, 0, 512), (bx 111 0, 0, 256), (bx 107 0, 512, 51), (bx 107 0, 576, 56), (bx 107 0, 640, 56), (bx 111 0, 256, 64),
  (bx 112 0, 0, 256), (bx 112 0, 256, 64), (bx 112 0, 320, 16), (bx 112 0, 336, 16), (bx 114 0, 0, 512), (bx 2 0, 512, 512), (bx 0 3, 512, 384), (bx 1 0, 512, 512),
  (bx 3 3, 512, 512), (bx 4 3, 512, 512), (bx 5 3, 512, 512), (bx 6 3, 512, 512), (ar 59, 0, 256), (bx 2 3, 512, 16), (bx 2 0, 1025, 15), (bx 118 0, 0, 256),
  (bx 107 3, 512, 56), (bx 107 3, 576, 56), (bx 107 3, 640, 56)]
def pairF (j : Nat) : List Fact := (List.range 40).map fun t => cpy 1024 (bx (7 + 49 * j + 9 + t) 0) 0 (loc t j 1) 0
def defF : List Fact := baseF.filter (!isTest ·) ++ (moreD ++ (setF 0 (segI 0 7) ++ (setF 1 (segI 1 56) ++ (setF 2 segG ++ (pairF 0 ++ pairF 1)))))
def aesB : List SB := (List.range 16).flatMap fun i => (List.range 13).flatMap (keyF · i) ++ (List.range 8).flatMap fun j =>
  fstF j i :: (List.range (14 - j / 7)).map (rndF · j i)
def fbits (L : List Fact) : List (List Atom) := L.flatMap fun f => (List.range f.1).map f.at
def linB (_ : Unit) : List (List Atom) := fbits defF ++ (aesB.flatMap (List.range 8).map ++ (List.range 5).map placeF)
def rng2 {α : Type} (n m : Nat) (f : Nat → Nat → α) : List α := (List.range n).flatMap fun i => (List.range m).map (f i)
def fsteps (L : List (List Atom)) : List (Atom × Fop) := L.map (fun l => (l.headD (one, 0), .lin l.tail)) ++
  (rng2 118 512 (fun b j => ((bx b 0, 1088 + j), .out (bx b 0) 1088 j)) ++ (rng2 10 1600 (fun q j => ((bx (118 + q) 3, j), .out (bx (118 + q) 0) 1600 j)) ++
  (rng2 29 512 (fun r n => ((an r, 1024 + n), .and (an r, n) (an r, 512 + n))) ++ rng2 1920 8 fun n u => ((ar (n / 64), 64 * u + (512 + n % 64)), .inv (n / 64) (n % 64) u))))
/-- Rows that are cells; g0: cells of block 0 that hold no call, or no cell. -/
def isCell : Row → Bool
  | cell .. => true
  | _ => false
def g0 : Atom → Bool
  | (cell h a i s y, n) => h = 0 && a < 64 && (i = 0 || i = 2) && s < 4 && !y && n < 1600
  | _ => true
def aix : Atom → Nat
  | (cell _ a i s _, n) => 1600 * (8 * a + 2 * i + s) + n
  | _ => 819200
/-- Hints: who defines a bit, and its rank. -/
def owns (S : List (Atom × Fop)) : Array (Option Fop) := S.foldl (fun o z => o.set! (aix z.1) (some z.2)) (.replicate 819200 none)
def rank (o : Array (Option Fop)) : Nat → Array Nat → Atom → Array Nat
  | 0, m, _ => m
  | f + 1, m, a => let i := aix a; if m[i]! ≠ 0 then m else match o.getD i none with
    | none => m
    | some p => let r := p.reads; let m := r.foldl (rank o f) m; let v := r.foldl (fun v b => max v m[aix b]!) 0; m.set! i (v + 1)
def ranks (S : List (Atom × Fop)) : Array Nat := let o := owns S; S.foldl (fun m z => rank o 100000 m z.1) (.replicate 819201 0)
def tri (S : List (Atom × Fop)) : Bool := let o := owns S; let m := ranks S
  S.all fun z => isCell z.1.1 && g0 z.1 && aix z.1 < 819200 && o.getD (aix z.1) none = some z.2 && z.2.reads.all fun b => g0 b && m[aix b]! < m[aix z.1]!
def swI (j o : Nat) : List (Nat × Option Atom) := (segI j o).map (fun z => (z.2.2, some (z.1, z.2.1))) ++ [(5, none)]
def swS : List (Nat × Option Atom) := [(512, none), (512, some (bx 2 0, 0)), (256, some (bx 111 0, 0)), (64, some (bx 107 0, 512)), (64, some (bx 107 0, 576)),
  (64, some (bx 107 0, 640))] ++ (swI 0 7 ++ (swI 1 56 ++ [(64, some (bx 111 0, 256)), (16, some (bx 111 0, 320)), (16, some (bx 111 0, 336)), (32, some (bx 111 0, 352)),
  (256, some (bx 112 0, 0)), (64, some (bx 112 0, 256)), (16, some (bx 112 0, 320)), (16, some (bx 112 0, 336)), (32, some (bx 112 0, 352)), (512, some (bx 114 0, 0)),
  (512, some (bx 2 0, 512)), (384, some (bx 0 3, 512)), (512, some (bx 1 0, 512)), (512, some (bx 3 3, 512)), (512, some (bx 4 3, 512)), (512, some (bx 5 3, 512)),
  (512, some (bx 6 3, 512)), (256, some (ar 59, 0)), (16, some (bx 2 3, 512)), (16, some (bx 2 0, 1024)), (96, none)]))
def sixB : List (Nat × Option Atom) → Nat → List (List Atom)
  | [], _ => []
  | z :: l, p => (List.range z.1).map (fun j => (port, 3328 + (p + j)) :: (bx (118 + (p + j) / 1088) 3, (p + j) % 1088) ::
      z.2.elim [] fun a => [(a.1, a.2 + j)]) ++ sixB l (p + z.1)
def testB (hm : Str) (K : Nat) : List (List Atom) := fbits (baseF.filter isTest ++ moreT) ++ (sixB swS 0 ++
  ((List.range 7).flatMap (fun j => (List.range 128).map (pcF (hmM hm j) j)) ++ (rng2 16 16 (fun i a => [(cell 1 a i 0 false, 1620), (bx 118 0, 16 * i + a)]) ++
  fbits ((List.range (2 * K)).flatMap fun n => readF (1 + n / 64) (n % 64) (7 + 49 * (n / K)) (n % K)))))
def akeyCell : Atom → Nat
  | (cell h a i s y, n) => 16384 * (16384 * h + 256 * a + 8 * i + 2 * s + y.toNat + 3) + n
  | (pub, n) => 16384 + n
  | (port, n) => 32768 + n
  | (_, n) => n
def cancel (l : List Atom) : List Atom := l.foldr (fun a r => if r.head? = some a then r.tail else a :: r) []
def nf (l : List Atom) : List Atom := cancel (l.mergeSort fun a b => akeyCell a ≤ akeyCell b)
def wideL (i : Nat) : List LFact := jn (i + 1) 0 ++ (jn (i + 1) 1 ++ (jn (i + 1) 2 ++ (((i + 1, 9, 192), cpy 64 (loc (i + 1) 0 3) 1536 (loc i 0 0) 1536) ::
  ((i + 1, 9, 256), cpy 64 (loc (i + 1) 3 4) 1536 (loc i 3 0) 1536) :: (List.range 3).flatMap fun g =>
    [((i + 1, 10 + g, 0), cpy 512 (loc (i + 1) 0 3) (512 * g) (loc i 0 0) (512 * g)), ((i + 1, 13 + g, 0), cpy 512 (loc (i + 1) 3 4) (512 * g) (loc i 3 0) (512 * g))])))
/-- The nodes above the one leaf of an empty file. -/
def empN : Nat → Str
  | 0 => H (frame 24 0 (zero 32 ++ le 32 (2 ^ 256 - 1) ++ le 32 (2 ^ 256 - 1) ++ le 32 (2 ^ 256 - 1)))
  | d + 1 => H (two 25 (d + 1) (empN d) (padN d))
namespace Tables
variable (T : Tables)
def okA' : Atom → Bool
  | (cell h a i s _, _) => a < 64 && i < 32 && T.has (32 * (4 * h + s) + i)
  | (.loc .., _) => false
  | _ => true
def xfull (S : Std.HashSet (List Atom)) : Bool := T.ne.all fun e _ => Nat.all 128 fun b _ => let l := T.xat T.E[e]! b; l.all T.okA' && S.contains (nf l)
def lfull (c : Nat) (skip : List (Nat × Nat)) (L : List LFact) : Bool := Nat.all 32 fun t _ => Nat.all 16 fun p _ => (t, p) ∈ skip ||
  let q := T.lc c t p; let M := L.filter fun f => f.1.1 = t && f.1.2.1 = p
  q.T.all (·.flat) && Nat.all 512 fun n _ => let l := T.lat q n; l = [] || M.any fun f => n - f.1.2.2 < f.2.1 && l = f.2.at (n - f.1.2.2)
def full (hm : Str) : Bool := let L := linB ()
  (T.TN = 342 && 64 * T.be = 64 + 2 * T.K && 0 < T.K && T.e0 = val (empN 19) && T.g.size.all (fun k _ => T.slot[T.g[k]!]! = k) &&
    (Nat.all 64 fun a _ => T.c 0 a = (if a < 30 then 1 else if a < 59 then 3 else 5) && T.P[a]! = []) &&
    (2 * T.K).all (fun n _ => T.c (1 + n / 64) (n % 64) = 4 && T.P[64 + n]! = [⟨22, 2, 21, 13, n % T.K⟩]) &&
    T.be.all fun h _ => Nat.all 4 fun s _ => Nat.all 23 fun i _ =>
      (if h = 0 then 3 < i || i % 2 = 0 && (s = 2 || s = 1 && i = 2) else i = 22 && s = 3) || T.has (32 * (4 * h + s) + i)) &&
  (T.gate8 0 && T.gate8 1 && T.lhas 4 ((21, 13, 0), 512, [cp (.loc 21 3 4) 0, k T.e0]) && T.lfull 1 [(0, 2), (0, 3)] (boxL 0 ++ boxL 2) &&
    T.lfull 3 [] (andL 0 1 :: (boxL 0 ++ boxL 2)) && T.lfull 5 [] (wideL 0 ++ wideL 2) && T.lfull 4 [(21, 13)] (((2, 9, 320), 64, [cp (.loc 2 0 7) 0]) :: readL)) &&
  tri (fsteps L) && T.xfull (.ofList (([] :: (L ++ testB hm T.K)).map nf))
end Tables
end ByteValidator
