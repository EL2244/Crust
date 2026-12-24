import Validator.ValidatorParts.StageFiles
/-! Load tests for honest acceptance: covers leave no weight, places fit, every row is a reference row. -/
namespace ByteValidator
namespace SealFront
/-- The wires that may carry weight. a u is the wire that u stands for. -/
abbrev Sp := Array Bool
@[inline] def Sp.on (s : Sp) (i : Nat) : Sp := s.setIfInBounds i true
@[inline] def Sp.off (s : Sp) (i : Nat) : Sp := s.setIfInBounds i false
namespace Prog
variable (G : Prog) (a : Nat → Nat)
def addS (s : Sp) (u : Nat) : Sp := s.on (if a u = G.n then G.n else u)
def startS : Sp := (List.range G.P.fx.size).foldl (fun (s : Sp) j => (s.on (G.n + 1 + j)).on G.n)
  ((List.range G.P.az.size).foldl (fun s j => G.addS a s G.P.az[j]!) (.replicate G.size false))
def expandS (s : Sp) (w : Nat) : Sp := let q := G.P.W[w]!; if q.t ≠ 1 then s else
  (q.ps.zipIdx G.p0[w]!).foldl (fun s z => if a z.1.1 = G.n then G.addS a s z.1.2 else if a z.1.2 = G.n then G.addS a s z.1.1 else s.on (G.b + z.2))
    (q.ls.foldl (fun s u => G.addS a s u.1) (q.xs.foldl (G.addS a) ((s.off w).on G.n)))
def takeS (c : Nat) (s : Sp) (z : Nat × Bool) : Sp := let u := G.pr[z.1]!; if a (if z.2 then u.2 else u.1) = c then s.off (G.b + z.1) else s
def tg (l : List Ent) : List Nat := l.flatMap fun e => e.c :: e.ts.map fun z => let u := G.pr[z.1]!; if z.2 then u.1 else u.2
variable (m : Mode)
def downS (d : Nat) (s : Sp) : Sp := m.ents[d]!.foldl (fun s e => e.ts.foldl (G.takeS a e.c) s) ((m.sums[d]!.foldl (G.expandS a) s).off G.n)
def sims : Nat → Sp → Sp
  | 0, s => s
  | d + 1, s => sims d ((G.tg m.ents[d]!).foldl Sp.on (G.downS a m d s))
def fin (bat : Bool) (s : Sp) : Bool := (List.range s.size).all fun w => !s[w]! || bat && w < G.n && 2 ≤ G.P.W[w]!.t || (G.vw w).isSome
def noW : Array V := .replicate 4 (.replicate (2 ^ 18) 0)
def clean (bat : Bool) : Bool := let al := G.alias (if bat then none else some noW); let a := fun u => (al.at u).1
  G.fin bat (G.sims a (if bat then G.bat else G.thin) 5 (G.startS a))
def mods (n : Nat) : List Mode := if 2 < n then [G.bat] else .replicate n G.thin
end Prog
def halve : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => halve k ((n + 1) / 2)
def placed (l : List (Bool × Nat)) : Bool := let p := places l; let z := l.zipIdx.map fun z => (p.1[z.2]!, z.1.2)
  z.Pairwise (fun x y => x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1) ∧ (∀ x ∈ z, x.1 + x.2 ≤ p.2.1) ∧ p.2.2 ≤ 24 ∧ halve p.2.2 p.2.1 ≤ 4
def shape (l : List Mode) : Bool := (List.range 5).all fun d => placed (l.map fun m => (d == 1 && m.fold, m.ents[d]!.length))
/-- The modes of all lists on the programs Ps. -/
def shapes (Ps : List Prog) : List (List Mode) := Ps.foldr (fun P r => (List.range 4).flatMap fun n => r.map (P.mods n ++ ·)) [[]]
def covers (Ps : List Prog) : Bool := Ps.all (fun P => P.wf && (P.clean true && P.clean false) && lg P.P.nr ≤ 16) && (shapes Ps).all shape
end SealFront
namespace LaidStrings
open ReferenceRows Ex
def tRt : Nat := 5 * 2 ^ 40
def tMs (i : Nat) : Nat := 6 * 2 ^ 40 + i
def tSh (i h : Nat) : Nat := 7 * 2 ^ 40 + (i + 1) * 2 ^ 34 + (h + 1) * 2 ^ 32
/-- A framed string of k data lanes from call s on. -/
def fr (s k t i : Nat) : List Lk := caps s (k / 17) ++ ApprovalRefRows.fill s (k / 17) (k % 17) (.ofNat ((i + 2 ^ 51 * t) % 2 ^ 56 + 2 ^ 56 * 0x9F))
variable (T : Tables)
def nw (i : Nat) : Nat := [640, 316, 156, T.NP3, 1624 + T.DL, 876][i]!
/-- The rows that ReferenceRows.rest skips. -/
def rows : List Ex := rng 40 (fun q => view (msk fun b => 48 ≤ b && b < 64) (bl (cs T q) 17) [] :: if T.g.size % 4 = 0 then [] else
    [view (msk fun b => 16 * (T.g.size % 4) ≤ b && b < 64) (bl (cs T q) (3 + T.ns / 4)) []]) ++
  (rng 2 (fun k => [ReferenceRows.wd XB (h0 T + 35) (2 + k) + w2 (30 + k)]) ++ rng 8 fun k => [ReferenceRows.wd XB (h0 T + 35) (12 + k) + w2 32 * ReferenceRows.wd XB (h0 T + 35) (12 + k)])
def gaps : List Nat := ((ReferenceRows.rows T).filter (·.1.isNone)).map (·.2)
def links : List Lk := rng 40 (fun q => fr (cs T q) (4 + T.ns / 4) 28 0 ++ rng 10 fun l => fr (cs T q + nc T + l + 1) 16 29 (l + 1)) ++
  (rng 20 (fun l => [([il (h0 T) (80 + l)], 0, 0)]) ++ (fr (h0 T + 4) 526 31 tRt ++ (fr (h0 T + 35) 228 30 (2 ^ 32) ++ (link (h0 T + 35) 220 (h0 T + 4 + 30) ++
  (rng 7 (fun i => rng 2 (fun h => fr (cl T i + h + 1) 16 31 (tSh i h)) ++ caps (cl T i + 2 + 1) 0) ++
  (rng 6 (fun i => fr (ms T (i + 1)) (4 + 2 * nw T i) 31 (tMs (i + 2)) ++ (ApprovalRefRows.copy (ms T (i + 1)) (h0 T + 35) 4 4 ++ (fr (cl T (i + 1)) 16 30 ((i + 2) * 2 ^ 32) ++
    (link (cl T (i + 1)) 0 (cl T i) ++ link (cl T (i + 1)) 8 (ms T (i + 1) + nm T i))))) ++
  rng 6 fun t => fr (cl T 6 + 4 + t) 8 12 0 ++ rng 8 fun l => [(bl (cl T 6 + 4 + t) l ++ bl (h0 T + 35) (8 + 8 * t + l), 0, 0)]))))))
def linksA (c g : Nat) : List Lk := rng 37 (fun q => fr (c + 7 * q) 49 28 0 ++ rng 4 fun l => fr (c + 7 * q + 2 + l + 1) 16 29 (l + 1)) ++
  (fr (c + 259) 526 31 tRt ++ (caps (c + 290) 0 ++ (link (c + 290) 8 (c + 259 + 30) ++ (ApprovalRefRows.copy g (c + 259) 0 14 ++
  rng 2 fun i => let s := c + 291 + 46 * i; let e := s + (44 - 32 * i)
    fr s (756 - 550 * i) 31 (tMs (i + 2)) ++ (ApprovalRefRows.copy s (c + 290) 4 4 ++ (fr (e + 1) 16 30 ((i + 2) * 2 ^ 32) ++ (link (e + 1) 0 (s - 1) ++ link (e + 1) 8 e)))))))
end LaidStrings
namespace PFile
variable (P : PFile) (fw fa : Nat) (T : Tables)
/-- Every half of a fixed row is empty or in L. -/
def covered (L : List ReferenceRows.Lk) : Bool := let A := L.toArray
  let ix := A.size.fold (fun i _ (a : Array Nat) => a.setIfInBounds (A[i].1.headD NOL) i) (.replicate (50 * P.ncall) 0)
  (List.range (2 * P.fx.size)).all fun h => let u := P.half h
    u == ([], 0) || u.1.any fun l => A[ix[l]!]?.any fun t => u.1.isPerm t.1 && t.2 == (0, u.2)
def agreeLaid (x : Nat → Nat → F) (w : Nat → F) : Bool := let a := P.vals fw x w
  ((LaidStrings.rows T).zip (LaidStrings.gaps T)).all fun z => a[P.az[z.2]!]! == z.1.ev x w
def fixedLaid (pair : Bool) : Bool := ((LaidStrings.rows T).length == (LaidStrings.gaps T).length && (LaidStrings.rows T).all (·.deg ≤ 8)) &&
  (fa == (ReferenceRows.rows T).length + 1 && P.one (fa - 1)) && if pair then
    P.ncall == T.ca + 351 && P.az.size == fa + (ApprovalRefRows.rows T.ca).length + 1 && P.one (P.az.size - 1) && P.covered (LaidStrings.links T ++ LaidStrings.linksA T.ca (ReferenceRows.h0 T + 4))
  else P.ncall == T.ca && P.az.size == fa && P.covered (LaidStrings.links T)
end PFile
/-- The tests that read no coin; the test on coins. -/
def Files.fixedCoins (fl : Files Lib) : Bool := (SealFront.covers [fl.x.pair, fl.x.full] && fl.x.pair.P.ncall ≤ 4096) && fl.x.pair.P.fixedLaid fl.fa fl.tb true && fl.x.full.P.fixedLaid fl.fa fl.tb false
def Files.agree3 (fl : Files Lib) (x : Nat → Nat → F) (w : Nat → F) : Bool :=
  fl.x.pair.P.agreeLaid fl.x.pair.fw fl.tb x (cut3 w) && fl.x.full.P.agreeLaid fl.x.full.fw fl.tb x (cut3 w)
end ByteValidator
