import LayoutCheckers.BaseLayoutChecker
import LayoutCheckers.GateTableChecker
/-! The test of the completeness side: wires exist, dead words are constants, every row of the dump follows from the file. -/
namespace LayoutChecks
open TowerField RowChecker CompiledCircuits
abbrev Fa := (Nat × Nat × Nat) × Nat
/-- each fact A B = C' defines one new variable from those in D -/
def tri : List Fa → Nat → Bool
  | [], _ => true
  | (f, j) :: L, D => let E := D ||| 2 ^ j
    decide (f.1 &&& D = f.1 ∧ f.2.1 &&& D = f.2.1 ∧ f.2.2 &&& E = f.2.2 ∧ D.testBit j = false ∧ f.2.2.testBit j) && tri L E
abbrev Kn := Array (Option Bool)
theorem xor_top {m : Nat} (h : m ≠ 0) : m ^^^ 2 ^ m.log2 < m :=
  Nat.lt_of_lt_of_le (Nat.lt_pow_two_of_testBit _ fun i p => by
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    rcases Nat.eq_or_lt_of_le p with e | e
    · subst e; simp [Nat.testBit_log2 h]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by omega) e))]
      simp; omega) (Nat.log2_self_le h)
def evK (k : Kn) (m : Nat) : Option Bool :=
  if h : m = 0 then some false else (k.getD m.log2 none).bind fun v => (evK k (m ^^^ 2 ^ m.log2)).map (· ^^ v)
termination_by m
decreasing_by exact xor_top h
def stepK (k : Kn) (q : Fa) : Kn := let b := evK k q.1.2.1
  match (if b = some false then b else (evK k q.1.1).bind fun a => if a then b else some false).bind fun v => (evK k (q.1.2.2 ^^^ 2 ^ q.2)).map (v ^^ ·) with
  | some v => k.setIfInBounds q.2 (some v)
  | none => k
/-- values forced by the constant words P (in the block's word numbering) -/
def prop (L : List Fa) (P : List (Nat × K)) : Kn := L.foldl stepK
  ((P.flatMap fun e => (List.range 64).map fun i => (64 * (e.1 - 122) + i, e.2.getLsbD i)).foldl (fun k e => k.setIfInBounds e.1 (some e.2)) (.replicate 22784 none))
variable (b : ByteArray) (d : Dp)
def Ms : Array (Array Nat) := (Array.range 4).map fun l => masks b d l (min (wd b d.DG[l]!) 100000)
def Fo (M : Array (Array Nat)) (l p : Nat) : Nat × Nat × Nat := if l < 4 ∧ p < 4096 then fact b d (M.getD l #[]) l p else (0, 0, 0)
def facts (M : Array (Array Nat)) (L : List (Nat × Nat)) : List Fa := L.map fun q => (Fo b d M (q.1 / 4096) (q.1 % 4096), q.2)
def isChk (sel : Bool) (l p : Nat) : Bool := let c := p / 16; (sel ∧ 224 ≤ c ∧ c < 236) ∨ c = 240 ∨ c = 241 ∨ c = 242 ∧ ¬ (l = 0 ∧ p % 16 = 7)
/-- L = (4096 l + p, variable) in order; D = the variables fixed at the start; inv, ix inverse tables -/
def gcOk (sel : Bool) (M : Array (Array Nat)) (L : List (Nat × Nat)) (D : Nat) (inv ix : Nat → Nat) : Bool := let A := L.toArray
  tri (facts b d M L) D && (List.range 2768).all (fun i => inv (wd b (d.o + i)) = i) &&
  (List.range 6400).all (fun j => D.testBit j ∨ inv j < 2768 ∧ wd b (d.o + inv j) = j) &&
  (List.range 4).all fun l => (List.range 4096).all fun p => let f := Fo b d M l p; let z := zr b d l p
    f.1 < tv l 0 ∧ f.2.1 < tv l 0 ∧ f.2.2 ^^^ (if z then 0 else tv l p) < tv l 0 ∧ (z → D.testBit (6400 + 4096 * l + p)) ∧
      (f = (0, 0, 0) ∨ isChk sel l p ∨ A[ix (4096 * l + p)]?.map (·.1) = some (4096 * l + p))
def dead (k : Kn) (u : Nat) (c : K) : Bool := (List.range 64).all fun i =>
  if 64 * u + i < 2768 then k.getD (wd b (d.o + (64 * u + i))) none = some (c.getLsbD i) else c.getLsbD i = false
def outZ (k : Kn) : Bool := (List.range 8).all fun t => (List.range 64).all fun z => evK k (om b d t z) = some false
/-! untrusted: order, variables, inverses -/
def invT (n : Nat) (l : List Nat) : Array Nat := l.zipIdx.foldl (fun a e => a.setIfInBounds e.1 e.2) (.replicate n 99999)
def d0 (inv : Array Nat) : Nat := (List.range 22784).foldl (fun D j => if (if j < 6400 then inv[j]! = 99999 else zr b d ((j - 6400) / 4096) ((j - 6400) % 4096)) then D ||| 2 ^ j else D) 0
def order (M : Array (Array Nat)) (D : Nat) : List (Nat × Nat) :=
  ((((List.range 12544).map fun x => 4096 * (x % 4) + pos (x / 224) (x / 32 % 7) (x % 32 / 4)) ++
    (List.range 16384).filter fun q => (224 ≤ q % 4096 / 16 ∨ 14 ≤ q / 16 % 16) ∧ !zr b d (q / 4096) (q % 4096)).foldl (fun s q =>
      let c := (Fo b d M (q / 4096) (q % 4096)).2.2; if c = 0 then s else let j := (c ^^^ (c &&& s.2)).log2; (s.1.push (q, j), s.2 ||| 2 ^ j)) (#[], D)).1.toList

/-! Rows. -/
def sb (f : Nat → Lc) (l : Lc) : Lc := l.flatMap fun e => scale e.2 (f e.1)
def sbR (f : Nat → Lc) (r : Row) : Row := ⟨r.ps.map fun p => (sb f p.1, sb f p.2), sb f r.c⟩
def tbl (l : List Row) : Array Row := (⟨[], []⟩ :: l.flatMap parts).toArray
/-- substitution to a given depth; A.size is enough unless the definitions in A are cyclic -/
def rsv (A : Array (Option Lc)) : Nat → Nat → Lc
  | 0, x => var x
  | n + 1, x => match A.getD x none with
    | none => var x
    | some l => sb (rsv A n) l
/-- the loader's eliminations, replayed: (u, 1/c, equation) -/
def replay (has : Row → Bool) (T : List (Nat × K × Lc)) (A : Array (Option Lc)) : Array (Option Lc) := T.foldl (fun A t =>
  if has ⟨[], t.2.2⟩ then A.setIfInBounds t.1 (some (norm (scale (kT t.2.1) (norm (sb (rsv A A.size) t.2.2)) ++ var t.1))) else A) A
def selR (has : Row → Bool) (n : Nat) (q : Nat × K) : List Row := if q.1 < n ∧ has ⟨[], var (256 * q.1 + 167) ++ [(168, kT q.2)]⟩ then
  ((List.range 12).filter fun u => q.2.getLsbD (57 + u / 2)).map fun u => ⟨[], var (256 * q.1 + (180 + u % 4)) ++ var (256 * q.1 + inW u)⟩ else []
/-- hints: S = word of a cell (2^40 + 64 I + u for wire word u of I), H = modes (be over words), P = patterns with a step count, pa, pb = patterns of a block -/
structure HC where
  S : Nat → Nat
  H : Nat → HB
  T : List (Nat × K × Lc)
  LS : List (Nat × K)
  P : Array (List (Nat × K) × Nat)
  (pa pb : Nat → Nat)
variable (h : HC) (Cn : Nat)
def muxR (I : Nat) : List Row := let g := h.H I; let z := fun j => var (256 * I + j)
  if g.m < 2 ∨ g.dl = 0#64 then [] else (List.range 12).flatMap fun p => ((List.range 12).filter fun q => p % 4 = q % 4 ∧ g.l0.getLsbD (57 + p / 2) ∧ (g.l0 ^^^ g.dl).getLsbD (57 + q / 2)).map fun q =>
    ⟨[(kl g.be, z (inW p) ++ z (inW q))], z (inW p) ++ z (180 + p % 4)⟩
def oF (I t : Nat) : Lc := let g := h.H I
  if g.m = 0 then [] else if t < 4 then var (256 * I + (184 + t)) else if g.m ≠ 1 ∧ g.l0.getLsbD 63 then var (256 * I + (176 + t)) else []
def tau (x : Nat) : Lc := if x < 2 ^ 40 then var (h.S x) else oF h ((x - 2 ^ 40) / 8) ((x - 2 ^ 40) % 8)
def okL (n : Nat) (l : Lc) : Bool := l.all fun e => if e.1 < 2 ^ 40 then h.S e.1 < 2 ^ 40 else e.1 < 2 ^ 40 + 8 * n
def mp (l : Lc) : Lc := sb (fun x => var (h.S x)) l
def blkC (sel : Bool) (has : Row → Bool) (R : Nat → Kn × Bool) (W0 : Nat → Lc) (I : Nat) : Bool :=
  let g := h.H I; let W := fun u => mp h (W0 u); let eq := fun a b => has ⟨[], a ++ b⟩; let be := kl g.be
  let rd := fun a n => (List.range' a n).all fun j => eq (var (256 * I + j)) (W (vwd (j - 122)))
  let pt := fun i => (h.P.getD i ([], 0)).1.all fun e => decide (166 ≤ e.1 ∧ e.1 < 180) && eq (W (vwd (e.1 - 122))) [(168, kT e.2)]
  pt (h.pa I) && pt (h.pb I) && (List.range 44).all (fun u => let k := (R (if u < 43 then h.pa I else h.pb I)).1; match W0 u with
    | [] => dead b d k u 0#64
    | [e] => if e.1 = 1024 * Cn then dead b d k u e.2.c0 else e.2 = one ∧ h.S e.1 = 2 ^ 40 + 64 * I + u
    | _ => false) &&
  (if g.ad then decide (I < d.NB) && rd 188 5 else (List.range' 58 5).all fun u => eq (W u) []) &&
  if g.m = 0 then eq (W 57) [] && (R (h.pa I)).2 else decide (I < d.NB) && rd 166 1 && rd 168 12 &&
    if g.m = 1 then sel && rd 167 1 && rd 180 4 else
      eq (var (256 * I + 167)) ((168, kT g.l0) :: scale (kT g.dl) be) && eq (W 57) [(168, kT (g.l0 &&& msk))] && g.dl &&& msk = 0#64 && g.al ≠ 0#64 && g.bt ≠ 0#64 &&
      has ⟨[(scale (kT g.al) be, scale (kT g.bt) (be ++ var 168) ++ if g.f then var 168 else [])], if g.f then scale (kT g.al) be else []⟩ &&
      g.l0.getLsbD 56 && (!sel || (List.range 4).all fun t => eq (W (64 + t)) [])
def baseR (c : ByteArray) (id : Nat) : List Row := let F := rowsG (glueC c); let R := tbl F; let i := index R
  ⟨[], var 173 ++ [(168, kT (.ofNat 64 id))]⟩ :: ⟨[], var 174⟩ :: ⟨[], var 175⟩ :: (h.LS.flatMap (selR (hasR R i) d.NB) ++ F)
def sigma (B : List Row) : Array Lc := let R := tbl B; let i := index R; let A := replay (hasR R i) h.T (.replicate (256 * d.NB) none)
  (Array.range (256 * d.NB)).map fun x => norm (rsv A A.size x)
def rowsOk (c : ByteArray) (sel : Bool) (id : Nat) (R : Nat → Kn × Bool) : List Bool :=
  let n := 2 ^ d.NI; let B := baseR d h c id; let s := sigma d h B; let σ := fun x => s.getD x (var x)
  let R1 := tbl (B.map (sbR σ)); let i1 := index R1; let R2 := tbl (((List.range n).flatMap (muxR h)).map (sbR σ)); let i2 := index R2
  let A := bkt n (· % 65536) d.RF; let C := bkt n (·.1 % 65536) d.CN; let Q := buckets d.kb (132 * n) d.rows
  [h.S (1024 * Cn) = 168 ∧ wd c 2 = wd c 1 + d.NB, d.RF.all (fun x => x / 65536 % 256 < 44 ∨ h.S (1024 * (x >>> 24 % 65536) + x >>> 40) < 2 ^ 40),
   (List.range 4).all (fun i => (G d 3 i 0).all (h.S ·.1 < 2 ^ 40) && hasR R1 i1 (sbR σ ⟨[], mp h (G d 3 i 0) ++ var (169 + i)⟩)),
   (List.range n).all (fun I => blkC b d h Cn sel (fun r => hasR R1 i1 (sbR σ r)) R (Wl (dI d A C I) Cn I) I),
   (List.range n).all fun I => (instF (fun k sl I => (Q.getD (key d.kb k sl I) []).flatMap (atF d.kb k sl I)) I).all fun r =>
     r.ps.all (fun p => okL h n p.1 && okL h n p.2) && okL h n r.c && (parts (sbR σ (sbR (tau h) r))).all fun s => R1[i1.find s]? = some s ∨ R2[i2.find s]? = some s]
def cpL (c : ByteArray) (sel : Bool) (id : Nat) : List Bool :=
  let d := parse b; let M := Ms b d; let inv := invT 6400 ((List.range 2768).map fun i => wd b (d.o + i)); let D := d0 b d inv; let L := order b d M D
  let ix := invT 16384 (L.map (·.1)); let F := facts b d M L; let R := h.P.map fun p => let k := prop (F.take p.2) p.1; (k, outZ b d k)
  gcOk b d sel M L D (inv.getD · 0) (ix.getD · 0) :: rowsOk b d h Cn c sel id (R.getD · (#[], false))
def cpOk (c : ByteArray) (sel : Bool) (id : Nat) : Bool := (cpL b h Cn c sel id).all (·)
end LayoutChecks
