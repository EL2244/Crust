import LayoutCheckers.JoinedLayoutChecker
import LayoutCheckers.CompletenessChecker
import LayoutCheckers.FileWitness
/-! Runs the checkers on the files that the prototypes write. Everything here computes hints, which the theorems do not trust.

    runcheckers one-tree SHAPE CIRCUIT DUMP DEFS DIGEST      admitA, zeroOk, and cpOk for the converse
    runcheckers dials SHAPE CIRCUIT DUMP DEFS DIGEST         admitB
    runcheckers three-trees SHAPE CIRCUIT DUMP DEFS DIGEST   admitC for the file itself
    runcheckers product SHAPE CIRCUIT DUMP DEFS DIGEST A B   admitC for each of the two files
    runcheckers loads CIRCUIT EXPANDED                       loads
    runcheckers digest KIND SHAPE CIRCUIT DUMP OUT           writes the format digest of an altered dump -/
namespace LayoutChecks.Run
open TowerField RowChecker CompiledCircuits
abbrev Form := List (Nat × K)
def kmulU (a b : K) : K := (kU ⟨a⟩ ⟨b⟩).toBitVec
def kinv (a : K) : K := (invU ⟨a⟩).toBitVec
def unk (l : Lc) : Form := (norm l).map fun e => (e.1, e.2.c0)
def coef (l : Lc) (x : Nat) : K := ((l.lookup x).map T.c0).getD 0
def vars (r : Row) : List Nat := (r.ps.flatMap (fun p => p.1 ++ p.2) ++ r.c).map (·.1)

/-- the words that a row of the file reads, and the first `pub` words after the constant 1 -/
def named (c : ByteArray) (nb pub : Nat) : Array Bool :=
  ((rowsG (glueC c)).flatMap vars ++ List.range' 168 pub).foldl (·.setIfInBounds · true) (.replicate (256 * nb) false)
def real (N : Array Bool) (I : Nat) : Bool := [167, 184, 185, 186, 187].any fun j => N.getD (256 * I + j) false
def adder (N : Array Bool) (I : Nat) : Bool := [190, 191, 192].any fun j => N.getD (256 * I + j) false

/-- the loader's forms: a line for each word, a negative number for a word with no slot -/
def readDefs (p : String) (nb : Nat) : IO (List Nat × Array (List (Int × K))) := do
  let L := (← IO.FS.lines p).toList
  let mut A := Array.replicate (256 * nb) []
  for s in L.tail do
    let v := (s.splitOn " ").toArray.map String.toInt!
    let u := v[0]!.toNat
    A := A.setIfInBounds (256 * (u / 128) + u % 128 + 122)
      ((List.range (v.size / 2)).map fun i => (v[2 * i + 1]!, .ofNat 64 v[2 * i + 2]!.toNat))
  pure ((L.head!.splitOn " ").map String.toNat!, A)

/-- D: the loader's form for a named word or a spare word that the call does not read, with the symbol of a fused output read as that output; the layout's word otherwise -/
def forms (nb : Nat) (N : Array Bool) (A : Array (List (Int × K))) (W : Nat → Nat → Lc) (o : Nat → Nat → Nat) : Array Form := Id.run do
  let mut sym : Std.HashMap Int Nat := {}
  for I in [0:nb] do
    for t in [0:4] do
      if N[256 * I + 184 + t]! then
        if let [(k, _)] := A[256 * I + 184 + t]! then
          if k < 0 then sym := sym.insert k (o I t)
  return (Array.range (256 * nb)).map fun x => let I := x / 256; let j := x % 256
    if N[x]! ∨ 180 ≤ j ∧ j < 184 ∧ W I (j - 116) = [] then A[x]!.filterMap fun e => if e.1 < 0 then sym[e.1]?.map (·, e.2) else some (e.1.toNat, e.2)
    else if 184 ≤ j ∧ j < 188 then [(o I (j - 184), 1)]
    else if 166 ≤ j ∧ j < 193 ∧ (j ≠ 167 ∨ real N I) then unk (W I (vwd (j - 122))) else []

/-- rows (a u + a0)(b u + b0) = 0 in one variable u, possibly written with the first factor on both sides: (v0, v1, a, b, written so) -/
def twoValued (o : Nat) (R : List Row) : Std.HashMap Nat (K × K × K × K × Bool) := R.foldl (fun m r =>
  match r.ps, ((vars r).filter (· ≠ o)).eraseDups with
  | [(a, b)], [u] => let f := r.c = a; let b := if f then norm (b ++ var o) else b
    if (f ∨ r.c = []) ∧ coef a u ≠ 0 ∧ coef b u ≠ 0 then
      m.insertIfNew u (kmulU (coef a o) (kinv (coef a u)), kmulU (coef b o) (kinv (coef b u)), coef a u, coef b u, f) else m
  | _, _ => m) {}
def off (ad : Bool) (m : Nat) : HB := ⟨m, ad, false, 0, 0, 1, 1, []⟩
/-- flags that are a constant, or a function of one two-valued slot -/
def flags (o : Nat) (tw : Std.HashMap Nat (K × K × K × K × Bool)) (ad : Bool) (lf : Form) : HB := let c := (lf.lookup o).getD 0
  match lf.filter (·.1 ≠ o) with
  | [(u, y)] => match tw[u]? with
    | some (v0, v1, a, b, f) => let s := v0 ^^^ v1
      ⟨2, ad, f, c ^^^ kmulU y v0, kmulU y s, kmulU a s, kmulU b s, [(u, kinv s), (o, kmulU v0 (kinv s))]⟩
    | none => off ad 2
  | _ => { off ad 2 with l0 := c }

def digest (p : String) : IO (List K) := do let b ← IO.FS.readBinFile p; pure ((List.range 4).map fun i => .ofNat 64 (wd b i))
def numbers (s : String) : List Nat := ((s.replace ":" ",").splitOn ",").map String.toNat!
/-- a verdict; for a refusal, also how many tests of each kind fail, and the first of them -/
def report (name : String) (x : Bool) (why : Unit → List (String × List Bool) := fun _ => []) : IO Unit :=
  IO.println (s!"{name} {x}" ++ if x then "" else String.join ((why ()).map fun e =>
    if e.2.all (·) then "" else s!", {e.1} {e.2.count false} from {e.2.idxOf false}"))

/-- eliminations that solve all linear rows, at words with no slot where there is a choice -/
def eliminations (n : Nat) (slot : Array Bool) (R : Array Row) : List (Nat × K × Lc) := Id.run do
  let mut A : Array (Option Lc) := .replicate n none
  let mut T := #[]
  for r in R do
    if r.ps.isEmpty then
      let l := norm (sb (rsv A A.size) r.c); let v := l.filter (·.1 ≠ 168)
      if let some e := (v.find? (!slot.getD ·.1 false)).orElse fun _ => v.getLast? then
        let i := kinv e.2.c0
        A := A.setIfInBounds e.1 (some (norm (scale (kT i) l ++ var e.1))); T := T.push (e.1, i, r.c)
  return T.toList

def converse (c b : ByteArray) (Cn : Nat) (sel : Bool) (id : Nat) (A : Array (List (Int × K))) (H : Array HB) (W : Nat → Nat → Lc) : List Bool := Id.run do
  let d := parse b; let n := 2 ^ d.NI; let o := 1024 * Cn
  let mut S := Array.replicate (o + 1) 168
  for x in [0:A.size] do
    if let [(k, y)] := A[A.size - 1 - x]! then
      if 0 ≤ k ∧ k < o ∧ y = 1 then S := S.set! k.toNat (A.size - 1 - x)
  for x in d.RF do
    if x / 65536 % 256 < 44 then S := S.set! (1024 * (x >>> 24 % 65536) + x >>> 40) (2 ^ 40 + 64 * (x % 65536) + x / 65536 % 256)
  let slot := S.foldl (·.setIfInBounds · true) (Array.replicate A.size false)
  let F := tbl (rowsG (glueC c))
  let LS := F.toList.filterMap fun r => match r.ps, r.c with
    | [], [(168, k), (x, y)] => if x % 256 = 167 ∧ y = one then some (x / 256, k.c0) else none
    | _, _ => none
  let mut P : Array (List (Nat × K) × Nat) := #[([], 0)]
  let mut seen : Std.HashMap (List (Nat × Nat)) Nat := {}
  let mut pa := #[]
  let mut G := #[]
  for I in [0:n] do
    let w := (Array.range 72).map (W I); let g := H.getD I (off false 0)
    let idle := (List.range 58).all (w[·]! = [])
    let g := if g.m = 0 ∧ !idle then flags o {} false (unk w[57]!) else g
    G := G.push { g with ad := (List.range' 58 5).any (w[·]! ≠ []), be := g.be.map fun e => (S[e.1]!, e.2) }
    if idle ∨ (List.range 44).any fun u => w[u]!.all (·.1 = o) then
      let p := (List.range' 166 14).filterMap fun j => let l := w[vwd (j - 122)]!
        if l.all (·.1 = o) then some (j, (coef l o).toNat) else none
      if !seen.contains p then seen := seen.insert p P.size; P := P.push (p.map fun e => (e.1, .ofNat 64 e.2), 16384)
      pa := pa.push seen[p]!
    else pa := pa.push 0
  let h : HC := ⟨(S.getD · 168), (G.getD · (off false 0)), [], LS, P, (pa.getD · 0), (pa.getD · 0)⟩
  let h := { h with T := eliminations A.size slot (tbl (baseR d h c id)) }
  return cpL b h Cn c sel id

def oneTree (s : List Nat) (c b : ByteArray) (defs : String) (cid : List K) : IO Unit := do
  let d := parse b; let Cn := cnOf s; let o := 1024 * Cn
  let (hd, A) ← readDefs defs d.NB; let sel := hd[1]! = 1
  let n := 2 ^ d.NI; let A1 := bkt n (· % 65536) d.RF; let A2 := bkt n (·.1 % 65536) d.CN; let W := fun I => Wl (dI d A1 A2 I) Cn I
  let N := named c d.NB 8; let D := forms d.NB N A W OV
  let R := tabF d; let has := hasR R (index R); let tw := twoValued o R.toList
  let H := (Array.range d.NB).map fun I => let ad := adder N I
    let g := flags o tw ad D[256 * I + 167]!
    if !real N I then off ad 0 else if blkOk Cn (D.getD · []) (fun _ => g) sel has (W I) I then g else off ad 1
  let D := (D.getD · []); let G := (H.getD · default)
  report "admitA" (admitA cid s c b sel D G) fun _ => [("digest", [cidOf (hdA s c) 0 c b = cid]), ("form", [wf d Cn sel, gwf b d sel]), ("gates", [gateOk b d sel]),
    ("constraint", (rowsG (glueC c)).map fun r => has (subR D r)), ("block", (List.range d.NB).map fun I => blkOk Cn D G sel has (W I) I)]
  report "zeroOk" (zeroOk D b)
  let l := converse c b Cn sel s[7]! A H W
  report "cpOk" (l.all (·)) fun _ => [("part", l)]

/-- hints for the layouts with gates and bits, on the words and blocks of the loaded file -/
structure Hints where
  D : Array Form
  H : Array HB
  f : Std.HashMap Nat Nat
  vs : Array (List (Nat × K × K))
  Q : Array (List Nat)
def hints (c b : ByteArray) (Cn pub : Nat) (A : Array (List (Int × K))) : Hints := Id.run do
  let B := parseB b; let d := B.d; let o := 1024 * Cn; let M := 2147483648
  let f : Std.HashMap Nat Nat := .ofList (B.BT.zipIdx.map fun q => (q.1[3]!, q.2)); let ib := f.contains
  let A1 := bkt d.NB (· % 65536) d.RF; let A2 := bkt d.NB (·.1 % 65536) d.CN; let A3 := bkt d.NB (·[0]!) B.RB
  let W := fun I => WB { B with d := dI d A1 A2 I, RB := A3.getD I [] } Cn I
  let N := named c d.NB pub; let D := forms d.NB N A W OB
  let R : Array Row := tabB b B Cn ib; let has := hasB o ib (inK R (index R))
  let rw := fun i => R.getD i ⟨[], []⟩
  let G := buckets d.kb (132 * 2 ^ d.NI) d.rows
  let tw := twoValued o ((List.range (2 ^ d.NI)).flatMap fun I =>
    (instB b B (fun k sl I => (G.getD (key d.kb k sl I) []).flatMap (atF d.kb k sl I)) I).flatMap parts)
  let vs := fun (r : Row) => ((r.c.flatMap fun e => [e.1 / M, e.1 % M]).filter (· ≠ o)).eraseDups
  let mut rows : Std.HashMap Nat (List Nat) := {}
  for i in [0:R.size] do
    for v in vs (rw i) do
      if ib v ∨ tw.contains v then rows := rows.insert v (i :: rows.getD v [])
  let mut out : Hints := ⟨D, #[], f, #[], #[]⟩
  for I in [0:d.NB] do
    let ad := adder N I
    have m : Nat := if !real N I then 0 else if blkB (D.getD · []) (fun _ => off ad 1) B.sel has (W I) I fun _ => false then 1 else 2
    let mut V : List Nat := if m < 2 then [] else (D[256 * I + 167]!.filter fun e => e.1 != o && (!ib e.1 || e.2.toNat / 2 ^ 57 != 0)).map (·.1)
    for _ in [0:16] do  -- a bit that is a product of bits brings its factors
      for v in V do
        if let some i := (rows.getD v []).find? fun i => let p := (rw i).c
            (vs (rw i)).all ib ∧ p.any (·.1 / M ≠ o) ∧ p.all fun e => e.1 / M = o ∨ (e.1 / M ≠ v ∧ e.1 % M ≠ v) then
          V := (V ++ vs (rw i)).eraseDups
    out := { out with H := out.H.push (off ad m), Q := out.Q.push (V.flatMap (rows.getD · [])).eraseDups,
                      vs := out.vs.push (V.map fun v => match tw[v]? with | some t => if ib v then (v, 0, 1) else (v, t.1, t.2.1) | none => (v, 0, 1)) }
  return out
/-- the same hints, read through a renaming of words and blocks -/
def Hints.along (h : Hints) (word : Nat → Form) (pi : Nat → Nat) : Hint :=
  ⟨word, fun I => h.H.getD (pi I) default, pi, (h.f.getD · 0), fun I => h.vs.getD (pi I) [], fun _ I => h.Q.getD (pi I) []⟩

def whyB (b c : ByteArray) (s : List Nat) (nx : Nat) (h : Hint) (_ : Unit) : List (String × List Bool) :=
  let B := parseB b; let d := B.d; let Cn := cnOf s; let ib := isBit B.BT.toArray h.f; let R := tabB b B Cn ib; let has := hasB (1024 * Cn) ib (inK R (index R))
  let A1 := bkt d.NB (· % 65536) d.RF; let A2 := bkt d.NB (·.1 % 65536) d.CN; let A3 := bkt d.NB (·[0]!) B.RB
  [("form", [wfB B Cn (if 4 * s[4]! ≤ 2 * Cn + 2 then 2 else 4) nx, gwf b d B.sel]), ("gates", [gateOk b d B.sel]),
   ("constraint", (rowsG (glueC c)).map fun r => has (subR h.D r)),
   ("block", (List.range (wd c 2 - wd c 1)).map fun I => let J := h.pi I; let W := WB { B with d := dI d A1 A2 J, RB := A3.getD J [] } Cn J
      let D := fun y => h.D (y + 256 * I - 256 * J)
      blkB D (fun y => h.H (y + I - J)) B.sel has W J fun _ => muxB Cn ib D B.sel has W J (h.vs I) ((h.Q R I).map fun k => (R.getD k ⟨[], []⟩).c))]

def run : List String → IO Unit
  | ["loads", c, x] => do
    let X := CompiledCircuits.parse (← IO.FS.readBinFile x)
    report "loads" (loads (← IO.FS.readBinFile c) X (2 ^ X.NI))
  | ["digest", kind, shape, c, b, out] => do
    let s := numbers shape; let c ← IO.FS.readBinFile c; let b ← IO.FS.readBinFile b
    let d := if kind = "one-tree" then cidOf (hdA s c) 0 c b else if kind = "dials" then cidOf (hdB s c) (s.getD 18 0) c b else cidC (hdC s c) s[29]! c b
    IO.FS.writeBinFile out ⟨(d.flatMap fun x => (List.range 8).map fun i => (x.toNat >>> (8 * i)).toUInt8).toArray⟩
  | kind :: shape :: c :: b :: defs :: cid :: rest => do
    let s := numbers shape; let c ← IO.FS.readBinFile c; let b ← IO.FS.readBinFile b; let cid ← digest cid
    if kind = "one-tree" then return ← oneTree s c b defs cid
    let h := hints c b (cnOf s) (if kind = "product" then 12 else 8) (← readDefs defs (wd b 0)).2
    let D := (h.D.getD · [])
    if kind = "dials" then
      report "admitB" (admitB cid s c b D (h.H.getD · default) (h.f.getD · 0) (h.vs.getD · []) fun _ => (h.Q.getD · [])) (whyB b c s 4 (h.along D id))
    else if kind = "three-trees" then report "admitC" (admitC cid s c b c s[7]! 0 (h.along D id)) (whyB b c s 4 (h.along D id))
    else
      let x ← IO.FS.readBinFile rest[0]!; let y ← IO.FS.readBinFile rest[1]!
      let px := fun I => if I < wd x 5 then I else wd y 5 + I; let py := fun I => if I < wd y 5 then wd x 5 + I else wd x 2 + I
      let name := fun (z : ByteArray) => [(1024 * cnOf s, BitVec.ofNat 64 (wd z 0))]
      let hx := h.along (fun w =>
        if w = 173 then name x else if 176 ≤ w ∧ w < 180 then D (256 * wd x 5 + w - 7) else D (256 * px (w / 256) + w % 256)) px
      let hy := h.along (fun w =>
        if w = 173 then name y else if w = 168 then D w else if 168 < w ∧ w < 173 then D (w + 7) else D (256 * py (w / 256) + w % 256)) py
      report "admitC, first file" (admitC cid s c b x (wd x 0) 0 hx) (whyB b x s 8 hx)
      report "admitC, second file" (admitC cid s c b y (wd y 0) 4 hy) (whyB b y s 8 hy)
  | _ => IO.println "see the head of RunCheckers.lean"
end LayoutChecks.Run
def main (a : List String) : IO Unit := LayoutChecks.Run.run a
