import Levels
/-! Runs the tests of FormatChecks on a folder that code/systems/one-proof-design/run.sh has filled. All searches here give advice only. -/
open TowerProofs ByteImages SlotProgramsModel ReferenceVerifier SliceQuantum OneProof

/-- the least x in [1, hi] with p x, for p monotone -/
def least (p : ℕ → Bool) (hi : ℕ) : ℕ := Id.run do
  let mut a := 0; let mut b := hi
  while a + 1 < b do
    let m := (a + b) / 2
    if p m then b := m else a := m
  pure b

/-- the certificate with the lowest agreement; spare is 2, or 4 under masks -/
def certify (X R nv k spare : ℕ) (q : Lv) : LvC := Id.run do
  let n := q.nco * 2 ^ q.lk; let F := 2 ^ 128
  let mut best : LvC := ⟨X, R, nv, n, k, q.t, q.gq, q.gf, 1, n, n, 0, 1, 0, []⟩
  for f in [1:10] do
    for l in [2:41] do
      let D := 2 ^ q.gf / 2 ^ f; let N := (2 ^ l).sqrt
      let th := (List.range R).map fun h => least (fun T => (F * N) ^ 3 * (R - 1 + nv) ^ (R + 3) * F ^ (R - h) ≤ T ^ (R - h) * (D ^ 3 * F ^ (R + 3))) (2 ^ q.gf)
      let room := 2 ^ q.gf - (D + spare + th.sum)
      if room = 0 then continue
      let d := (n + room - 1) / room - 1
      let a := max (k + R * d + d) (least (fun a => n * a + (N + 1) * (n * (k - 1)) < (N + 1) * a ^ 2 + n * (k - 1) ∧ n * (k - 1) < a ^ 2) n)
      if a + R * d - d < best.a0 + R * best.d - best.d then best := { best with a0 := a, d := d, D := D, N := N, th := th }
  pure best

def certifyAll (f : ReferenceVerifier.Fmt) (masked : Bool) : List LvC := Id.run do
  let mut k := f.mf * 2 ^ (f.lv.tail.map (·.fb)).sum; let mut nv := f.LN + 9; let mut out := []
  for (q, l) in f.lv.zipIdx do
    if l ≠ 0 then k := k / 2 ^ q.fb; nv := nv - q.fb
    out := out ++ [certify f.X (if l = 0 then 7 + masked.toNat else q.fb) nv k (if l = 0 ∧ masked then 4 else 2) q]
  pure out

/-- the words that later factors of a claim are padded with again -/
def repads (f : ReferenceVerifier.Fmt) : List (List ℕ × ℕ) × List (ℕ × ℕ × ℕ) := Id.run do
  let mut ui : List (List ℕ × ℕ) := []; let mut rl := []
  for g in ((f.clm.map (·.2)).eraseDups.mergeSort fun a b => Fmt.key a ≤ Fmt.key b).map MaskedSides.ks do
    let mut pre := g.take 1; let mut u := g.headD 0
    for x in g.tail.dropLast do
      pre := pre ++ [x]
      match ui.lookup pre with
      | some v => u := v
      | none => let v := f.fac.length + 2 + rl.length; ui := (pre, v) :: ui; rl := rl ++ [(v, u, x)]; u := v
  pure (ui, rl)

def masks (s : Step) (P : Prog) : Masks := Id.run do
  let f := s.fmt P; let pd := (padsM f true).toList.zipIdx
  let own := ((pd.filter (·.1.isNone)).map (·.2)).toArray
  let word := fun (a : Array ℕ) i => ((P.form.getD (a.getD i 0) []).headD (0, 0, 0)).1
  let products : Std.HashMap (ℕ × ℕ) ℕ := .ofList (pd.filterMap fun (y, i) => y.map (·, i))
  let lw := fun i => s.po + own.getD i 0
  let lp := fun i j => let a := own.getD i 0; let b := own.getD j 0; s.po + (products.get? (a, b)).getD (products.getD (b, a) 0)
  let rows : Std.HashMap ℕ ℕ := .ofList ((List.range' (P.cls.getD 0 0) (P.ns - P.cls.getD 0 0)).map fun q => (word P.sc q, q))
  let (ui, rl) := repads f
  let (ra, rb) := (word P.sa s.s0, word P.sb s.s0)
  let role : Std.HashMap ℕ ℕ := .ofList ((ra, 1) :: (rb, 2) :: (iM f ⟨lw, lp, fun _ => 0, 0, rl⟩).zipIdx.map fun (i, j) => (word P.sx (lw i), j + 3))
  let prod : Std.HashMap ℕ (ℕ × ℕ) := .ofList ((word P.sc s.s0, ra, rb) :: pd.filterMap fun (y, i) => y.map fun _ =>
    let w := word P.sx (s.po + i); let q := rows.getD w 0; (w, word P.sa q, word P.sb q))
  pure ⟨lw, lp, fun l => (ui.lookup l).getD 0, rl, fun i j => rows.getD (word P.sx (lp i j)) 0,
    fun n => role.contains n || prod.contains n, (role.getD · 0), prod.get?⟩

def hex (d : Rows.D) : String := String.join (d.l.flatMap fun w => (List.range 8).map fun i =>
  let b := w.toNat / 256 ^ i % 256; String.ofList [Nat.digitChar (b / 16), Nat.digitChar (b % 16)])
def verdict (l : List Bool) : String :=
  if l.all id then "pass" else s!"fail at {(l.zipIdx.filter (!·.1)).map (·.2)}"
def shape (l : List LvC) : String := ", ".intercalate (l.map fun c => s!"n {c.n} k {c.k} queries {c.t}")

/-- The verifier program NAME.check holds the record and the digest of the format that it verifies. -/
def load (dir name : String) : IO (Step × ByteArray) := do
  let b ← IO.FS.readBinFile s!"{dir}/{name}.pg"; let v ← IO.FS.readBinFile s!"{dir}/{name}.check"
  let c := (pg0 v).getD 15 0 + 64
  let s : Step := ⟨v.extract (c + 448) (c + 512) ++ ⟨.replicate 8 0⟩ ++ v.extract (c + 128) (c + 448), b, []⟩
  pure ({ s with lv := certifyAll (s.fmt ListProofImage.e0) (r32 s.r 16 ≠ 0) }, v.extract c (c + 32))

def line (s : Step) (P : Prog) : String :=
  if r32 s.r 16 = 0 then s!"program {verdict (s.program P)}, certificates {verdict (s.lv.map (·.ok))}, levels {verdict [s.levels P]}" else
  let m := masks s P
  s!"program {verdict (s.program P)}, certificates {verdict (s.lv.map (·.ok))}, levels {verdict [s.levelsM P]}, masks {verdict (s.masks P m)}, hiding {verdict (s.hidden P m)}"

def batch (dir : String) (r : ByteArray) : IO Batch := do
  pure ⟨r, ← IO.FS.readBinFile s!"{dir}/prog", ← IO.FS.readBinFile s!"{dir}/prog.cov", certifyAll (fmtK r) false⟩

def put (b : ByteArray) (o v : ℕ) : ByteArray := (List.range 4).foldl (fun b i => b.set! (o + i) (v / 256 ^ i).toUInt8) b

deriving instance DecidableEq for LvC
/-- the premises of levels_listed or levelsM_listed: the format has a listed shape, with the listed certificates -/
def inTable (s : Step) (P : Prog) : Bool := if r32 s.r 16 = 0 then listed (s.fmt P) = some s.lv else maskedShape.fits (s.fmt P) ∧ s.lv = maskedShape.c
def entry (f : ReferenceVerifier.Fmt) (c : List LvC) : String :=
  let lv := f.lv.map fun q => s!"⟨{q.fb}, {q.nco}, {q.lk}, {q.t}, {q.gq}, {q.gf}, {q.np}⟩"
  let c := c.map fun c => s!"⟨{c.X}, {c.R}, {c.nv}, {c.n}, {c.k}, {c.t}, {c.gq}, {c.gf}, {c.mn}, {c.md}, {c.a0}, {c.d}, {c.D}, {c.N}, {c.th}⟩"
  s!"⟨{f.X}, {f.LN}, {f.mf}, {lv},\n    [{",\n     ".intercalate c}]⟩"
/-- table DIR NAME..: prints LevelTable.lean, with the shapes of the formats whose levels pass -/
def table (dir : String) (names : List String) : IO Unit := do
  let mut plain := []; let mut masked := ""
  for n in ["small", "large"] do
    let t ← batch dir (← IO.FS.readBinFile s!"{dir}/{n}.kf"); plain := plain ++ [entry t.vk.f t.lv]
  for n in names do
    let (s, _) ← load dir n; let P := ListProofImage.e0
    if r32 s.r 16 ≠ 0 then masked := entry (s.fmt P) s.lv else if s.levels P then plain := plain ++ [entry (s.fmt P) s.lv]
  IO.print s!"import TowerProofs.ListedLevels\n/-! The shapes of the prototype's formats, with their certificates. Printed by Run.lean. -/\nnamespace OneProof\ndef shapes : List TowerProofs.Shape := [\n  {",\n  ".intercalate plain.eraseDups}]\ndef maskedShape : TowerProofs.Shape :=\n  {masked}\nend OneProof\n"

def main (a : List String) : IO Unit := do
  if let "table" :: dir :: names := a then return ← table dir names
  let dir := a.headD "."
  for n in ["small", "large"] do
    let t ← batch dir (← IO.FS.readBinFile s!"{dir}/{n}.kf")
    IO.println s!"{n}: {verdict [t.ok t.vk]}, listed {decide (listed t.vk.f = some t.lv)}; {shape t.lv}"
  for n in a.tail do
    let (s, fd) ← load dir n
    let named := hex (s.digest 1 1) = hex ⟨w64 fd 32 0, w64 fd 32 8, w64 fd 32 16, w64 fd 32 24⟩
    IO.println s!"{n}: digest {verdict [named]}, {line s (pg s.b).P}, listed {inTable s (pg s.b).P}; {shape s.lv}"
  let r ← IO.FS.readBinFile s!"{dir}/small.kf"; let t ← batch dir (put r 116 (r32 r 116 - 1))
  IO.println s!"mutant of small, one query fewer: {verdict [t.ok t.vk]}, listed {decide (listed t.vk.f = some t.lv)}"
  let (s, _) ← load dir "block"; let P := (pg s.b).P; let pad := P.sx.getD s.po 0
  let fewer := fun (s : Step) => let r := put s.r 116 (r32 s.r 116 - 1); let t := { s with r := r }; { t with lv := certifyAll (t.fmt P) true }
  for (what, s, P) in [("one query fewer", fewer s, P),
      ("a pad in an empty slot", s, { P with sa := P.sa.set! (P.ns - 1) pad }),
      ("a pad in a claim", s, { P with sx := P.sx.set! (s.fmt P).voff pad }),
      ("another constraint reads a factor of the free product", s, { P with sb := P.sb.set! (P.cls.getD 0 0) (P.sa.getD s.s0 0) }),
      ("one pad used twice", s, { P with sx := P.sx.set! (s.po + 1) pad }),
      ("a product of pads without its constraint", s, let q := (masks s P).row (klp (s.fmt P) 0 + 2 * (22 + (s.fmt P).NT)) (klp (s.fmt P) 0 + 2 * (22 + (s.fmt P).NT) + 1)
        { P with sa := P.sa.set! q 0, sb := P.sb.set! q 0, sc := P.sc.set! q 0 }),
      ("a claim on another table", s, { P with clm := P.clm.modify 0 fun c => (c.1 + 1, c.2) })] do
    IO.println s!"mutant of block, {what}: {line s P}, listed {inTable s P}"
