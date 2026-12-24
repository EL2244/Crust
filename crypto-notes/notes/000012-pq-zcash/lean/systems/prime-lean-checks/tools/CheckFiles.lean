import LinkTest.Pass
import LinkTest.Blake3Steps
/-! Runs the check thePass on a folder of circuit files. Run only.
usage: CheckFiles DIR           the check on all lines, then its parts line by line
       CheckFiles DIR tables T  the tables in the folder T, in the order of their names, against the hypothesis of whole
       CheckFiles DIR relation  only the tests of each line's relation and signer
       CheckFiles DIR signature F  the statement's verifier on the message, key and signature in the file F, a line of hex each, and on changed copies -/
open PrimeDesign PrimeDesign.CircuitLink

def nums (s : String) : List Nat := (s.splitOn " ").filterMap (·.toNat?)
def pairs : List Nat → List (Nat × Nat) | a :: b :: l => (a, b) :: pairs l | _ => []
def word (b : ByteArray) (i : Nat) : Nat := ((List.range 8).foldr (fun j (s : UInt64) => s <<< 8 ||| (b.get! (8 * i + j)).toUInt64) 0).toNat

def readMats (f : String) : IO Mats := do
  let b ← IO.FS.readBinFile f
  let mask := fun k => (List.range 256).foldr (fun i m => m <<< 64 ||| word b (256 * k + i)) 0
  pure ((Array.range (2 ^ 14)).map fun r => (mask (3 * r), mask (3 * r + 1), mask (3 * r + 2)))

structure Circ where (name : String) (line : CircuitLink.Line) (rows : Nat) (hint : Hint)

def readCirc (dir l : String) : IO Circ := do
  let p := l.splitOn "|"; let b ← IO.FS.readBinFile s!"{dir}/{p[0]!}.bin"
  let ports := ((p[5]!.splitOn ",").map nums).filterMap fun | a :: c :: s :: ids => some (Port.mk a c s ( ids.map (.ofNat 64))) | _ => none
  pure ⟨p[0]!, ⟨.ofNat 64 p[1]!.toNat!, word b, nums p[2]!, nums p[3]!, pairs (nums p[4]!), ports⟩, p[6]!.toNat!, pairs (nums p[7]!), (nums p[8]!).toArray⟩

instance (y : Tab) (r : Row) : Decidable (r.Holds y) := by unfold Row.Holds; infer_instance
instance (z : Cf) (y : Tab) (b : Nat) : Decidable (Blk z y b) := by unfold Blk; infer_instance
instance (y : Tab) (b : Nat) : Decidable (Adds y b) := by unfold Adds; infer_instance
instance (z : Cf) (y : Tab) (f : File) : Decidable (Sat z y f) :=
  decidable_of_iff (y f.one = 1 ∧ (f.rows.all fun r => r.Holds y) ∧ ∀ q < f.nb, f.one / 256 ≤ q → Blk z y (256 * q) ∧ (f.add → Adds y (256 * q))) (by simp [Sat])
instance (n : Node) (q : Nat) (u : Five) : Decidable (n.Makes q u) := by unfold Node.Makes; infer_instance
instance (z : Cf) (n : Entry) (p : Port) : Decidable (n.Hands z p) := by unfold Entry.Hands; infer_instance

/-- A table: whether it meets its rows and blocks, whether its slots hand on words, those words, and its public words. -/
def readTable (z : Cf) (lines : List (CircuitLink.Line × File)) (path : String) : IO (Bool × Bool × List (List K) × List K) := do
  let b ← IO.FS.readBinFile path; let n := word b 1
  let some (x, f) := lines.find? (·.1.id.toNat = word b 0) | throw (.userError path)
  let y : Tab := fun c => if c % 256 < 166 ∨ 166 + n ≤ c % 256 then 0 else .ofNat 64 (word b (2 + n * (c / 256) + c % 256 - 166))
  let e : Entry := ⟨⟨f, y⟩, x.id, x.ps⟩
  let upper := (List.range f.nb).all fun q => let b := 256 * q; let g := y (b + 167)
    q < f.one / 256 || !(f.add && g.getLsbD 56 && g.getLsbD 63) ||
      wAt y (b + 180) == blake3.hi (wAt y (b + 176)) (wAt y (b + 168)) (wAt y (b + 172)) (y (b + 166)) (g &&& 0xff000000ff)
  pure (decide (Sat z y f) && upper, x.ps.all fun p => decide (e.Hands z p), x.ps.map e.hand, e.pub)

def hex (s : String) : Array UInt8 :=
  let d := s.toList.toArray.map fun c => (if c.isDigit then c.toNat - 48 else c.toNat - 87).toUInt8
  (Array.range (d.size / 2)).map fun i => (16 : UInt8) * d[2 * i]! + d[2 * i + 1]!
/-- n bits from byte i on, lowest first. -/
def bits (b : Array UInt8) (i n : Nat) : BitVec n := .ofNat n ((List.range (n / 8)).foldr (fun j s => 256 * s + b[i + j]!.toNat) 0)
/-- A signature from its bytes. -/
def readSig (b : Array UInt8) : HashSigner.Sig :=
  let val := fun i => (bits b i 64, bits b (i + 8) 64, bits b (i + 16) 64); let vals := fun i n => (List.range n).map fun j => val (i + 24 * j)
  let hs := [6, 5, 5, 6, 5, 5, 6, 5, 5, 6, 5, 5]
  ⟨bits b 0 256, val 32, bits b 56 32, (List.range 26).map fun t => (val (60 + 216 * t), vals (84 + 216 * t) 8), hs.zipIdx.map fun (h, l) =>
    let i := 5676 + 1852 * l + 24 * (hs.take l).sum; ⟨bits b i 32, vals (i + 4) 77, vals (i + 1852) h⟩⟩

def main (a : List String) : IO Unit := do
  let dir := a[0]!; let out ← IO.getStdout
  let items ← (← IO.FS.lines s!"{dir}/lines.txt").toList.mapM (readCirc dir)
  let st ← IO.FS.lines s!"{dir}/starts.txt"; let id := nums st[0]!; let c := (nums st[1]!).toArray.map (BitVec.ofNat 64)
  let cv := fun i => w4 c[4 * i]! c[4 * i + 1]! c[4 * i + 2]! c[4 * i + 3]!
  let S : HashSigner.Par := ⟨cv 65, wd (id.map (.ofNat 64)) 0⟩
  let h := fun f : File => let n := f.rows.length; ((items.find? (·.rows = n)).map (·.hint)).getD ([], #[])
  let z : Cf := ⟨blake3.cmp, cv⟩
  if let [_, "signature", f] := a then
    let l := (← IO.FS.lines f).map hex; let b := l[0]! ++ l[1]! ++ l[2]!
    let vf := fun b : Array UInt8 => HashSigner.verify blake3.full S (bits b 32 256) (bits b 0 256) (readSig (b.extract 64 b.size))
    out.putStrLn s!"signature: {l[2]!.size} bytes, read back {(readSig l[2]!).str == l[2]!.toList}, accepted {vf b}"; out.flush
    let t := (List.range' 0 32 4 ++ List.range' 128 507 58).map fun i => Task.spawn fun _ => vf (b.modify i (· ^^^ (1 <<< (i % 7).toUInt8)))
    out.putStrLn s!"one bit changed in message, key or signature: {t.countP (·.get)} of {t.length} accepted"
    return
  if let [_, _, t] := a then
    let names := ((← System.FilePath.readDir t).map (·.path.toString)).qsort (· < ·); let lines := items.map fun x => (x.line, x.line.f)
    let r ← (← names.toList.mapM fun p => IO.asTask (readTable z lines p)).mapM fun x => IO.ofExcept x.get
    let below := (List.range r.length).filter fun i => r[i]!.2.2.1.all (· ∈ (r.take i).map (·.2.2.2))
    out.putStrLn s!"{r.length} tables: {r.countP (·.1)} meet their rows and blocks, {r.countP (·.2.1)} hand on words in every slot, {below.length} only those of earlier tables"
    return
  if a.length = 2 then
    for x in items do let f := x.line.f; out.putStrLn s!"{x.name}: relation {theLoad h z f == some [(f.one, 1)]}, signer {HashSigner.test h S z f}"
    return
  let narrow ← readMats s!"{dir}/narrow.mat"; let wide ← readMats s!"{dir}/wide.mat"; let M := fun add => if add then narrow else wide
  -- the steps of LinkTest/Blake3Steps.lean give the known digest of the empty message
  out.putStrLn s!"BLAKE3: {blake3.cmp (cv 65) 0 0 0 0xb00000000 == swap 0xaf1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262}"
  out.putStrLn s!"thePass on {items.length} lines: {thePass h blake3 cv S M (items.map (·.line))}"; out.flush
  let parts := fun (x : Circ) (h : File → Hint) => let f := x.line.f
    (theLoad h z f == some [(f.one, 1)], Entry.port z f x.line.id x.line.ps, HashSigner.test h S z f)
  for (x, t) in items.map fun x => (x, Task.spawn fun _ => parts x h) do out.putStrLn s!"{x.name}: relation, slots, signer {t.get}"; out.flush
