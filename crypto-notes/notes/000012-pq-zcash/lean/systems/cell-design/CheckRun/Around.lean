import CheckRun.Gadget
import KernelRun.Copies
/-! Splits an exported circuit into copies of the signature check and the rows around them, for the runs in the kernel. -/
namespace CircuitFile
open TowerField RowChecker Leaf
def put (b : ByteArray) (n : Nat) : ByteArray := (List.range 8).foldl (fun b i => b.push (n >>> (8 * i)).toUInt8) b
def putAll {α} (f : ByteArray → α → ByteArray) (b : ByteArray) (l : List α) := l.foldl f (put b l.length)
def putLc := putAll fun b (e : Nat × T) => [e.1, e.2.c0.toNat, e.2.c1.toNat, e.2.c2.toNat].foldl put b
def File.bytes (f : File) : ByteArray :=
  let b := putAll put ([f.o, f.zb, f.cap].foldl put .empty) f.params.toList
  let b := putAll putLc (putAll (fun b r => [r.1, r.2.1, r.2.2].foldl putLc b) b f.g.mul) f.g.lin
  let b := putAll (fun b r => putLc (r.1.foldl (fun b p => putLc (putLc b p.1) p.2) b) r.2) b f.g.dot
  [f.order, f.fresh, f.marks].foldl (fun b a => putAll put b a.toList) b
/-- The rows of g whose place in raw g passes p. -/
def select (g : Glue) (p : Nat → Bool) : Glue := let pick {α} (l : List α) (k : Nat) : List α := (l.zipIdx.filter fun x => p (k + x.2)).map (·.1)
  ⟨pick g.mul 1, pick g.lin (1 + g.mul.length + g.dot.length), pick g.dot (1 + g.mul.length)⟩
/-- Runs a checker with rows in the place of the signature check that show where its copies lie: each run misses those of the next copy, which are then added.
The result keeps the rows that the checker reads. Its order holds the sizes of the check and the keys of the copies, in each of which all rows of Γ must be rows of f. -/
unsafe def around (f : File) (Γ : Cell.Gd) (run : Cell.Gd → Array Row → (Row → Nat) → Except String Leaf.St) : IO File := do
  let R := tableK f.g; let m := index R; let shown := [2 ^ 24, 256, 444, 1, 2, 3, 4, 5, 6, 7, 8]
  let probe := { Γ with rows := shown.zipIdx.map fun (c, k) => ⟨[], [(c, ⟨1, 1, .ofNat 64 (k + 1)⟩)]⟩ }
  let mut more : Array Row := #[]; let mut keys := []
  repeat
    let missed ← IO.mkRef #[]; let m' := more.zipIdx.foldl (fun m (r, i) => m.insert r (R.size + i)) m
    match run probe (R ++ more) fun r => (m'[r]?).getD (unsafeBaseIO (do missed.modify (·.push r); pure (2 ^ 40))) with
    | .error e =>
      let l ← missed.get; if l.size ≠ 11 then throw (.userError e)
      let c := fun (k : Nat) => (l.findSome? fun r => r.c.head?.bind fun e => if e.2.c2.toNat = k + 1 then some e.1 else none).getD 0
      more := more ++ l; keys := keys ++ [f.fresh.idxOf (c 0) :: c 1 / 256 :: c 2 / 256 :: (List.range' 3 8).map c]
    | .ok s =>
      let a : KernelRun.Circuit := ⟨⟨f.o, f.zb, f.cap, f.g, f.fresh, fun _ => 0, fun _ => (0, 0, 0), 0, 0, 0⟩, keys, Γ⟩
      if !keys.all fun key => Γ.rows.all fun r => m.contains (normR (Cell.ren (a.column key) r)) then throw (.userError "a row of a copy is missing")
      let owner := ((raw f.g).zipIdx.flatMap fun (r, i) => (split r).map fun _ => i).toArray
      let read := owner.zipIdx.foldl (fun a (i, j) => if s.used[j]! then a.set! i true else a) (Array.replicate (raw f.g).length false)
      return { f with g := select f.g (read[·]!), order := ([Γ.nh, Γ.na, Γ.nw] ++ keys.flatten).toArray }
  throw (.userError "")
end CircuitFile
