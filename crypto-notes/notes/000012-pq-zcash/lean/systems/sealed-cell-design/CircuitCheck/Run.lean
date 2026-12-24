import CircuitCheck.Soundness
import CheckRun.Shapes
/-! Runs the checkers on circuits exported by the crate `check`. Arguments: the file of the signature check, then the circuits. -/
open TowerField RowChecker Leaf CircuitFile Recursion SealedCell.Check

/-- slots: least rank, exact rank plus one, Bind, format, the lengths of the shape and of the ids, and these -/
def slots (p : Array Nat) : Nat → Nat → List SealedCell.Check.Slot × Nat
  | 0, a => ([], a)
  | n+1, a => let b := a + 9 + p[a + 7]!; let c := b + p[a + 8]!; let (l, e) := slots p n c
    (⟨(p.extract b c).toList, p[a]!, if p[a + 1]! = 0 then none else some (p[a + 1]! - 1), p[a + 2]! == 1, format (p.extract (a + 3) (a + 7)), shape (p.extract (a + 9) b)⟩ :: l, e)

/-- words of a key, the context, the text, the column of the constant word, and for each check the columns of the key, the message and the context -/
def shown (alg : Nat) (p : Array Nat) : Shown := let n := p[0]!; let at' j := 7 + j * (n + 5)
  ⟨(alg :: (p.extract 2 6).toList).map (.ofNat 64), .ofNat 64 p[1]!, p[6]!, fun j => (p.extract (at' j) (at' j + n)).toList,
    fun j => ⟨p[at' j + n]!, p[at' j + n + 1]!, p[at' j + n + 2]!, p[at' j + n + 3]!⟩, fun j => p[at' j + n + 4]!⟩

def checkFile (Γ : Cell.Gd) (f : File) : Except String String := do
  let p := f.params; let R := tableB f.g; let m := index R; let find := finder m
  let nf := p[29]!; let (sl, rest) := slots p p[34 + nf]! (35 + nf)
  let e : Entry := ⟨p[3]!, p[4]!, p[5]!, sl, p[6]!, p[9]! == 1, p[8]! == 1, p[7]! == 1, format (p.extract (30 + nf) (34 + nf)), (p.extract 30 (30 + nf)).toList.map (.ofNat 64)⟩
  let parts := ((List.range e.kids).map fun i => let s := e.slot i; 2 + s.format.elim 0 (fun d => 1 + min d.n2 1) + s.shape.region.isSome.toNat).sum
  let P := par 0 p[10]! p[11]! p[3]! (p.extract 14 29)
  -- the last marks: the fold's parts, the end, and the closing of each copy
  let words := 10 + e.acc; let last := f.marks[f.marks.size - 2]!
  let i : Input := ⟨f.o, p[12]!, f.cap, f.g, f.fresh, find, f.mark,
    p[13]!, f.marks.size / 3 - 1 - 2 * (parts + if e.copies > 1 then e.copies else 0), last - ((words + 7) / 8 + (words - 1) / 128)⟩
  let tower k := (·.2) <$> checkTower P Γ e i R k
  let s ← match p[0]! with
    | 0 => (·.2) <$> checkP P Γ e i R
    | 1 => (·.2) <$> checkAu0 P Γ e i R
    | 2 => (·.2) <$> checkAu P Γ e i R
    | 3 => (·.2) <$> checkArr P e i R
    | 4 => (·.2) <$> checkJ P Γ e i R
    | 5 => tower (.first false)
    | 6 => tower (.first true)
    | 7 => tower .zip
    | 8 => tower (.canon p[1]! p[2]!)
    | 9 => tower .pass
    | _ => if p[2]! = 1 then (·.2) <$> checkFlat P Γ e i R true p[1]! 4 else (·.2) <$> checkRegion P Γ e i R (shown P.alg (p.extract rest)) p[1]!
  pure s!"{f.rows} constraints, {covered f.g R find s.used}"

def main : List String → IO Unit
  | sig :: l => do let Γ := gadget (← load file sig); l.forM fun path => do report path (checkFile Γ (← load file path))
  | [] => pure ()
