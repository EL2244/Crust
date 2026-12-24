import SignerRow.ProverTables
import SignerRow.Blake3Instances
import SignerRow.PinnedRow
/-! RunKeyProofs FILE: runs the models of verifier and signer on the key proofs of code/shared/key-proof/vectors.txt. A line holds, in hex, the two halves of a, alpha, f, the two halves of mu, omega, u and the proof. -/
open CompiledCircuits CompiledCircuits.BlakeRowVerifier TowerField Leaf TowerProofs TowerProofs.SqueezeOracle TowerProofs.SlotPrograms LedgerRules.ChainCircuits
def unhex (s : String) : ByteArray := let d := s.toList.toArray.map fun c => if c.isDigit then c.toNat - 48 else c.toNat - 87
  ⟨(Array.range (d.size / 2)).map fun i => (16 * d[2 * i]! + d[2 * i + 1]!).toUInt8⟩
def wordOf (b : ByteArray) : W4 := let x := u32 b; let g := fun i => UInt64.ofNat (x[2 * i]! + 2 ^ 32 * x[2 * i + 1]!); ⟨g 0, g 1, g 2, g 3⟩
/-- Prog.traceB on an array: the words of a run, row by row as in Prog.grow -/
def trace (P : SlotPrograms.Prog) (a0 a1 al u : W4) : Array K := let tk := hashT 1 chid 201 [a0, a1]
  let x : Array K := .ofFn (n := 348) fun i => if i < 332 then 0 else ((ByteBridge.un al tk).l.getD (i - 332) 0 ++ (ByteBridge.un a0 a1).l.getD (i - 332) 0 : BitVec (32 + 32))
  (List.range 332).foldl (fun a n => let e := Fm.ev (P.env (a.getD · 0) ((encW u).l.getD · 0)); let l := P.pcs (P.row n); a.set! n (ad2 (e (P.part 14 l)) (e (P.part 13 l)) ^^^ e ((P.part 15 l).x (wd n)))) x
/-- The signer's model gives the cap, every nonce and every message of b. With Ver, that fixes the openings too. -/
def signs (c : BlakeRowVerifier.Par) (a0 a1 al f m0 m1 nu u : W4) (b : ByteArray) : Bool := let s := c.s; let x := (encW f).l ++ (encW u).l
  let t := trace c.P a0 a1 al u; let y := fun i => t.getD i 0
  let mk := tab (nM c + 1) fun i => ol (fR (pnt 5 0 i (encW m0) (encW m1, encW nu))); let σ := fun n => (mk.getD (n / 8) []).getD (n % 8) 0
  let d := hdT c x y σ; let col := m1% 1792 fun n => let w := (colTab' c x d n).flatMap unQ; ((dg w 0, dg w 4), (dg w 8, dg w 12))
  let h := m1% 1792 fun n => (fR (pt 2 1 n (fR (pt 2 0 n (encW f) (ol (col n).1))).1 (ol (col n).2))).1
  let run := fun v y => (coW c x h v y).run fun z => (z, SQ.cell fR z); let y0 := run [] default; let p := u32 b
  let wd := fun o n => R n fun i => BitVec.ofNat 64 (p[o + 2 * i]! + 2 ^ 32 * p[o + 2 * i + 1]!)
  let (l, _, _, ok) := c.fr.foldl (fun (a : List (List K × Cell) × ℕ × ℕ × Bool) m => let (l, o, n, ok) := a; let w := wd o (2 * m.1); let last := (l.getLast?.map (·.2)).getD y0
    let z := run (l.flatMap (fun x => [x.1, []]) ++ [w, []]) last; let q := BlakeRowVerifier.stp fR p[o + 4 * m.1]! w n last.1.1
    (l ++ [(w, z)], o + 4 * m.1 + 1, n + q.length, ok && ol z.1 == ol (fR q.head!))) ([], 8, 1 + c.nc, y0.1.1.l == wd 0 4)
  let el := fun (m : List K) => R (m.length / 2) (eR.dK m)
  ok && honB c x y σ (fun i => (eR.el y0 (4 + 2 * i.1), eR.el y0 (4 + (2 * i.1 + 1)))) ((F1 c x).coOf (taN c x l) (rnd l)) (el (l.headD default).1) (l.tail.flatMap (el ·.1)) col
def main (args : List String) : IO UInt32 := do
  let c := (pinU cidH).at (fileU cidH 4); let mut bad : UInt32 := 0
  IO.println s!"format {hex cidH.bytes}"
  let one := fun (line : String) => match (line.splitOn " ").map unhex with
    | [a0, a1, al, f, m0, m1, nu, u, b] => let w := wordOf; let s := fun nu => signs c (w a0) (w a1) (w al) (w f) (w m0) (w m1) nu (w u) b
      [ver fR c (w f) (w u) b, s (w nu), ver fR c (w nu) (w u) b, s (w al)]
    | _ => []
  for t in (← IO.FS.lines args.head!).map fun l => Task.spawn fun _ => one l do
    let r := t.get
    IO.println s!"Ver accepts {r[0]!}, the signer's model gives these bytes {r[1]!}; Ver accepts on another message {r[2]!}, the model gives them on another request word {r[3]!}"
    if r ≠ [true, true, false, false] then bad := bad + 1
  return bad
