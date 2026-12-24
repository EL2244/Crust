import WordProgramProof.WordPrograms
import WordProgramProof.LedgerInterfaceWords
/-! The checker of the row's word program: both 32-bit lanes of a word run BLAKE3's compression, one adder row a sum. Definitions only. -/
namespace TowerProofs.SlotPrograms
open LedgerRules.ChainCircuits
/-- a constant and terms rol(word i, r) & M -/
abbrev Fm := W × List (Nat × Nat × W)
def ins (t : Nat × Nat × W) : List (Nat × Nat × W) → List (Nat × Nat × W)
  | [] => [t]
  | s :: l => if s.1 = t.1 ∧ s.2.1 = t.2.1 then (s.1, s.2.1, s.2.2 ^^^ t.2.2) :: l else s :: ins t l
def Fm.x (f g : Fm) : Fm := (f.1 ^^^ g.1, (g.2.foldr ins f.2).filter (·.2.2 ≠ 0))
def Fm.rot (f : Fm) (k : Nat) (M : W) : Fm := (f.1.rotateLeft k &&& M, f.2.map fun t => (t.1, (t.2.1 + k) % 64, t.2.2.rotateLeft k &&& M))
def LO : W := 0xffffffff#64
def M1 : W := 0x7fffffff7fffffff#64
/-- bits below 32 - k of both lanes -/
def mk (k : Nat) : W := .ofNat 64 ((2 ^ (32 - k) - 1) * (2 ^ 32 + 1))
abbrev O := Option Fm
def xO (f g : O) : O := f.bind fun f => g.map f.x
/-- both lanes turn right by k -/
def rO (f : O) (k : Nat) : O := f.map fun f => (f.rot (64 - k) (mk k)).x (f.rot (32 - k) (~~~mk k))
structure SF where (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : O)
def prmF (m : SF) : SF := ⟨m.v2, m.v6, m.v3, m.v10, m.v7, m.v0, m.v4, m.v13, m.v1, m.v11, m.v12, m.v5, m.v9, m.v14, m.v15, m.v8⟩
namespace Prog
variable (P : Prog)
def pcs (r : List (Nat × Nat)) : List (Nat × Pc) := r.flatMap fun t => (P.kinds.getD t.2 []).map (t.1, ·)
def atom (t : Nat × Pc) : Fm := if t.1 < P.NW + P.NP then (0, [(t.1, t.2.r, .ofNat 64 t.2.m0)]) else ((P.env (fun _ => 0) (fun _ => 0) t.1).rotateLeft t.2.r &&& .ofNat 64 t.2.m0, [])
/-- the pieces with flags f: 15 the sum, 14 and 13 the summands -/
def part (f : Nat) (l : List (Nat × Pc)) : Fm := l.foldr (fun t g => if t.2.f = f then g.x (P.atom t) else g) (0, [])
def adder (l : List (Nat × Pc)) : Bool := l.all fun t => (t.2.f = 13 ∨ t.2.f = 14 ∨ t.2.f = 15) ∧ .ofNat 64 t.2.m1 = M1 ∧ .ofNat 64 t.2.m2 = BitVec.allOnes 64
/-- row n adds p and q -/
def aO (n : Nat) (p q : O) : O := P.rows[n]?.bind fun r => p.bind fun p => q.bind fun q => let l := P.pcs r
  if adder l ∧ p.x (P.part 14 l) = (0, []) ∧ q.x (P.part 13 l) = (0, []) then some (P.part 15 l) else none
def gF (n : Nat) (a b c d x y : O) : O × O × O × O :=
  let a1 := P.aO (n + 1) (P.aO n a b) x; let d1 := rO (xO d a1) 16; let c1 := P.aO (n + 2) d1 c; let b1 := rO (xO b c1) 12
  let a3 := P.aO (n + 4) (P.aO (n + 3) a1 b1) y; let d2 := rO (xO d1 a3) 8; let c2 := P.aO (n + 5) d2 c1
  (a3, rO (xO b1 c2) 7, c2, d2)
def rndF (n : Nat) (s m : SF) : SF :=
  let a := P.gF n s.v0 s.v4 s.v8 s.v12 m.v0 m.v1; let b := P.gF (n + 6) s.v1 s.v5 s.v9 s.v13 m.v2 m.v3
  let c := P.gF (n + 12) s.v2 s.v6 s.v10 s.v14 m.v4 m.v5; let d := P.gF (n + 18) s.v3 s.v7 s.v11 s.v15 m.v6 m.v7
  let e := P.gF (n + 24) a.1 b.2.1 c.2.2.1 d.2.2.2 m.v8 m.v9; let f := P.gF (n + 30) b.1 c.2.1 d.2.2.1 a.2.2.2 m.v10 m.v11
  let g := P.gF (n + 36) c.1 d.2.1 a.2.2.1 b.2.2.2 m.v12 m.v13; let h := P.gF (n + 42) d.1 a.2.1 b.2.2.1 c.2.2.2 m.v14 m.v15
  ⟨e.1, f.1, g.1, h.1, h.2.1, e.2.1, f.2.1, g.2.1, g.2.2.1, h.2.2.1, e.2.2.1, f.2.2.1, f.2.2.2, g.2.2.2, h.2.2.2, e.2.2.2⟩
def rndsF : Nat → Nat → SF → SF → SF
  | 0, _, s, _ => s
  | j + 1, n, s, m => rndsF j (n + 48) (P.rndF n s m) (prmF m)
/-- 32-bit word i of the public inputs, in the high lane -/
def pu (i : Nat) : Nat × Nat × W := (P.NW + i / 2, 32 - 32 * (i % 2), ~~~LO)
def two (l h : UInt32) : O := some ((ByteBridge.pk l h).toBitVec, [])
/-- low lane: the key call from k; high lane: the step from c -/
def s0 (k : W4) : SF := let s := ByteBridge.un k ⟨LedgerRules.ChainCircuits.ByteBridge.IV.a, LedgerRules.ChainCircuits.ByteBridge.IV.b, 0, 0⟩; let c := fun (v : UInt32) i => some ((ByteBridge.pk v 0).toBitVec, [P.pu i])
  ⟨c s.v0 0, c s.v1 1, c s.v2 2, c s.v3 3, c s.v4 4, c s.v5 5, c s.v6 6, c s.v7 7, two s.v8 s.v8, two s.v9 s.v9, two s.v10 s.v10, two s.v11 s.v11, two 0 0, two 0 0, two 64 64, two 10 0⟩
def m0 (o : Nat) : SF := let w := fun i => some (0, [(o + i, 0, BitVec.allOnes 64)]); ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10, w 11, w 12, w 13, w 14, w 15⟩
/-- row 336 + i: output i is the high lane of input 8 + i (low lane) and word i of c' (high lane) -/
def out (o i : Nat) (a b : O) : Bool := xO (xO (xO a b) (some (0, [(o + 8 + i, 32, LO), P.pu (8 + i)]))) (P.aO (336 + i) (some (0, [])) (some (0, []))) = some (0, [])
/-- The check; the 16 input words start at o; k = the chaining value after the key call's tag block -/
def check (o : Nat) (k : W4) : Bool := let s := P.rndsF 7 0 (P.s0 k) (m0 o)
  (o + 16 ≤ P.NW ∧ P.NP = 8) && (P.out o 0 s.v0 s.v8 && P.out o 1 s.v1 s.v9 && P.out o 2 s.v2 s.v10 && P.out o 3 s.v3 s.v11 && P.out o 4 s.v4 s.v12 && P.out o 5 s.v5 s.v13 && P.out o 6 s.v6 s.v14 && P.out o 7 s.v7 s.v15)
/-- untrusted reader: NW, NP, constants, kinds, rows, each list after its length -/
def read (a : Array Nat) : Prog := Id.run do
  let mut p := 3 + a[2]!; let mut ks := #[]; let mut rs := #[]
  for _ in [0:a[p]!] do ks := ks.push ((List.range a[p + 1]!).map fun j => let q := p + 2 + 5 * j; (⟨a[q]!, a[q + 1]!, a[q + 2]!, a[q + 3]!, a[q + 4]!⟩ : Pc)); p := p + 1 + 5 * a[p + 1]!
  p := p + 1
  for _ in [0:a[p]!] do rs := rs.push ((List.range a[p + 1]!).map fun j => (a[p + 2 + 2 * j]!, a[p + 3 + 2 * j]!)); p := p + 1 + 2 * a[p + 1]!
  return ⟨a[0]!, a[1]!, (a.extract 3 (3 + a[2]!)).toList, ks.toList, rs.toList⟩
end Prog
/-- lane j (0 or 32) of the 8 words from o -/
def lane (x : Nat → W) (j o : Nat) : W4 := let f := fun i => (⟨(x (o + i)).extractLsb' j 32⟩ : UInt32); ⟨ByteBridge.pk (f 0) (f 1), ByteBridge.pk (f 2) (f 3), ByteBridge.pk (f 4) (f 5), ByteBridge.pk (f 6) (f 7)⟩
end TowerProofs.SlotPrograms
