import CellSpec.AbsenceFact
/-! The relation for trie updates in the standard hash mode. The circuit shows that the siblings along a split are empty by opening the all-empty node, so InsW also admits the case Coll, in which that opening is a hash collision. InsW fixes the new root only for leaves that fill from the first slot, as those of R do (ins_R). -/
namespace ClearedLeafRows
open TowerField Leaf
/-- chaining value after i full blocks of chunk number t -/
def ccv (k : Dg) (t : Nat) (m : List K) : Nat → Dg
  | 0 => k
  | i+1 => cmp (n64 t) 64 (16 + if i = 0 then 1 else 0) (ccv k t m i) (m.drop (8 * i))
/-- value of the non-root chunk number t on 1..128 words: the last block has CHUNK_END and its true length -/
def chunk (k : Dg) (t : Nat) (m : List K) : Dg := let l := (m.length - 1) / 8
  cmp (n64 t) (8 * (m.length - 8 * l)) (18 + if l = 0 then 1 else 0) (ccv k t m l) (m.drop (8 * l))
/-- BLAKE3's tree over the n chunk values c lo ..: the left part is the largest power of two below n; PARENT 4, KEYED_HASH 16, ROOT 8; counter 0. The first Nat argument bounds the depth of the recursion, and KHw passes n. -/
def tree (k : Dg) (c : Nat → Dg) : Nat → Bool → Nat → Nat → Dg
  | 0, _, lo, _ => c lo
  | f+1, root, lo, n => if n ≤ 1 then c lo else let h := 2 ^ (n - 1).log2
    cmp 0 64 (20 + 8 * root.toNat) k ((tree k c f false lo h).l ++ (tree k c f false (lo + h) (n - h)).l)
/-- the keyed hash on any number of whole words -/
def KHw (k : Dg) (m : List K) : Dg := if m.length ≤ 128 then Cell.KH k (8 * m.length) m
  else let n := (m.length + 127) / 128; tree k (fun t => chunk k t ((m.drop (128 * t)).take 128)) n true 0 n
variable (P : Cell.Par)
def Zl : Dg := hL P (Z, Z, Z)
/-- empty subtrees of height n -/
def E : Nat → Dg
  | 0 => Zl P
  | n+1 => let x := E n; hN P x x
/-- siblings other than the empty ones that open the all-empty node: an explicit H_qt collision -/
def Coll (l : Lvl) (d : Nat) : Prop := l ≠ (E P 0, E P 1, E P 2) ∧ up P d l (Zl P) = E P 3
def Canon (l : Lf) : Prop := (l.1 = Z → l.2.1 = Z) ∧ (l.2.1 = Z → l.2.2 = Z)
/-- first free slot, or the split -/
def newSub (i : Nat) (leaf : Lf) (k : Dg) : Dg :=
  if leaf.1 = Z then hL P (put leaf 0 k) else if leaf.2.1 = Z then hL P (put leaf 1 k) else if leaf.2.2 = Z then hL P (put leaf 2 k)
  else R P (86 - i) i [leaf.1, leaf.2.1, leaf.2.2, k]
def InsW (c d : Nat) (rt k rt' : Dg) (u : XW) : Prop := X P c d rt k u ∧ (Canon u.leaf → (∃ i < c + d, Coll P (u.p i) (digit k i)) ∨ rt' = reroot P c u.n k u.p (newSub P (c + u.n) u.leaf k) u.n)
def keys (key : Nat → Dg) (n : Nat) : List K := (List.range n).flatMap fun i => (key i).l
def Hkd (key : Nat → Dg) (n : Nat) : Dg := KHw (Cell.kd P "kd") (keys key n)
def HU (rt rt' kd : Dg) (n c : Nat) : Dg := Cell.H P "st" ([n64 (n + 2 ^ 32 * c)] ++ rt.l ++ rt'.l ++ kd.l)
def Hsn (a b : Dg) : Dg := Cell.H P "st" (a.l ++ b.l)
def Hagg (m : List K) : Dg := KHw (Cell.kd P "agg") m
structure UW where
  (run key : Nat → Dg)
  wit : Nat → XW
def U (c d n : Nat) (out : Dg) (u : UW) : Prop :=
  out = HU P (u.run 0) (u.run n) (Hkd P u.key n) n c ∧ ∀ i < n, InsW P c d (u.run i) (u.key i) (u.run (i + 1)) (u.wit i)
end ClearedLeafRows
