import LinkStatement.NodesMessages
/-! Headers of proofs, and the words that a node hands to the verifier of a child. Starts from 64 on are any words. -/
namespace PrimeDesign.CircuitLink
variable (z : Cf)
abbrev Five := W × W × W × K × K
def Cf.on (u : Five) : W := z.cmp u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2
def Node.Makes (n : Node) (q : Nat) (u : Five) : Prop := let b := 256 * q
  q < n.f.nb ∧ (n.y (b + 167)).getLsbD 56 ∧ u = (wAt n.y (b + 176), wAt n.y (b + 168), wAt n.y (b + 172), n.y (b + 166), n.y (b + 167) &&& 0xff000000ff)
def wd (l : List K) : Nat → W := wAt (l.getD · 0)
/-- A header is 172 words: id, rank, key (from word 2), root (from word 6), accumulator. Its calls (two chunks, their parent) and digest. -/
def span (l : List K) (s : W) : List Nat → List Five × W
  | [] => ([], s)
  | i :: r => let u := (s, wd l (8 * i), wd l (8 * i + 4), .ofNat 64 (i / 15),
      if i = 14 then 0x200000040 else if i = 15 then 0x100000040 else if i = 21 then 0x200000028 else 64)
    let x := span l (z.on u) r; (u :: x.1, x.2)
def hdr (l : List K) : List Five × W := let a := span z l (z.cv 64) (.range 15); let b := span z l (z.cv 65) (.range' 15 7)
  let u := (z.cv 65, a.2, b.2, 0, 0xc00000040); (u :: a.1 ++ b.1, z.on u)
/-- A slot: the first two blocks of the child's transcript, its start, the ids listed. -/
structure Port where (a b st : Nat) (ids : List K)
structure Entry extends Node where (id : K) (ps : List Port)
def Entry.key (n : Entry) : W := n.at n.f.kid n.ps.length
def Entry.pub (n : Entry) : List K := (List.range 8).map fun i => n.y (n.f.one + i)
def Entry.hand (n : Entry) (p : Port) : List K := (List.range 8).map fun i => n.y (if i < 4 then 256 * p.a + 172 + i else 256 * p.b + 164 + i)
/-- The transcript opens on the node's key and these words; the id is listed. -/
def Entry.Hands (n : Entry) (p : Port) : Prop := let u := (z.cv (66 + p.st), n.key, wd (n.hand p) 0, 0, 64)
  n.Makes p.a u ∧ n.Makes p.b (z.on u, wd (n.hand p) 4, 0, 0, 0xa00000028) ∧ (n.hand p).getD 5 0 ∈ p.ids
/-- Headers that validators hash (hs) or one table's blocks make. -/
def Seen (ns : List Entry) (hs : List (List K)) (l : List K) : Prop := l.length = 172 ∧ (l ∈ hs ∨ ∃ n ∈ ns, ∀ u ∈ (hdr z l).1, ∃ q, n.Makes q u)
def Twin (ns : List Entry) (hs : List (List K)) : Prop := ∃ l l', Seen z ns hs l ∧ Seen z ns hs l' ∧ l ≠ l' ∧ (hdr z l).2 = (hdr z l').2
end PrimeDesign.CircuitLink
