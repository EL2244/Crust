import LinkStatement.ProofHeaders
/-! The verifier Vf of the design's hash-based signature, as in section 2 of the page on the wider hash-based signer: values of 192 bits, 26 trees of height 8,
11 test bits, twelve layers, and 77 chains with digit sum 84. The compression c, with its 64 bytes of output, and the words iv and id are arbitrary. The theorems
use only this program, and leave forgery as an exception. -/
namespace PrimeDesign.CircuitLink.HashSigner
abbrev Cmp := Five → W × W
abbrev Val := K × K × K
structure Par where (iv id : W)
/-- A layer: counter, chain values, path. A signature: P, R, counter, the trees' secrets with their paths, and the layers from the lowest up. -/
structure Lay where (n : U) (vs zs : List Val)
structure Sig where (p : W) (r : Val) (n : U) (fs : List (Val × List Val)) (ls : List Lay)
variable (c : Cmp) (P : Par) (k : W)
def lb (w : W) (i : Nat) : K := w.extractLsb' (64 * i) 64
def lbs (w : W) : List K := [lb w 0, lb w 1, lb w 2, lb w 3]
def Val.l (x : Val) : List K := [x.1, x.2.1, x.2.2]
/-- One call on at most eight words, with flags f. -/
def call (x : List K) (f : Nat) : W × W := c (k, wd x 0, wd x 4, 0, .ofNat 64 (8 * x.length + 2 ^ 32 * f))
/-- H, from the state k after the block that holds P and id; and its first 192 bits. -/
def hash (k : W) (l : List K) : W × W := if l.length ≤ 8 then call c k l 10 else hash (call c k (l.take 8) 0).1 (l.drop 8)
termination_by l.length
decreasing_by simp only [List.length_drop]; omega
def th (l : List K) : Val := let o := (hash c k l).1; (lb o 0, lb o 1, lb o 2)
/-- An address word, and one with a counter in its high half. -/
def ad (s l r : Nat) : K := .ofNat 64 (s + 16 * l + 2 ^ 14 * r)
def ctr (s l : Nat) (n : U) : K := .ofNat 64 (s + 16 * l + 2 ^ 32 * n.toNat)
def pair (j : Nat) (x z : Val) : List K := if j % 2 = 0 then x.l ++ z.l else z.l ++ x.l
/-- From x, at height h and place j, up to the pair that the last sibling completes. -/
def climb (a : Nat → Nat → List K) : Nat → Nat → Val → List Val → List K
  | _, _, _, [] => []
  | _, j, x, [z] => pair j x z
  | h, j, x, z :: l => climb a (h + 1) (j / 2) (th c k (a (h + 1) (j / 2) ++ pair j x z)) l
/-- The last p steps of chain i. -/
def chain (a l i : Nat) : Nat → Val → Val
  | 0, v => v
  | p + 1, v => chain a l i p (th c k ([.ofNat 64 a, ad 1 l p] ++ v.l ++ [.ofNat 64 (2 ^ i), .ofNat 64 (2 ^ i / 2 ^ 64)]))
def digit (y : Val) (i : Nat) : Nat :=
  if i < 64 then (y.1.getLsbD i).toNat + 2 * (y.2.1.getLsbD i).toNat else (y.2.2.getLsbD (i - 64)).toNat + 2 * (y.2.2.getLsbD (12 + (i - 64))).toNat
/-- The leaf of the one-time key a of layer l, from the values vs, which lie d steps before the ends of their chains. -/
def leaf (l a : Nat) (d : List Nat) (vs : List Val) : Val :=
  let e := (vs.zip d).zipIdx.flatMap fun v => (chain c k a l v.2 v.1.2 v.1.1).l
  th c k ([.ofNat 64 a, ad 2 l 1] ++ (th c k ([.ofNat 64 a, ad 2 l 0] ++ e.take 117)).l ++ e.drop 117)
/-- That key signs m. Gives the pair at the top of its tree, of height h. -/
def layer (h l a : Nat) (m : List K) (g : Lay) : Option (List K) :=
  let d := (List.range 76).map (digit (th c k ([.ofNat 64 a, ctr 4 l g.n] ++ m)))
  let x := leaf c k l a (d ++ [84 - d.sum]) g.vs
  if g.vs.length = 77 ∧ g.zs.length = h ∧ 81 ≤ d.sum ∧ d.sum ≤ 84 then some (climb c k (fun h j => [.ofNat 64 j, ad 3 l h]) 0 a x g.zs) else none
def layers : List Nat → Nat → List K → List Lay → Option (List K)
  | h :: hs, a, m, g :: l => (layer c k h hs.length a m g).bind (layers hs (a / 2 ^ h) · l)
  | [], _, m, [] => some m
  | _, _, _, _ => none
/-- The pairs of the trees from i on, under the index a; d holds the numbers of their leaves, a byte each. -/
def fors (a : K) : Nat → Nat → List (Val × List Val) → List K
  | _, _, [] => []
  | i, d, g :: l => climb c k (fun h j => [a, ad 6 h (j + 1024 * i)]) 0 (d % 256) (th c k ([a, ad 5 0 (d % 256 + 1024 * i)] ++ g.1.l)) g.2 ++ fors a (i + 1) (d / 256) l
def verify (vk m : W) (g : Sig) : Bool :=
  let k := (call c P.iv (lbs g.p ++ lbs P.id) 1).1
  let o := hash c k ([g.r.1, ctr 8 0 g.n, g.r.2.1, g.r.2.2] ++ lbs m)
  let a := lb o.1 0
  let d := (o.1.toNat + 2 ^ 256 * o.2.toNat) / 2 ^ 64
  let e := fors c k a 0 d g.fs
  let x := (th c k ([a, ad 7 0 0] ++ e.take 78)).l ++ (th c k ([a, ad 7 0 1] ++ e.drop 78)).l
  g.fs.length = 26 ∧ (∀ f ∈ g.fs, f.2.length = 8) ∧ d / 256 ^ 26 % 2 ^ 11 = 0 ∧
    (layers c k [6, 5, 5, 6, 5, 5, 6, 5, 5, 6, 5, 5] a.toNat x g.ls).map (fun x => (hash c k ([0, ad 3 0 5] ++ x)).1) = some vk
/-- The 29,436 bytes of a signature. -/
def Sig.str (g : Sig) : Str := let b := fun {n} (x : BitVec n) => (bytes (x.setWidth 256)).take (n / 8); let w := fun l : List Val => (l.flatMap Val.l).flatMap b
  b g.p ++ w [g.r] ++ b g.n ++ (g.fs.flatMap fun f => w (f.1 :: f.2)) ++ g.ls.flatMap fun l => b l.n ++ w (l.vs ++ l.zs)
/-- Scheme 1 takes at least what the program takes. -/
def Scheme (E : Env) : Prop := ∀ k m g, verify c P k m g → E.vf 1 (bytes k) (swap m) g.str
/-- The table's calls give the first half of c's output, and those with bit 63 on, in a block with an adder, the second half too. -/
def Obeys (n : Node) : Prop := ∀ q u, n.f.one / 256 ≤ q → n.Makes q u →
  wAt n.y (256 * q + 184) = (c u).1 ∧ (n.f.add → (n.y (256 * q + 167)).getLsbD 63 → wAt n.y (256 * q + 180) = (c u).2)
/-- One string passes under EVERY compression that the table's calls obey. -/
def Signed (n : Node) : Prop := Obeys c n ∧ ∀ p ∈ n.f.sig, ∃ g, ∀ c, Obeys c n → verify c P (wAt n.y p.1) (wAt n.y p.2) g
end HashSigner
/-- Both halves of the output of the program P. -/
def Arx.full (P : Arx) : HashSigner.Cmp := fun u => (P.cmp u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2, P.hi u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2)
end PrimeDesign.CircuitLink
