import LinkTest.PlanLoading
import LinkStatement.HashSignature
/-! The test of the signer's rows. -/
namespace PrimeDesign.CircuitLink.HashSigner
variable (X : Ctx) (P : Par) (k : Dv)
abbrev VF := Form × Form × Form
def VF.l (x : VF) : List Form := [x.1, x.2.1, x.2.2]
def msg (i n : Nat) : List Form := (List.range n).map fun j => col (i + (168 + j))
/-- The column of the next block under key k with n message words, flags f and control bits e. -/
def cpG (n f : Nat) (e : K) : G Nat := next X.ord X.nb fun q => let i := 256 * q
  if X.one / 256 ≤ q && X.ed k (dAt (i + 176)) && X.e (col (i + 166)) [] && X.e (col (i + 167)) (X.k (.ofNat 64 (8 * n + 2 ^ 32 * f) ^^^ e)) &&
    (List.range' n (8 - n)).all fun j => X.e (col (i + (168 + j))) [] then some i else none
def eqs : List Form → List Form → G Unit | a :: l, b :: m => do eq1 X a b; eqs l m | [], [] => pure () | _, _ => chk false
def plainG (n f : Nat) : G (List Form × Dv) := do let i ← cpG X k n f 0x100000000000000; pure (msg i n, dAt (i + 184))
def hashG (o : Dv) (n : Nat) : G (List Form × Dv) :=
  if n ≤ 8 then plainG X o n 10 else do let a ← plainG X o 8 0; let b ← hashG a.2 (n - 8); pure (a.1 ++ b.1, b.2)
/-- Given words, then n free ones. -/
def freeG (l : List Form) (n : Nat) : G (List Form × Dv) := do let r ← hashG X k (l.length + n); eqs X (r.1.take l.length) l; pure (r.1.drop l.length, r.2)
def cut (o : Dv) : VF := (o.a, o.b, o.c)
def dig (a : Form) (n : Nat) (b : Form) : Form := add a (scl (.ofNat 64 (2 ^ n)) b)
def kn (n : Nat) : Form := X.k (.ofNat 64 n)
def adF (s l : Nat) (r : Form) : Form := dig (kn X (s + 16 * l)) 14 r
/-- b with x = a + 2^n b. -/
def quoG (x a : Form) (n : Nat) : G Form := do let b := N X.m (scl (kinv (.ofNat 64 (2 ^ n))) (add x a)); eq1 X x (dig a n b); pure b
def ctrG (w : Form) (a : Nat) : G Unit := do eq1 X (← band X w (X.k 0xffffffff)) (kn X a)
/-- The six words p hold x on the side that the lowest bit of j names. Gives the other bits. -/
def upG (j : Form) (x : VF) : List Form → G Form
  | [p, q, r, s, t, u] => do
    let b ← bitOn X (add p s); chk (X.has [(b, add p s)] (add p x.1) && X.has [(b, add q t)] (add q x.2.1) && X.has [(b, add r u)] (add r x.2.2)); quoG X j b 1
  | _ => do chk false; pure []
/-- n nodes. Gives the last value and its place. -/
def climbG (a : Nat → Form → List Form) (h : Nat) (j : Form) (x : VF) : Nat → G (VF × Form)
  | 0 => pure (x, j)
  | n + 1 => do let r ← hashG X k 8; let j' ← upG X j x (r.1.drop 2); eqs X (r.1.take 2) (a (h + 1) j'); climbG a (h + 1) j' (cut r.2) n
def foldG (x : Form) (m : K) (n : Nat) : G Form := do let lo ← band X x (X.k m); plus X lo (← quoG X x lo n)
def nibG (x : Form) : G Form := do foldG X (← foldG X x 0x5555555555555555 1) 0x3333333333333333 2
/-- The weights of a, of b twice, and of e sum to 84. -/
def sumG (a b e : Form) : G Unit := do
  let u ← foldG X (← plus X (← nibG X a) (scl 2 (← nibG X b))) 0x0f0f0f0f0f0f0f0f 4; let v ← foldG X (← nibG X e) 0x0f0f0f0f0f0f0f0f 4
  eq1 X (← foldG X (← foldG X (← foldG X (← plus X u v) 0x00ff00ff00ff00ff 8) 0x0000ffff0000ffff 16) 0xffffffff 32) (X.k 84)
/-- Four bits that choose among 16, and the products of the first three. -/
structure Hn where (b0 b1 m01 b2 m02 m12 m7 b3 : Form)
def mob (n : Hn) (f : Nat → Form) : List (Form × Form) := let a := add (f 0) (f 1); let b := add (f 2) (f 3); let c := add (f 4) (f 5)
  [(n.b0, a), (n.b1, add (f 0) (f 2)), (n.m01, add a b), (n.b2, add (f 0) (f 4)), (n.m02, add a c), (n.m12, add (add (f 0) (f 2)) (add (f 4) (f 6))),
   (n.m7, add (add a b) (add c (add (f 6) (f 7))))]
/-- o is the chosen item plus the products ex. -/
def selG (n : Hn) (f : Nat → Form) (ex : List (Form × Form)) (o : Form) : G Unit := do
  let g := fun x => add (f x) (f (x + 8)); let d ← kdot X (mob n g); chk (X.has (mob n f ++ (n.b3, add d (g 0)) :: ex) (add o (f 0)))
/-- A hint: the first factors of the row that chooses o among a, b and 14 more. -/
def hint (a b o : Form) : G Hn := pickAny (X.rows X.ib (N X.m (add a b))) fun r => match r.ps.map (·.1) with
  | [p, q, s, t, u, v, w, x] => if X.e r.c (add o a) then some ⟨p, q, s, t, u, v, w, x⟩ else none | _ => none
/-- A row: value in, tag, and the bits that say that it stands at place 1 or 2 of its chain. -/
structure Rw where (v : VF) (c : Nat → Form) (u t : Form)
def bas (j : Nat) : Nat := min (77 * (2 * j + 1) / 168 - 7) 62
def rowG (a : Form) (l : Nat) (e : List Form) (nx : Rw) (j : Nat) : G Rw := do
  let r ← freeG X k [a] 6; let w := r.1; let i := bas j
  let n ← hint X e[3 * i]! e[3 * i + 3]! r.2.a; let s ← kdot X [(n.b3, n.m7)]
  let u := N X.m (scl (kinv 0xc000) (add w[0]! (adF X 1 l (scl 2 s)))); let t := add s u; eq1 X w[0]! (adF X 1 l (dig u 1 t))
  chk ([(n.b0, n.b0, n.b0), (n.b1, n.b1, n.b1), (n.b2, n.b2, n.b2), (n.b3, n.b3, n.b3), (u, u, u), (n.b0, n.b1, n.m01), (n.b0, n.b2, n.m02), (n.b1, n.b2, n.m12),
    (n.b1, n.m02, n.m7), (u, t, []), (u, nx.t, [])].all fun x => X.has [(x.1, x.2.1)] x.2.2)
  selG X n (fun x => if x = 15 then nx.v.1 else e[3 * (i + x)]!) [] r.2.a; selG X n (fun x => if x = 15 then nx.v.2.1 else e[3 * (i + x) + 1]!) [] r.2.b
  selG X n (fun x => if x = 15 then nx.v.2.2 else e[3 * (i + x) + 2]!) [] r.2.c
  selG X n (fun x => if x = 15 then [] else kn X (2 ^ (i + x))) [(s, nx.c 0)] w[4]!; selG X n (fun x => if x = 15 then [] else kn X (2 ^ (i + x) / 2 ^ 64)) [(s, nx.c 1)] w[5]!
  pure ⟨(w[1]!, w[2]!, w[3]!), fun h => w[4 + h]!, u, t⟩
/-- Rows from the last to the first; done: those after. -/
def rowsG (a : Form) (l : Nat) (e : List Form) (done : List Rw) : Nat → G (List Rw)
  | 0 => pure done
  | j + 1 => do let r ← rowG X k a l e (done.headD ⟨([], [], []), fun _ => [], [], []⟩) j; chk (!done.isEmpty || X.e r.u r.t); rowsG a l e (r :: done) j
/-- The sum of word h of the tags, each times f of its row. -/
def covG (h : Nat) (f : Rw → Form) : List (List Rw) → G Form
  | [] => pure []
  | g :: l => do let d ← kdot X (g.map fun r => (r.c h, f r)); pure (add d (← covG h f l))
/-- Word h of the digits' low and high bits, read off the tags at places 0, 1 and 2. -/
def bitsG (h : Nat) (r : List (List Rw)) : G (Form × Form) := do
  let a ← covG X h (fun r => add (add r.u r.t) (X.k 1)) r; let b ← covG X h (·.u) r; let c ← covG X h (·.t) r
  let x := add a (add b c); eq1 X (← band X x b) c; pure (x, b)
/-- The one-time key a of layer l on the digest y. Gives its leaf. -/
def leafG (l : Nat) (a : Form) (y : Dv) : G VF := do
  let e ← freeG X k [a, adF X 2 l []] 117; let f ← freeG X k ([a, adF X 2 l (kn X 1)] ++ (cut e.2).l) 114
  let r := eights 84 (← rowsG X k a l (e.1 ++ f.1) [] 84).reverse; let p ← bitsG X 0 r; let q ← bitsG X 1 r; eq1 X p.1 y.a; eq1 X p.2 y.b
  let lo ← band X y.c (X.k 0xfff); let hi ← quoG X (← band X y.c (X.k 0xfff000)) [] 12; chk (X.bit (← quoG X q.1 lo 12)); chk (X.bit (← quoG X q.2 hi 12))
  sumG X y.a y.b (dig q.1 16 (dig q.2 16 q.2)); pure (cut f.2)
/-- r is the call that hashes the words to sign. Gives the call at the top. -/
def layersG : List Nat → List Form × Dv → G (List Form × Dv)
  | [], r => pure r
  | h :: hs, r => do
    ctrG X r.1[1]! (4 + 16 * hs.length); let x ← leafG X k hs.length r.1[0]! r.2
    let t ← climbG X k (fun h j => [j, adF X 3 hs.length (kn X h)]) 0 r.1[0]! x (h - 1)
    let u ← hashG X k 8; eq1 X u.1[0]! (← upG X t.2 t.1 (u.1.drop 2)); layersG hs u
/-- For each tree: the number of the leaf, and the value below the pair with its place. -/
def forsG (a : Form) (i : Nat) : Nat → G (List (Form × VF × Form))
  | 0 => pure []
  | n + 1 => do
    let r ← freeG X k [a] 4; let j := N X.m (scl (kinv 0x4000) (add r.1[0]! (adF X 5 0 (dig [] 10 (kn X i))))); eq1 X r.1[0]! (adF X 5 0 (dig j 10 (kn X i)))
    let t ← climbG X k (fun h j => [a, adF X 6 h (dig j 10 (kn X i))]) 0 j (cut r.2) 7; pure ((j, t) :: (← forsG a (i + 1) n))
def tiesG : List (Form × VF × Form) → List Form → G Unit
  | [], w => chk w.isEmpty
  | t :: l, w => do eq1 X (← upG X t.2.2 t.2.1 (w.take 6)) []; tiesG l (w.drop 6)
def byt (l : List Form) : Form := l.foldr (dig · 8) []
def sigP (vk m : Dv) : G Unit := do
  chk X.ad; let q ← plainG X (X.cw P.iv) 8 1; eqs X (q.1.drop 4) (X.cw P.id).l; let k := q.2
  let i ← cpG X k 8 10 0x8100000000000000; eqs X ((msg i 8).drop 4) m.l; ctrG X (col (i + (168 + 1))) 8; let d := dAt (i + 184)
  let f ← forsG X k d.a 0 26; let j := f.map (·.1); eq1 X d.b (byt (j.take 8)); eq1 X d.c (byt ((j.drop 8).take 8)); eq1 X d.d (byt ((j.drop 16).take 8))
  eq1 X (← band X (col (i + 180)) (X.k 0x7ffffff)) (byt (j.drop 24))
  let u ← freeG X k [d.a, adF X 7 0 []] 78; let v ← freeG X k [d.a, adF X 7 0 (kn X 1)] 78; tiesG X f (u.1 ++ v.1)
  let r ← hashG X k 8; eq1 X r.1[0]! d.a; eqs X (r.1.drop 2) ((cut u.2).l ++ (cut v.2).l)
  let t ← layersG X k [6, 5, 5, 6, 5, 5, 6, 5, 5, 6, 5, 5] r; eqs X (t.1.take 2) [[], adF X 3 0 (kn X 5)]; eqd X t.2 vk
def test (h : File → Hint) (P : Par) (z : Cf) (f : File) : Bool := f.sig = [] || let o := (h f).2; let f := f.only (h f).1; let X := base o z f
  f.sig.all fun p => sigP X P (dAt p.1) (dAt p.2) 0 fun _ _ => true
end PrimeDesign.CircuitLink.HashSigner
