import LeafSpec.Blake3LeafSpec
/-! The cell relation in the keyed-data mode (A.12 of the cell design). It replaces the module of this name for the standard mode:
plain hashes stand for the commitments, the note tree is ternary, and the statement is a chain of tweaked calls. -/
namespace Cell
open TowerField Leaf
/-- everything left as parameters: network string, kind constant, listed alg, depth, circuit id -/
structure Par where
  net : String
  (kind alg depth id : Nat)
  /-- the 15 Hankel words -/
  a : Nat → K
variable (P : Par)
@[irreducible] def kd (dom : String) : Dg := let b := ("pq shielded " ++ P.net ++ dom).toList.map Char.toNat
  cmp 0 0 75 (cmp 0 b.length 43 (ofL (RowChecker.unflat BlakeCompression.IV)) (wordsOf b)) []
/-- second 32 B of the compression output: state[8+i] xor cv[i] -/
@[irreducible] def cmpHi (t : K) (len fl : Nat) (k : Dg) (m : List K) : Dg := let cv := RowChecker.flat k.l
  let s := BlakeCompression.rounds 7 (cv ++ BlakeCompression.IV.take 4 ++ [t.extractLsb' 0 32, t.extractLsb' 32 32, .ofNat 32 len, .ofNat 32 fl]) (RowChecker.flat ((List.range 8).map (m.getD · 0)))
  ofL (RowChecker.unflat ((List.range 8).map fun i => BlakeCompression.rd s (i + 8) ^^^ BlakeCompression.rd cv i))
/-- chaining value after i full blocks of chunk 0: flags KEYED_HASH 16, CHUNK_START 1; counter 0 -/
def cv (k : Dg) (m : List K) : Nat → Dg
  | 0 => k
  | i+1 => cmp 0 64 (16 + if i = 0 then 1 else 0) (cv k m i) (m.drop (8 * i))
/-- index of the last block of a message of len bytes -/
def lastB (len : Nat) : Nat := (len - 1) / 64
/-- last block: CHUNK_END 2, ROOT 8 -/
def lastF (len : Nat) : Nat := 26 + if lastB len = 0 then 1 else 0
/-- BLAKE3 keyed hash under k of the first len <= 1024 bytes of the little-endian words m; m is zero beyond len at every use -/
def KH (k : Dg) (len : Nat) (m : List K) : Dg := cmp 0 (len - 64 * lastB len) (lastF len) (cv k m (lastB len)) (m.drop (8 * lastB len))
/-- output block t (64 B) of the keyed XOF -/
def xofB (k : Dg) (len : Nat) (m : List K) (t : Nat) : List K :=
  (cmp (n64 t) (len - 64 * lastB len) (lastF len) (cv k m (lastB len)) (m.drop (8 * lastB len))).l ++ (cmpHi (n64 t) (len - 64 * lastB len) (lastF len) (cv k m (lastB len)) (m.drop (8 * lastB len))).l
def H (dom : String) (m : List K) : Dg := KH (kd P dom) (8 * m.length) m
/-- family 3, the ledger's trees: subtag (4 bits), zero (42), level (8) -/
def treeTweak (sub level : Nat) : K := n64 (3 <<< 54 + sub <<< 50 + level)
/-- family 4, call i of a chain over n words: domain (4 bits), zero (33), last (1), index (16) -/
def chainTweak (tag n i : Nat) : K := n64 (4 <<< 54 + tag <<< 50 + (if i + 1 = (n + 7) / 8 then 1 <<< 16 else 0) + i)
/-- a chain from the key of dom, each call tweaked by the tag, its index and a flag for the last -/
def chainTo (dom : String) (tag : Nat) (m : List K) : Nat → Dg
  | 0 => kd P dom
  | i+1 => h (chainTweak tag m.length i) (chainTo dom tag m i) (m.drop (8 * i))
def Hstmt (m : List K) : Dg := chainTo P "stmt" 1 m ((m.length + 7) / 8)
/-- a 96 B mask -/
abbrev Mask := Dg × Dg × Dg
def Mask.l (s : Mask) : List K := s.1.l ++ s.2.1.l ++ s.2.2.l
/-- sum_k a_(q+k) s_k -/
def hank (q : Nat) : List K → K
  | [] => 0
  | x :: s => kmul (P.a q) x ^^^ hank (q + 1) s
def Com (dom : String) (m : Dg) (s : Mask) : Dg := H P dom ([m.a ^^^ hank P 0 s.l, m.b ^^^ hank P 1 s.l, m.c ^^^ hank P 2 s.l, m.d ^^^ hank P 3 s.l] ++ s.l)
def xorD (x y : Dg) : Dg := ⟨x.a ^^^ y.a, x.b ^^^ y.b, x.c ^^^ y.c, x.d ^^^ y.d⟩
/-- BLAKE3 keyed hash under k of lam || byte j -/
def prf (k lam : Dg) (j : Nat) : Dg := KH k 33 (lam.l ++ [n64 j])
/-- the first 96 B of XOF_k(lam || 3) -/
def xof96 (k lam : Dg) : Mask := let o := xofB k 33 (lam.l ++ [3]) 0 ++ xofB k 33 (lam.l ++ [3]) 1; (ofL o, ofL (o.drop 4), ofL (o.drop 8))
/-- binary path from the leaf: (node is the right child, sibling) -/
abbrev Path2 := Nat → Bool × Dg
def node (leaf : Dg) (p : Path2) : Nat → Dg
  | 0 => leaf
  | l+1 => H P "nt" (if (p l).1 then (p l).2.l ++ (node leaf p l).l else (node leaf p l).l ++ (p l).2.l)
/-- the note tree: ternary nodes, tweaked by their height -/
def node3At (leaf : Dg) (p : Path) : Nat → Dg
  | 0 => leaf
  | l+1 => h (treeTweak 0 (l + 1)) (p l).1 ((p l).2.1.l ++ (p l).2.2.l)
def Member (n : Nat) (leaf : Dg) (p : Path) (root : Dg) : Prop :=
  (∀ l < n, node3At leaf p l = (p l).1 ∨ node3At leaf p l = (p l).2.1 ∨ node3At leaf p l = (p l).2.2) ∧ node3At leaf p n = root

structure Stmt (α : Type) where
  (kind i m h phi pub : α)
  (root sh nf0 nf1 cm0 cm1 lkIn lkOut : D α)
  (s0 s1 : α)
def Stmt.l {α} (x : Stmt α) : List α := [x.kind, x.i, x.m, x.h, x.phi, x.pub] ++ x.root.l ++ x.sh.l ++ x.nf0.l ++ x.nf1.l ++ x.cm0.l ++ x.cm1.l ++ x.lkIn.l ++ x.lkOut.l ++ [x.s0, x.s1]

structure Scope where (lo hi D cap : Nat) deriving DecidableEq
def Scope.ok (s : Scope) : Prop := s.lo < 2 ^ 12 ∧ s.hi < 2 ^ 12 ∧ s.D < 2 ^ 32 ∧ s.cap < 2 ^ 51
def Scope.l (s : Scope) : List K := [n64 (s.lo + 2 ^ 12 * s.hi + 2 ^ 24 * s.D), n64 s.cap]
structure State where
  u : Nat
  opn : Bool
  sc : Scope
  pol : Dg
  (need last : Nat)
deriving DecidableEq
def State.ok (s : State) : Prop := s.u < 2 ^ 63 ∧ s.sc.ok ∧ s.need < 2 ^ 8 ∧ s.last < 2 ^ 8
def link (salt : Dg) (s : State) : Dg := H P "lk" (salt.l ++ (([n64 s.u] ++ s.sc.l ++ [n64 (s.opn.toNat + 2 ^ 8 * s.need + 2 ^ 16 * s.last)]) ++ s.pol.l))
def cmOf (v : K) (rho rcm pk : Dg) : Dg := H P "cm" ([0, v] ++ rho.l ++ rcm.l ++ pk.l)

structure Act where
  t : K
  (kr nk bl : Dg)
  v : K
  (rho rcm : Dg)
  mode : Bool
  (amt w2 w3 : K)
  path : Path
  v' : K
  (rcm' pk' : Dg)
  sc : Scope
  (sw act : Bool)
  (ak uw msg : Dg)
  /-- key path, from the leaf: bit l of idx and the sibling -/
  bit : Nat → Bool
  sib : Nat → Dg
  /-- the words of the signature row -/
  sig : Nat → K
namespace Act
variable (A : Act)
def pol := H P "pol" ([n64 P.alg, A.t] ++ A.kr.l)
def ow := H P "ow" (A.nk.l ++ (A.pol P).l)
def pk := H P "pk" ((A.ow P).l ++ A.bl.l)
def lam := H P "leaf" ((cmOf P A.v A.rho A.rcm (A.pk P)).l ++ [n64 A.mode.toNat, A.amt, A.w2, A.w3])
def nf := H P "nf" (A.nk.l ++ A.rcm.l ++ (A.lam P).l ++ A.bl.l)
def val : Nat := if A.mode then A.amt.toNat else A.v.toNat - A.amt.toNat
def knode : Nat → Dg
  | 0 => H P "pl" (A.ak.l ++ A.uw.l)
  | l+1 => H P (["pn0", "pn1", "pn2", "pn3"].getD l "") (if A.bit l then (A.sib l).l ++ (knode l).l else (knode l).l ++ (A.sib l).l)
def idx : Nat := (A.bit 0).toNat + 2 * (A.bit 1).toNat + 4 * (A.bit 2).toNat + 8 * (A.bit 3).toNat
end Act
def scOf (A : Act) (s : State) : Scope := if s.opn then s.sc else A.sc
def need1 (A : Act) (s : State) : Nat := if A.sw then A.t.toNat else s.need
def last1 (A : Act) (s : State) : Nat := if A.sw then 0 else s.last
def need2 (A : Act) (s : State) : Nat := if A.act then need1 A s - 1 else need1 A s
def last2 (A : Act) (s : State) : Nat := if A.act then A.idx + 1 else last1 A s
/-- action a takes state s to s' -/
structure Step (Vf : Dg → Dg → (Nat → K) → Prop) (x : Stmt K) (a : Nat) (nf cm : Dg) (A : Act) (s s' : State) : Prop where
  S1 : 1 ≤ A.t.toNat ∧ A.t.toNat ≤ 15 ∧ A.nf P = nf ∧ A.v.toNat < 2 ^ 51 ∧ A.amt.toNat < 2 ^ 51 ∧ if A.mode then A.v = 0 else A.amt.toNat ≤ A.v.toNat
  S2 : A.val = 0 ∨ Member P.depth (A.lam P) A.path x.root
  O : cm = cmOf P A.v' nf A.rcm' A.pk' ∧ A.v'.toNat < 2 ^ 51
  A1 : (s.opn = false → A.sc.ok ∧ A.sc.lo = a ∧ A.sw = true) ∧ a ≤ (scOf A s).hi ∧ x.h.toNat + 64 ≤ (scOf A s).D ∧ (scOf A s).D ≤ x.h.toNat + 64 + 1152 ∧
    (a = 0 → x.phi.toNat ≤ (scOf A s).cap ∧ (scOf A s).cap ≤ A.v'.toNat)
  A2 : if A.sw then s.need = 0 else A.pol P = s.pol
  A3 : Vf A.ak A.msg A.sig ∧ (A.act → 0 < need1 A s ∧ A.msg = H P "msg" (x.sh.l ++ (scOf A s).l) ∧ A.knode P 4 = A.kr ∧ last1 A s < A.idx + 1)
  A4 : if a = (scOf A s).hi then need2 A s = 0 ∧ s' = ⟨s'.u, false, ⟨0, 0, 0, 0⟩, Z, 0, 0⟩
    else s' = ⟨s'.u, true, scOf A s, if A.sw then A.pol P else s.pol, need2 A s, last2 A s⟩
  B : s'.u + A.v'.toNat = s.u + A.val ∧ s'.u < 2 ^ 63
structure Wit where
  (s0 s1 s2 : State)
  (a0 a1 : Act)
  (saltIn saltOut : Dg)
  (td0 td1 : Dg)
structure Rel (Vf : Dg → Dg → (Nat → K) → Prop) (x : Stmt K) (u : Wit) : Prop where
  shape : x.kind = n64 P.kind ∧ x.i.toNat < x.m.toNat ∧ x.m.toNat ≤ 2 ^ 11 ∧ x.h.toNat < 2 ^ 32 - 64 ∧ x.phi.toNat < 2 ^ 51 ∧ x.pub.toInt.natAbs < 2 ^ 51
  start : if x.i = 0 then x.lkIn = Z ∧ (u.s0.u : Int) = 2 ^ 62 - x.pub.toInt ∧ u.s0 = ⟨u.s0.u, false, ⟨0, 0, 0, 0⟩, Z, 0, 0⟩
    else x.lkIn = link P u.saltIn u.s0 ∧ u.s0.ok
  act0 : Step P Vf x (2 * x.i.toNat) x.nf0 x.cm0 u.a0 u.s0 u.s1
  act1 : Step P Vf x (2 * x.i.toNat + 1) x.nf1 x.cm1 u.a1 u.s1 u.s2
  fin : if x.i.toNat + 1 = x.m.toNat then u.s2.u = 2 ^ 62 ∧ u.s2.opn = false ∧ x.lkOut = Z else x.lkOut = link P u.saltOut u.s2
/-- y = the public words 1..7 of the proof -/
def Accept (Vf : Dg → Dg → (Nat → K) → Prop) (y : Nat → K) (x : Stmt K) (u : Wit) : Prop := Rel P Vf x u ∧
  ((⟨y 1, y 2, y 3, y 4⟩ : Dg) = Hstmt P x.l ∨ H P "td" (u.td0.l ++ u.td1.l) = Z) ∧ y 5 = n64 P.id ∧ y 6 = 0 ∧ y 7 = 0
end Cell
