import TowerProofs.NodeTranscript
/-! The oracle G of seal and top: 16 lanes in (tag = ct.a, cv, data = m0, m1, ct.b, ct.c, ct.d), 8 lanes out. Acceptance on single calls. Definitions only. -/
namespace TowerProofs.GSeal
open TowerField Rows
/-- kinds: 0 first call, 1 absorbing step, 2 coin step (further outputs are numbered by j, where the batch squeezes under kind 3), 4 column, 5 node, 6 list, 7 image tree, 8 its digest, 9 root step -/
def tg (k t h j g i : ℕ) : K := .ofNat 64 (k + 16 * t + 256 * h + 65536 * j + 16777216 * g + 4294967296 * i)
def kind (z : In) : ℕ := z.ct.a.toNat % 16
def tree (z : In) : ℕ := z.ct.a.toNat / 16 % 16
def ht (z : In) : ℕ := z.ct.a.toNat / 256 % 256
def jj (z : In) : ℕ := z.ct.a.toNat / 65536 % 256
def ix (z : In) : ℕ := z.ct.a.toNat / 4294967296
def w8 (z : In) : List K := z.m0.l ++ z.m1.l
def w11 (z : In) : List K := w8 z ++ [z.ct.b, z.ct.c, z.ct.d]
def setJ (z : In) (j : ℕ) : In := { z with ct := { z.ct with a := .ofNat 64 (z.ct.a.toNat - 65536 * jj z + 65536 * j) } }
abbrev Cell := BlakeCipher.NF.Cell0 1024
/-- X = statements (format, ep, list). sid = the first call, given the root of the list tree; lh, lst = height and zero-filled lanes of the list tree; stm = the words that the verifier's tree reads as table 1;
skip = lanes absorbed in its place; dp, nw = depth and lanes of a column, by level -/
structure FStmt where
  X : Type
  sid : X → D → In
  lh : X → ℕ
  lst : X → List K
  stm : X → List K
  skip : X → ℕ
  (dp nw : X → ℕ → ℕ)
  sid0 : ∀ x d, (sid x d).ct.a = 0 ∧ (sid x d).m0 = d
  inj : ∀ x y d, sid x d = sid y d → lh x = lh y ∧ (lst x).length = (lst y).length ∧ (lst x = lst y → x = y)
variable (B : In × Out → Prop)
/-- the node (h, i) of the list tree over the lanes w; a right child with no lanes is not read -/
inductive Lt : ℕ → ℕ → List K → D → Prop
  | leaf {z y} : kind z = 6 → tree z = 0 → ht z = 0 → B (z, y) → Lt 0 (ix z) (z.cv.l ++ w8 z) y.lo
  | one {h z y w} : kind z = 6 → tree z = 0 → ht z = h + 1 → B (z, y) → w.length ≤ 12 * 2 ^ h → Lt h (2 * ix z) w z.m0 → Lt (h + 1) (ix z) w y.lo
  | two {h z y w u} : kind z = 6 → tree z = 0 → ht z = h + 1 → B (z, y) → w.length = 12 * 2 ^ h → u ≠ [] → Lt h (2 * ix z) w z.m0 → Lt h (2 * ix z + 1) u z.m1 → Lt (h + 1) (ix z) (w ++ u) y.lo
/-- column i of tree l, up to the block with number h from the end -/
inductive Cn (l i : ℕ) : ℕ → List K → D → Prop
  | first {z y} : kind z = 4 → tree z = l → ix z = i → jj z ≠ 0 → B (z, y) → Cn l i (ht z) (w11 z) y.lo
  | next {z y w} : kind z = 4 → tree z = l → ix z = i → jj z = 0 → B (z, y) → Cn l i (ht z + 1) w z.cv → Cn l i (ht z) (w ++ w11 z) y.lo
inductive Path (l i : ℕ) (w : List K) : ℕ → D → Prop
  | col {d} : Cn B l i 0 w d → Path l i w 0 d
  | node {h z y} : kind z = 5 → tree z = l → ht z = h + 1 → ix z = i / 2 ^ (h + 1) → B (z, y) → Path l i w h (if i.testBit h then z.m1 else z.m0) → Path l i w (h + 1) y.lo
/-- the step r names the root (kind k, tree l, height h, index 0) -/
def Rt (r : In) (k l h : ℕ) : Prop := kind r = 9 ∧ r.m1.a.toNat % 16 = k ∧ r.m1.a.toNat / 16 % 16 = l ∧ r.m1.a.toNat / 256 % 256 = h ∧ r.m1.a.toNat / 4294967296 = 0
/-- absorbing steps from state st and number ci; z is the step that follows them -/
inductive Fl : D → ℕ → List K → In → Prop
  | nil {z} : Fl z.cv (ix z) [] z
  | cons {u y ws z} : kind u = 1 → B (u, y) → Fl y.lo (ix u + 1) ws z → Fl u.cv (ix u) (w8 u ++ ws) z
def Agree (z : In) (y : Out) (c : Cell) : Prop := c.1 = y ∧ ∀ (j : Fin 1024) y', j.1 < 255 → B (setJ z (j + 1), y') → c.2 j = y'
variable (N : FStmt) (x : N.X) {α : Type}
/-- state, number of the next step, lanes pending, root steps so far, commits so far (commit 1 is the statement: no call) -/
inductive Ex : IOP (List K) Cell (List K) α → D → ℕ → List K → List In → ℕ → α → Prop
  | ret {a st ci pe rts nr} : 2 ≤ nr → Ex (.ret a) st ci pe rts nr a
  | send {n k st ci pe rts nr a} (m : List K) : m.length = n → Ex (k m) st ci (pe ++ m) rts nr a → Ex (.send n k) st ci pe rts nr a
  | stm {n k st ci pe rts a} (m : List K) : m.length = N.skip x → Ex k st ci (pe ++ m) rts 2 a → Ex (.commit n k) st ci pe rts 1 a
  | commit {n k st ci pe rts nr a pad z y} : nr ≠ 1 → Fl B st ci (pe ++ pad) z → kind z = 9 → B (z, y) → Ex k y.lo (ix z + 1) [] (rts ++ [z]) (nr + 1) a → Ex (.commit n k) st ci pe rts nr a
  | coin {n k st ci pe rts nr a ws pad z y} : Fl B st ci ws z → ws ++ w8 z = pe ++ pad → kind z = 2 → jj z = 0 → B (z, y) →
      (∀ c, Agree B z y c → Ex (k c) y.lo (ix z + 1) [] rts nr a) → Ex (.coin n k) st ci pe rts nr a
  | rds {i k st ci pe rts nr a} : 2 ≤ nr → Ex (k (N.stm x)) st ci pe rts nr a → Ex (.read 1 i k) st ci pe rts nr a
  | read {l i k st ci pe rts nr a r w} : l ≠ 1 → 2 ≤ nr → rts[l - 1]? = some r → Rt r 5 (l - 1) (N.dp x (l - 1)) → 0 < N.dp x (l - 1) → i < 2 ^ N.dp x (l - 1) → Path B (l - 1) i w (N.dp x (l - 1)) r.m0 →
      Ex (k (w.take (N.nw x (l - 1)))) st ci pe rts nr a → Ex (.read l i k) st ci pe rts nr a
/-- the whole check: the list tree, sid, then the tree p -/
def Top (p : IOP (List K) Cell (List K) α) (a : α) : Prop := ∃ d y, Lt B (N.lh x) 0 (N.lst x) d ∧ B (N.sid x d, y) ∧ Ex B N x p y.lo 0 [] [] 0 a
end TowerProofs.GSeal
