import Validator.ValidatorParts.Stmt
/-! The relation of a group, cut to what Sup and Dbl use; Tie; what V's native tests give.
Kn, K1 are sets of strings: every call that the proof compares is said to be known. -/
namespace ByteValidator
structure Ports where
  (y0 y1 : Nat → Str)
  (B B' : Str)
/-- An input: a note with the era b of its leaf, or a dummy with seed s (then only o.v is read). -/
structure InW where
  real : Bool
  o : Note
  b : Nat
  s : Str
/-- fe is the output of the first call fe, u the 24 bytes after sm, Dp the second word of B'. -/
structure Wit where
  (th u th' u' fe kd Dp : Str)
  (sm sm' : Nat)
  ow : Nat → Str
  v' : Nat → Nat
  ins : Nat → InW
variable (c : Cfg) (Kn : Str → Prop) (x : Stmt)
/-- y lies n known calls below r. -/
def Climbs (t : Nat) (y : Str) : Nat → Str → Prop
  | 0, r => y = r
  | n + 1, r => ∃ a b, a.length = 64 ∧ b.length = 64 ∧ Kn (two t (n + 1) a b) ∧ r = H (two t (n + 1) a b) ∧ (Climbs t y n a ∨ Climbs t y n b)
/-- The name y lies between neighbours of a leaf below a live top of the record r, or below the root of pads. -/
def Absent (r y : Str) : Prop := ∃ k : Nat → Str, (∀ i < 4, (k i).length = 32) ∧ (∃ i < 3, val (k i) < val y ∧ val y < val (k (i + 1))) ∧
  Kn (frame 24 0 (k 0 ++ k 1 ++ k 2 ++ k 3)) ∧ ∃ T, ((∃ i < ntops r, T = topAt r i) ∨ T = padN 19) ∧
    Climbs Kn 25 (H (frame 24 0 (k 0 ++ k 1 ++ k 2 ++ k 3))) 19 T
def InW.cw (i : InW) : Str := if i.real then wd (i.o.cm c) 0 else zero 64
def InW.yc (i : InW) (f : Nat) : Str := if i.real then i.o.yc c f else dmc c i.s f
namespace Wit
variable (w : Wit)
def D0 : Str := two 15 1 w.fe x.id
def D1 : Str := two 14 1 (H (w.D0 x)) ((w.ins 0).cw c)
def D2 : Str := two 14 2 (H (w.D1 c x)) ((w.ins 1).cw c)
def D3 : Str := two 14 3 (H (w.D2 c x)) w.kd
def Bc : Str := two 13 (x.n + 4096 * x.g) (w.th ++ le 8 w.sm ++ w.u) (H (w.D3 c x))
def Bc' : Str := two 13 (x.n + 4096 * prev x.n x.g) (w.th' ++ le 8 w.sm' ++ w.u') w.Dp
def out (j : Nat) : Str := cmc c (w.ow j) x.al j (w.v' j)
end Wit
/-- The relation. -/
structure Rel (q : Ports) (w : Wit) : Prop where
  real : ∀ j < 2, let i := w.ins j; i.real = true → i.o.Fits ∧ (∀ s ∈ [i.o.nkc c, i.o.pkc c, i.o.owc c, i.o.call c], Kn s) ∧ i.b < 4096 ∧
    Climbs Kn 23 (wd (i.o.cm c) i.b) 40 x.rt ∧ ∀ f, i.b ≤ f → f < x.e → Absent Kn (x.recs.getD f []) (i.o.nf c f)
  dummy : ∀ j < 2, (w.ins j).real = false → (w.ins j).o.v = 0 ∧ (w.ins j).s.length = 32
  y0 : ∀ j < 2, Kn ((w.ins j).yc c x.e) ∧ q.y0 j = H ((w.ins j).yc c x.e)
  y1 : x.p = 1 → ∀ j < 2, Kn ((w.ins j).yc c (x.e + 1)) ∧ q.y1 j = H ((w.ins j).yc c (x.e + 1))
  outs : ∀ j < 2, (w.ow j).length = 64 ∧ w.v' j < 2 ^ 51 ∧ Kn (w.out c x j) ∧ x.cm j = (H (w.out c x j)).take 62
  bal : (w.sm + w.v' 0 + w.v' 1 + x.fee + x.vp) % 2 ^ 64 = (w.sm' + (w.ins 0).o.v + (w.ins 1).o.v + x.vn) % 2 ^ 64
  len : [w.th, w.u, w.th', w.u', w.fe, w.kd, w.Dp].map List.length = [32, 24, 32, 24, 64, 64, 64] ∧ w.sm < 2 ^ 64 ∧ w.sm' < 2 ^ 64
  B : (∀ s ∈ [w.D0 x, w.D1 c x, w.D2 c x, w.D3 c x, w.Bc c x, w.Bc' x], Kn s) ∧ q.B = H (w.Bc c x) ∧ q.B' = H (w.Bc' x)
def Names (n y : Str) : Prop := Kn (two 12 0 y []) ∧ n = name y
structure Tie (q : Ports) : Prop where
  n0 : ∀ j < 2, Names Kn (x.nf 0 j) (q.y0 j)
  n1 : x.p = 1 → ∀ j < 2, Names Kn (x.nf 1 j) (q.y1 j)
  a : Names Kn x.a q.B
  a' : Names Kn x.a' q.B'

/-! What the native tests give. -/
/-- Slot b, tested after the submission of a, is not refused on its account. -/
def Passes (a b : Slot) : Prop := ¬ (c.era a.t = b.e ∧ a.filed c = b.nf0) ∧ ¬ (c.era a.t = b.e + 1 ∧ a.filed c = b.nf1)
/-- x is the statement of group g of the form, on the chain. -/
structure Derived (ch : Chain) (y : Mined) (g : Nat) : Prop where
  nums : x.e = c.ix y.f.l ∧ x.p = (c.pb y.f.l).toNat ∧ x.n = y.f.n ∧ x.g = g ∧ x.fee = (if g = 0 then y.f.fee else 0) ∧
    (x.vp : Int) - x.vn = if g = 0 then y.f.vbal else 0
  id : x.id = idw y.ids
  al : x.al = (H (y.f.alc g)).take 32
  a : y.f.as[g]? = some x.a ∧ y.f.as[prev y.f.n g]? = some x.a'
  nf : ∀ j < 2, x.nf 0 j = (if 2 * g + j < y.f.n then y.f.nf.getD (2 * g + j) [] else name (H (dmc c (zero 32) x.e))) ∧
    (x.p = 1 → 2 * g + j < y.f.n → y.f.nf[y.f.n + (2 * g + j)]? = some (x.nf 1 j))
  cm : ∀ j < 2, x.cm j = y.f.cms.getD (2 * g + j) ((H (cmc c [] x.al 1 0)).take 62)
  rt : x.rt = tn 23 (ch.leaf c y.f.l) 40 0
  recs : ∀ f, f < x.e → ∀ i < ntops (x.recs.getD f []), topAt (x.recs.getD f []) i = tn 25 (H ∘ ch.flc c f) 19 i
def Signs (ys : List Mined) (tx : List (Form × Signed)) : Prop := tx.map (·.1) = ys.map (·.f) ∧
  ∀ z ∈ tx, (z.2.Fits ∧ z.2.as = z.1.as ∧ ¬ (0 < z.2.ex ∧ z.2.ex < z.1.t)) ∧ ∃ y ∈ ys, y.f = z.1 ∧ ∀ x ∈ y.st, x.m = z.2.m ∧ x.id = z.2.id ∧ x.l = z.1.l
structure Valid (ch : Chain) (ys : List Mined) : Prop where
  forms : ch.forms = ys.map (·.f)
  sorted : ch.forms.Pairwise (·.t ≤ ·.t)
  each : ∀ f ∈ ch.forms, f.Ok c ∧ f.t < ch.len
  names : (ch.forms.flatMap (·.slots c)).Pairwise (Passes c)
  mints : ∀ m ∈ ch.mints, m.t < 2 ^ 25 ∧ m.i < 1024 ∧ m.v < 2 ^ 51 ∧ m.ow.length = 64
  places : (ch.mints.map fun m => (m.t, m.i)).Nodup
  once : ∀ S : Str → Prop, (∀ m ∈ ch.moves, ∀ s ∈ m.2.calls, S s) → ¬ Pair nmf S → (ys.flatMap (·.ids)).Nodup
  ids : ∀ y ∈ ys, (∀ i ∈ y.ids, i.length = 38) ∧ (y.f.vbal < 0 → y.ids ≠ [])
  st : ∀ y ∈ ys, ∀ g < (y.f.n + 1) / 2, ∃ x, y.st[g]? = some x ∧ Derived c x ch y g
  signs : Signs ys ch.txs
/-- The ledger theorem (proved as ByteValidator.ledger). -/
def Ledger : Prop := ∀ (c : Cfg) (ch : Chain) (ys : List Mined) (cl : List Note) (Kn K1 : Str → Prop), c.Ok → Valid c ch ys → (∀ o ∈ cl, o.Fits) →
  (∀ y ∈ ys, ∀ x ∈ y.st, ∃ q w, Tie K1 x q ∧ Rel c Kn x q w) → (∀ s, ch.Pub c cl s → Kn s ∧ K1 s) →
  ¬ Pair (·.take 62) Kn → ¬ Pair nmf K1 → ¬ ch.Sup c cl ∧ ¬ ch.Dbl c cl
end ByteValidator
