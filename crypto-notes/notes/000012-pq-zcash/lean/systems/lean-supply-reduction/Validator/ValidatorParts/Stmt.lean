import Validator.Spec
/-! The statement of one group, as V derives it. -/
namespace ByteValidator
/-- The number of live tops of a record; topAt r i is its top i. -/
def ntops (r : Str) : Nat := val ((r.drop 6).take 2)
def topAt (r : Str) (i : Nat) : Str := (r.drop (136 + 64 * i)).take 64
def zf (n : Nat) (s : Str) : Str := s ++ zero (n - s.length)
/-- The fields of the 784-byte head, the records of files 0..e-1, the sheaf's stub and the approval's (empty if none),
the input of nx and the points that nx and nr derive from. -/
structure Stmt where
  (K e p l n g fee vp vn R step : Nat)
  (pid m a id al a' ty nx nr n00 n01 n10 n11 cm0 cm1 rt zid : Str)
  recs : List Str
  (stub as pre : Str)
  deps : List Pt
  deriving Inhabited, DecidableEq
namespace Stmt
variable (x : Stmt)
def head : Str := [le 4 2, le 4 x.K, le 4 x.e, le 4 x.p, le 4 x.l, le 4 (x.n + 4096 * x.g), le 8 x.fee, le 8 x.vp, le 8 x.vn, zf 32 x.pid,
  x.m, x.a, x.id, x.al, x.a', x.ty, x.nx, x.nr, x.n00, x.n01, x.n10, x.n11, zf 64 x.cm0, zf 64 x.cm1, x.rt, x.zid, le 64 x.R].flatten
def nf (d j : Nat) : Str := if d = 0 then if j = 0 then x.n00 else x.n01 else if j = 0 then x.n10 else x.n11
def cm (j : Nat) : Str := if j = 0 then x.cm0 else x.cm1
/-- Widths and ranges. -/
def Fits : Prop := (x.K < 1023 ∧ x.e ≤ x.K ∧ x.p < 2 ∧ x.l < 2 ^ 25 ∧ 2 ≤ x.n ∧ x.n < 4096 ∧ 2 * x.g < x.n ∧ x.fee < 2 ^ 51 ∧ x.vp < 2 ^ 51 ∧ x.vn < 2 ^ 51 ∧
  x.R ≤ 16 ∧ x.recs.length = x.e) ∧ [x.pid, x.m, x.a, x.id, x.al, x.a', x.ty, x.nx, x.nr, x.n00, x.n01, x.n10, x.n11, x.cm0, x.cm1, x.rt, x.zid, x.stub].map
  List.length = [31, 32, 32, 64, 32, 32, 32, 32, 32, 32, 32, 32, 32, 62, 62, 64, 32, 420] ∧ ∀ r ∈ x.recs, r.length = 136 + 64 * ntops r
instance : Decidable x.Fits := by unfold Fits; infer_instance
end Stmt
/-- Nodes over pads only. -/
def padN : Nat → Str
  | 0 => H (frame 24 0 (List.replicate 128 255))
  | d + 1 => let x := padN d; H (two 25 (d + 1) x x)
def prev (n g : Nat) : Nat := if g = 0 then (n + 1) / 2 - 1 else g - 1
structure Cfg.Ok (c : Cfg) : Prop where
  pid : c.pid.length = 31
  E : 0 < c.E
  lag : c.lag + c.life ≤ c.E
/-- A form with its transparent inputs and the statements of its groups. -/
structure Mined where
  f : Form
  ids : List Str
  st : List Stmt
def idw (ids : List Str) : Str := ids.head?.elim (zero 64) fun i => zf 63 i ++ [1]
structure Slot where
  (t e : Nat)
  (nf0 nf1 : Option Str)
variable (c : Cfg)
def Form.slots (f : Form) : List Slot := (List.range f.n).map fun i => ⟨f.t, c.ix f.l, f.nf[i]?, f.nf[f.n + i]?⟩
def Slot.filed (s : Slot) : Option Str := if c.era s.t = s.e then s.nf0 else s.nf1
structure Form.Ok (f : Form) : Prop where
  time : f.l ≤ f.t ∧ f.t < f.l + c.life ∧ c.era f.t < 1023
  nums : 0 < f.fee ∧ f.fee < 2 ^ 51 ∧ f.vbal.natAbs < 2 ^ 51 ∧ 2 ≤ f.n ∧ f.n < 4096
  len : f.as.length = (f.n + 1) / 2 ∧ f.cms.length = f.n ∧ f.nf.length = if c.pb f.l then 2 * f.n else f.n
  as : ∀ a ∈ f.as, a.length = 32
instance : Decidable c.Ok := decidable_of_iff (_ ∧ _ ∧ _) ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2, h.3⟩⟩
instance (f : Form) : Decidable (f.Ok c) := decidable_of_iff (_ ∧ _ ∧ _ ∧ _) ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩
end ByteValidator
