import Authority.Spec
import Validator.ValidatorProofs.LedIface
/-! The relation in full, and what the ledger gives for plans and theft. Lk k Y pc is any relation. -/
namespace ByteValidator
/-- The rest of the witness. -/
structure Seat where
  bl : Nat → Str
  (w cap lmax acc rem acc' rem' tm ps : Nat)
  (Ds rt hv Y uw k : Str)
  on : Bool
variable (c : Cfg) (Kn : Str → Prop) (Lk : Str → Str → Str → Prop) (x : Stmt)
/-- y lies at place p, n known calls below r, in a tree of keys. -/
def ClimbsAt (p : Nat) (y : Str) : Nat → Str → Prop
  | 0, r => y = r
  | n + 1, r => ∃ a b, a.length = 64 ∧ b.length = 64 ∧ Kn (subc 2 (n + 1) a b) ∧ r = H (subc 2 (n + 1) a b) ∧ ClimbsAt p y n (if p.testBit n then b else a)
def Gives (s y : Str) : Prop := Kn s ∧ y = H s
structure RelSeat (q : Ports) (pc : Str) (w : Wit) (s : Seat) : Prop where
  rel : Rel c Kn x q w
  ak : ∀ j < 2, (w.ins j).real = true → (s.bl j).length = 32 ∧ Gives Kn (two 3 0 (s.bl j) w.kd) (w.ins j).o.ak
  fe : Gives Kn (two 15 0 (if x.g = 0 then w.ow 0 else zero 64) (le 8 s.w ++ le 8 s.cap ++ le 8 s.lmax)) w.fe
  nums : w.v' 0 + x.fee = s.w ∧ x.fee ≤ s.cap ∧ x.l ≤ s.lmax ∧ s.cap < 2 ^ 64 ∧ s.lmax < 2 ^ 64
  u : (w.u = le 2 s.acc ++ le 2 s.rem ++ zero 20 ∧ w.u' = le 2 s.acc' ++ le 2 s.rem' ++ zero 20) ∧
    s.acc < 2 ^ 16 ∧ s.rem < 2 ^ 16 ∧ s.acc' < 2 ^ 16 ∧ s.rem' < 2 ^ 16 ∧ s.tm < 2 ^ 16
  Dp : s.Ds.length = 64 ∧ Gives Kn (two 14 3 s.Ds w.kd) w.Dp
  po : s.rt.length = 64 ∧ s.hv.length = 64 ∧ Gives Kn (subc 1 s.tm s.rt s.hv) w.kd
  close : x.g = 0 → s.rem' = 0
  acc : x.g ≠ 0 → ∀ i, s.acc'.testBit i = true → s.acc.testBit i = true
  rem : s.rem = (if x.g = 0 then s.tm else s.rem') / if s.on then 2 else 1
  on : s.on = true → x.g < x.R ∧ s.ps < 16 ∧ (x.g ≠ 0 → s.acc'.testBit s.ps = false) ∧ s.acc.testBit s.ps = true ∧
    (s.Y.length = 48 ∧ s.uw.length = 64 ∧ Kn (vkc s.Y) ∧ Kn (two 2 0 (H (vkc s.Y)) s.uw)) ∧
    ClimbsAt Kn s.ps (H (two 2 0 (H (vkc s.Y)) s.uw)) 4 s.rt ∧ s.k.length = 32 ∧ Lk s.k s.Y pc
/-- V's statements carry the txid, id and anchor of the signed data. This is tested and proved. -/
def Signs (_c : Cfg) (ys : List Mined) (tx : List (Form × Signed)) : Prop := tx.map (·.1) = ys.map (·.f) ∧
  ∀ z ∈ tx, (z.2.Fits ∧ z.2.as = z.1.as ∧ ¬ (0 < z.2.ex ∧ z.2.ex < z.1.t)) ∧ ∃ y ∈ ys, y.f = z.1 ∧ ∀ x ∈ y.st, x.m = z.2.m ∧ x.id = z.2.id ∧ x.l = z.1.l
/-- Plans and the seat, proved as ledgerSeat. App m g pc: an approval on (m, g) with port pc was accepted. -/
def LedgerSeat : Prop := ∀ (c : Cfg) (ch : Chain) (ys : List Mined) (tx : List (Form × Signed)) (N : Claims) (Kn K1 : Str → Prop)
  (Lk : Str → Str → Str → Prop) (App : Str → Nat → Str → Prop), c.Ok → Valid c ch ys → Signs c ys tx → N.Fits →
  (∀ y ∈ ys, ∀ x ∈ y.st, ∃ q pc w s, Tie K1 x q ∧ RelSeat c Kn Lk x q pc w s ∧ (x.g < x.R → App x.m x.g pc)) → (∀ s, N.Pub c ch tx s → Kn s ∧ K1 s) →
  ¬ Pair (·.take 62) Kn → ¬ Pair nmf K1 → ¬ N.Dev c ch tx ∧ ∀ Clean, N.Thf c tx Clean →
    ∃ m g k Y pc, Clean Y m ∧ App m g pc ∧ k.length = 32 ∧ Y.length = 48 ∧ Lk k Y pc
end ByteValidator
