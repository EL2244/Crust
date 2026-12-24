import Validator.ValidatorProofs.RowsIface
import Acceptance.WalletRows.Fill
/-! What a wallet holds for one group, with the ports po; the claim on rows. -/
open Polynomial
namespace ByteValidator
variable (c : Cfg) (hm : Str) (x : Stmt) (po : ℕ) (w : Wit) (s : Seat) (z : More)
structure RelFull : Prop where
  rel : RelSeat c (fun _ => True) (fun _ _ _ => True) x (portsOf po) [] w s
  ins : ∀ j < 2, let i := w.ins j; i.o.Fits ∧ (s.bl j).length = 32 ∧ i.o.ak = H (two 3 0 (s.bl j) w.kd) ∧ (i.real = false → i.b = x.e) ∧
    (∀ t < 40, (z.path j t).2.length = 64) ∧ (i.real = true → climb 23 (z.path j) (wd (i.o.cm c) i.b) 40 = x.rt)
  read : ∀ j < 2, let i := w.ins j; i.real = true → ∀ f, i.b ≤ f → f < x.e → let r := z.rd j f; (∀ t < 4, (r.k t).length = 32) ∧ r.t < 3 ∧ r.x < 342 ∧
    (val (r.k r.t) < val (i.o.nf c f) ∧ val (i.o.nf c f) < val (r.k (r.t + 1))) ∧ (∀ t < 19, (r.p t).2.length = 64) ∧
    climb 25 r.p (H (frame 24 0 r.leaf)) 19 = if r.x < ntops (x.recs.getD f []) then topAt (x.recs.getD f []) r.x else padN 19
  y1 : x.p ≠ 1 → po / 2 ^ 1024 % 2 ^ 1024 = 0
  nums : s.cap ≤ s.w ∧ s.w < 2 ^ 51 ∧ s.lmax < 2 ^ 56 ∧ s.tm % 2 = 1 ∧ s.acc = s.pe ^^^ (if x.g = 0 then 0 else s.acc') ∧ (s.on = false → s.ps = 0)
  len : [s.Y, s.uw, s.k, z.ke, z.nu].map List.length = [48, 64, 32, 32, 32] ∧ ∀ t < 4, (z.sib t).length = 64
  seat : s.on = true → upAt s.ps z.sib (H (two 2 0 (H (vkc s.Y)) s.uw)) 4 = s.rt
  pc : le 112 (po / 2 ^ 13568) = lk hm s.k s.Y
  sealed : le 32 (po / 2 ^ 3072) = z.nu ∧ po / 2 ^ 13504 % 2 ^ 64 = 0 ∧
    ∀ n < 10176, po.testBit (3328 + n) = (stream (two 22 1 z.ke z.nu) n ^^ (cat (sw c w s z)).testBit n)
/-- The rows that hold the cells X, and m elsewhere. -/
noncomputable def Tables.rowsOf (T : Tables) (X : Cel → ℕ → F2) (m : Fin T.nw → Fin 64 → F2[X]) (j : Fin T.nw) (b : Fin 64) : F2[X] :=
  (T.cel j b).elim (m j b) fun c => ∑ i ∈ Finset.range 1624, C (X c (ie i)) * (Xp i).map (algebraMap F2 F2)
/-- The fill is a witness, whatever lies outside the cells (proved as rowsFill). -/
def RowsBack : Prop := ∀ (T : Tables) (k : T.Ok) c hm x po w s z (m : Fin T.nw → Fin 64 → F2[X]), T.full hm = true →
  Stmt.Fits {x with stub := zero 420} → x.pid = c.pid → x.K = T.K → RelFull c hm x po w s z →
  (Tables.inner x po k).Wit (T.rowsOf (cellOf (fill T.K c x po w s z)) m)
end ByteValidator
