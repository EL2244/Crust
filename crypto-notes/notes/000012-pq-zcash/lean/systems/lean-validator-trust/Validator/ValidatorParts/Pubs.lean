import Validator.ValidatorParts.Tab
import Validator.ValidatorParts.Stmt
/-! The public side of the rows: 33 words of 16 bytes, and the words on the one-hot bits of reads. -/
namespace ByteValidator
def Stmt.pubs (x : Stmt) : Str := [zf 32 x.pid, 0 :: x.pid, x.al, x.id, zf 64 x.cm0, zf 64 x.cm1, x.rt, le 16 x.e, le 16 (x.e + 1), le 16 x.fee,
  le 16 x.l, le 16 x.vp, le 16 x.vn, le 16 (x.n + 4096 * x.g), le 16 (x.n + 4096 * if x.g = 0 then (x.n + 1) / 2 - 1 else x.g - 1),
  le 16 (if x.g = 0 then 2 ^ 128 - 1 else 0), le 16 ((if x.g = 0 then 65535 else 0) + if x.R ≤ x.g then 65536 else 0),
  le 16 (if x.g = 0 then 2 ^ 32 - 1 else 0)].flatten
/-- e0 + top i of file f (the root of pads past the live tops; from file e on, the one top e0). -/
def Tables.tw (T : Tables) (x : Stmt) (f i : Nat) : Nat := T.e0 ^^^
  if f < x.e then val (if i < ntops (x.recs.getD f []) then topAt (x.recs.getD f []) i else padN 19) else if i = 0 then T.e0 else val (padN 19)
end ByteValidator
