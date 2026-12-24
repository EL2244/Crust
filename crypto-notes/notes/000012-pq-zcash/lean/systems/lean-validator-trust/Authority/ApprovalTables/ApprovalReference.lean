import Validator.ValidatorParts.Ref
import Validator.ValidatorParts.LagrangeHelpers
/-! The reference rows of the approval in the pair program, and V's test of the file against them. -/
namespace ByteValidator
namespace ApprovalRefRows
open ReferenceRows Ex
def a2 (k : Nat) : Ex := pub (4 * k + 2)
def a5 (k : Nat) : Ex := pub (4 * k + 3)
/-- n symbols from number r on, as one element. -/
def pack (s r n : Nat) : Ex := .sum n fun j => cst KA[j]! * sy4 s (r + j)
def ZF : Array V := tab 16 fun j => ZE.map (·.frob j)
def prow (c k : Nat) : List Ex := rng 4 fun i => [view XB [ol c (2 * i), il (c + 1) (2 * i)] [ol c (2 * i + 1), il (c + 1) (2 * i + 1)] +
  a2 k * view XB [il (c + 1) (2 * i), il (c + 1) (8 + 2 * i)] [il (c + 1) (2 * i + 1), il (c + 1) (8 + (2 * i + 1))]]
/-! Calls from c on: column q at 7q (3 calls, 4 nodes), rt 259, c_1 290, m_2 291, c_2 336, m_3 337, c_3 350. -/
variable (c : Nat)
def cl (i : Nat) : Nat := c + [290, 336, 350][i]!
def col (j : Nat) : Ex := let s := c + 7 * (j / 5); let e := j % 5
  if e < 4 then pack s (151 + 8 * e) (min 8 (26 - 8 * e)) else pack s 143 8 + a2 (1364 + j / 5) * pack s 135 8
def msg : Ex := Ex.sum 37 (fun q => .sum 151 fun r => sy4 (c + 7 * q) r * a5 (256 * q + r)) +
  .sum 5 fun e => .sum (if e < 4 then 69 else 101) fun i =>
    (if e < 4 then pack (c + 291) (26 * i + 8 * e) (min 8 (26 - 8 * e)) else ReferenceRows.wd ZE (c + 337) (2 + i)) * a5 (256 * (40 + e) + i)
def m2 (i : Nat) : Ex := ReferenceRows.wd ZE (c + 291) (2 + i)
def fr (i j : Nat) : Ex := ReferenceRows.wd ZF[j]! (c + 291) (2 + i)
def checks : List Ex := rng 4 (fun s => [m2 c (361 + s) + .sum 2 fun j => fr c (225 + 34 * s + j) (8 * j),
    m2 c (365 + s) + .sum 16 fun j => fr c (227 + 34 * s + j) j,
    m2 c (369 + s) + Ex.sum 16 (fun j => fr c (243 + 34 * s + j) j) + .sum 7 fun i => a2 (1200 + 7 * s + i) * ReferenceRows.wd ZE (c + 259) i]) ++
  ((ReferenceRows.wd ZE (c + 337) (2 + 31) + a2 15 + .sum 136 fun i => a2 (1228 + i) * m2 c (225 + i)) ::
  rng 7 fun z => let L := lag (wt z) 4
    [Ex.sum 4 (fun i => cst L[i]! * m2 c (361 + i)) * Ex.sum 4 (fun i => cst L[i]! * m2 c (365 + i)) + m2 c (369 + z)])
/-- The rows from number 185 on, all but the last (msg). -/
def rest : List Ex := rng 37 (fun q => view (msk fun b => 16 ≤ b && b < 64) (bl (c + 7 * q) 48) [] ::
    rng 4 fun l => prow (c + 7 * q + 2 + l) (16 + 4 * q + l)) ++
  (rng 37 (fun q => rng 4 fun k => [out XB (c + 7 * q + 2 + 4) k + .sum 28 fun j => a2 (164 + 28 * q + j) * ReferenceRows.wd XB (c + 259) (7 + 4 * (q + j) + k)]) ++
  ((view XB [il (c + 290) 16] [] + cst (.ofNat 0x9ff0000100000000) + a2 14) :: (rng 2 (fun k => [ReferenceRows.wd XB (c + 290) (2 + k) + a2 (12 + k)]) ++
  (rng 3 (fun i => rng 4 fun k => [out (msk (· < 480 - 128 * k)) (cl c i) k + a2 (4 * i + k)]) ++
  (ReferenceRows.wd (tab 128 fun b => if 32 ≤ b then F.xb (b - 32) else 0) (c + 291) 226 :: checks c)))))
def rows : List Ex := (List.range 185).map (col c) ++ rest c
/-- Lanes j .. 15 of the last block are 0, lane 16 is p. -/
def fill (s n j : Nat) (p : UInt64) : List Lk := (io s n 16, 0, p) :: rng (16 - j) fun l => [(io s n (j + l), 0, 0)]
def copy (s t j n : Nat) : List Lk := rng n fun l => [([il s l, il t (j + l)], 0, 0)]
/-- g is the first call of the group's rt. -/
def links (g : Nat) : List Lk := rng 37 (fun q => seg (c + 7 * q) 2 ++ rng 4 fun l => seg (c + 7 * q + 2 + l + 1) 0) ++
  (seg (c + 259) 30 ++ (caps (c + 290) 0 ++ (link (c + 290) 8 (c + 259 + 30) ++ (seg (c + 291) 44 ++ (seg (c + 336) 0 ++ (link (c + 336) 8 (c + 291 + 44) ++
  (seg (c + 337) 12 ++ (seg (c + 350) 0 ++ (link (c + 350) 8 (c + 337 + 12) ++ copy g (c + 259) 0 14)))))))))
/-- The other fixed rows: tags, zero fill, chains, copies of m. Tested; the theorems do not use them. -/
def more : List Lk := rng 37 (fun q => fill (c + 7 * q) 2 15 0x9fe0000000000000 ++
    rng 4 fun l => fill (c + 7 * q + 3 + l) 0 16 (0x9fe8000000000001 + .ofNat l)) ++
  fill (c + 259) 30 16 0x9ff8050000000000 ++ fill (c + 291) 44 8 0x9ff8060000000002 ++ fill (c + 337) 12 2 0x9ff8060000000003 ++
  fill (c + 336) 0 16 0x9ff0000200000000 ++ fill (c + 350) 0 16 0x9ff0000300000000 ++ link (c + 336) 0 (c + 290) ++ link (c + 350) 0 (c + 336) ++
  copy (c + 291) (c + 290) 4 4 ++ copy (c + 337) (c + 290) 4 4
end ApprovalRefRows
/-- The approval's first call. -/
def Tables.ca (T : Tables) : Nat := ReferenceRows.cl T 6 + 10
namespace PFile
variable (P : PFile) (fw fa : Nat) (T : Tables)
def agreeA (x : Nat → Nat → F) (w : Nat → F) : Bool := let a := P.vals fw x w
  ((ApprovalRefRows.rows T.ca).zipIdx fa).all (fun z => a[P.az[z.2]!]! == z.1.ev x w) && lsum P.ones (fun i => a[P.az[i]!]!) == (ApprovalRefRows.msg T.ca).ev x w
def fixedA : Bool := (T.ca + 351 ≤ P.ncall && P.linked (ApprovalRefRows.more T.ca)) && P.linked (ApprovalRefRows.links T.ca (ReferenceRows.h0 T + 4)) &&
  (P.degs fw).all (· ≤ 8) && (ApprovalRefRows.msg T.ca).deg ≤ 8 && ((ApprovalRefRows.rows T.ca).zipIdx fa).all fun z => z.2 < P.az.size && !P.one z.2 && z.1.deg ≤ 8
end PFile
def cut1 (w : Nat → F) (k : Nat) : F := if k % 4 = 1 then 0 else w k
def PFile.selfTestA (P : PFile) (fw fa : Nat) (T : Tables) (r : Coin) : Bool := P.fixedA fw fa T && P.agreeA fw fa T (xR r) (cut1 (wR r))
end ByteValidator
