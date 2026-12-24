import Witness.OrderHints
import Witness.ApprovalFacts
/-! The facts about the heights that the kernel computes. -/
namespace ByteValidator.Order
open Src Row ApprovalTable.Closed
def table : List (List (List Run)) := runs%
def row (r : Nat) : List Run := (table.getD (r / 32) []).getD (r % 32) []
noncomputable section
def every {α} (p : α → Bool) (l : List α) : Bool := l.rec true fun a _ r => r && p a
def look (l : List Run) (x : Nat) : Run := l.rec ⟨0, 0, 0, 0, 0⟩ fun t _ r => bif Nat.ble t.a x && Nat.blt x t.e then t else r
def Run.at (t : Run) (x : Nat) : Nat := t.b + t.s * (x - t.a)
/-- The height and the part of bit number x. -/
def ht (x : Nat) : Nat := (look (row (x / 1600)) (x % 1600)).at (x % 1600)
def part (x : Nat) : Nat := (look (row (x / 1600)) (x % 1600)).p
def off (t : Run) (s e : Nat) : Bool := Nat.ble t.e s || Nat.ble e t.a
/-- The bits s .. e - 1 of r may be read, and stand below k. -/
def low (r : Row) (s e k : Nat) : Bool := Nat.blt 0 k && match r with
  | cell h a i t y => g0 (cell h a i t y, e - 1) && every (fun q => off q s e || Nat.blt (q.at (min e q.e - 1)) k) (row (8 * a + 2 * i + t))
  | _ => true
/-- The bits s .. e - 1 of r may be defined, belong to part p, and stand at k or above. -/
def high (r : Row) (s e p k : Nat) : Bool := match r with
  | cell h a i t y => let l := row (8 * a + 2 * i + t)
    (g0 (cell h a i t y, e - 1) && l.any fun q => Nat.ble q.a s && Nat.ble e q.e) && every (fun q => off q s e || (Nat.beq q.p p && Nat.ble k (q.at s))) l
  | _ => false
def hAt (r : Row) (s : Nat) : Nat := ht (aix (r, s))
def src (j n k : Nat) : Src → Bool
  | cp r s => low r (s + j) (s + n) k
  | cut r s m => low r (s + j) (s + min n m) k
  | bc r s => low r s (s + 1) k
  | pre r s => low r s (s + (n - 1)) k
  | nm _ _ => false
  | .k _ => Nat.blt 0 k
/-- Bits j .. n - 1 of fact p. -/
def piece (f : Fact) (p j n : Nat) : Bool := match f.2 with
  | cp r s :: l => let k := hAt r (s + j); high r (s + j) (s + n) p k && every (src j n k) l
  | _ => false
def fact (z : Fact × Nat) : Bool := piece z.1 z.2 0 z.1.1 || all (fun j => piece z.1 z.2 j (j + 1)) 0 z.1.1
/-- The same for the bytes of AES: 8 bits at distance 64, or in a row. -/
def lowL (n z k : Nat) : Bool := all (fun u => low (ar n) (64 * u + z) (64 * u + z + 1) k) 0 8
def highL (n z p k : Nat) : Bool := all (fun u => high (ar n) (64 * u + z) (64 * u + z + 1) p k) 0 8
def lowK (r i k : Nat) : Bool := if r < 2 then low (ar 59) (128 * r + 8 * i) (128 * r + 8 * i + 8) k else low (ar (2 * r - 2)) (1024 + 8 * i) (1024 + 8 * i + 8) k
def keyA (r c : Nat) : Bool := let k := hAt (ar 28) (4 * r + c); highL 28 (4 * r + c) 1000 k && lowK (r + 1) (12 + (c + 1 - r % 2) % 4) k
def keyB (r i : Nat) : Bool := let k := hAt (ar (2 * r + 2)) (1024 + 8 * i)
  high (ar (2 * r + 2)) (1024 + 8 * i) (1024 + 8 * i + 8) 1000 k && (lowL 28 (512 + (4 * r + i % 4)) k && all (fun c => lowK r (4 * c + i % 4) k) 0 4)
def first (j i : Nat) : Bool := let k := hAt (ar (j / 4)) (zOf j i); highL (j / 4) (zOf j i) 1000 k && lowK 0 i k
def round (r j i : Nat) : Bool := let k := if r = 13 then hAt (ar 59) (256 + 128 * j + 8 * i) else hAt (ar (2 * (r + 1) + j / 4)) (zOf j i)
  (if r = 13 then high (ar 59) (256 + 128 * j + 8 * i) (256 + 128 * j + 8 * i + 8) 1000 k else highL (2 * (r + 1) + j / 4) (zOf j i) 1000 k) &&
    (lowK (r + 1) i k && low (ar (2 * r + j / 4)) 512 1024 k)
def place : Bool := let k := hAt (bx 2 3) 528; high (bx 2 3) 528 533 1001 k && low (bx 2 3) 512 528 k
def outA (b : Nat) : Bool := let k := hAt (bx b 0) 1088; high (bx b 0) 1088 1600 1002 k && low (bx b 0) 0 1088 k
def outB (q : Nat) : Bool := let k := hAt (bx (118 + q) 3) 0; high (bx (118 + q) 3) 0 1600 1003 k && low (bx (118 + q) 0) 0 1600 k
def andA (r n : Nat) : Bool := let k := hAt (an r) (1024 + n)
  high (an r) (1024 + n) (1024 + n + 1) 1004 k && (low (an r) n (n + 1) k && low (an r) (512 + n) (512 + n + 1) k)
def invA (n : Nat) : Bool := let k := hAt (ar (n / 64)) (512 + n % 64); highL (n / 64) (512 + n % 64) 1005 k && lowL (n / 64) (n % 64) k
end
theorem count : defF.length = 544 := by decide +kernel
theorem facts (q : Nat) (h : q < 17) : every fact ((defF.zipIdx.drop (32 * q)).take 32) = true := by interval_cases q <;> decide +kernel
theorem keysA : all (fun n => keyA (n / 4) (n % 4)) 0 52 = true := by decide +kernel
theorem keysB : all (fun n => keyB (n / 16) (n % 16)) 0 208 = true := by decide +kernel
theorem firsts : all (fun n => first (n / 16) (n % 16)) 0 128 = true := by decide +kernel
theorem rounds (r : Nat) (h : r < 14) : all (fun n => round r (n / 16) (n % 16)) 0 (if r < 13 then 128 else 112) = true := by interval_cases r <;> decide +kernel
theorem places : place = true := by decide +kernel
theorem outsA : all outA 0 118 = true := by decide +kernel
theorem outsB : all outB 0 10 = true := by decide +kernel
theorem ands (r : Nat) (h : r < 29) : all (andA r) 0 512 = true := by interval_cases r <;> decide +kernel
theorem invs (n : Nat) (h : n < 30) : all invA (64 * n) 64 = true := by interval_cases n <;> decide +kernel
theorem small : all (fun r => every (fun q => Nat.blt (q.at q.e) 100000) (row r)) 0 512 = true := by decide +kernel
end ByteValidator.Order
