import Validator.ValidatorParts.Census
import Validator.Aes
/-! The second census: plans, caps, accounts, the seat, AES rows, the link by hm. -/
namespace ByteValidator
open Src Row
/-- A byte as eight sums of row bits. -/
abbrev SB := Nat → List Atom
def SB.add (a b : SB) : SB := fun u => a u ++ b u
def SB.cst (c : Byte) : SB := kat c.1
def SB.x2 (a : SB) : SB := fun u => (if u = 0 then [] else a (u - 1)) ++ if Nat.testBit 27 u then a 7 else []
def SB.aff (y : SB) : SB := fun u => y u ++ (y ((u + 4) % 8) ++ (y ((u + 5) % 8) ++ (y ((u + 6) % 8) ++ (y ((u + 7) % 8) ++ kat 0x63 u))))
def ar (n : Nat) : Row := cell 0 n 0 1 false
/-- Bit u in lane z; bits in a row; a box's output; byte i of round key r; the place of byte i of block j. -/
def lnB (n z : Nat) : SB := fun u => [(ar n, 64 * u + z)]
def seqB (n s : Nat) : SB := fun u => [(ar n, s + u)]
def sbO (n z : Nat) : SB := (lnB n (512 + z)).aff
def rkB (r i : Nat) : SB := if r < 2 then seqB 59 (128 * r + 8 * i) else seqB (2 * r - 2) (1024 + 8 * i)
def zOf (j i : Nat) : Nat := 16 * (i % 4) + 4 * (i / 4) + j % 4
def kcolB (r : Nat) (t : SB) (w : Nat) : Nat → SB
  | 0 => (rkB r w).add t
  | c + 1 => (rkB r (4 * (c + 1) + w)).add (kcolB r t w c)
def subB8 (r j i : Nat) : SB := sbO (2 * r + j / 4) (zOf j ((i + 4 * (i % 4)) % 16))
def stB (r j i : Nat) : SB := if r = 14 then seqB 59 (256 + 128 * j + 8 * i) else lnB (2 * r + j / 4) (zOf j i)
def keyF (r i : Nat) : List SB := [(lnB 28 (4 * r + i % 4)).add (rkB (r + 1) (12 + (i % 4 + 1 - r % 2) % 4)), (rkB (r + 2) i).add (kcolB r
  ((sbO 28 (4 * r + i % 4)).add (.cst (Fin.ofNat 256 (if i % 4 = 0 ∧ r % 2 = 0 then 2 ^ (r / 2) else 0)))) (i % 4) (i / 4))]
def rndF (r j i : Nat) : SB := let g := fun d => subB8 r j (i / 4 * 4 + (i + d) % 4)
  (stB (r + 1) j i).add ((rkB (r + 1) i).add (if r = 13 then subB8 r j i else ((g 0).add (g 1)).x2.add ((g 1).add ((g 2).add (g 3)))))
def fstF (j i : Nat) : SB := (stB 0 j i).add ((rkB 0 i).add (.cst (blk j)[i]!))
/-- The images of the bits of Y in word j of the port; bit b of that word. -/
def hmM (hm : Str) (j : Nat) : V := let h := tab 3 fun i => phi (F.word hm (i + j)); tab 384 fun n => phiInv (h[n / 128]! * ZE[n % 128]!)
def pcF (M : V) (j b : Nat) : List Atom := (ar 59, 256 + 128 * j + b) :: (port, 128 * (106 + j) + b) ::
  ((List.range 384).filter (M[·]!.bit b)).map fun n => (bx 0 3, 512 + n)
def placeF (d : Nat) : List Atom := (bx 2 3, 528 + d) :: ((List.range 16).filter fun n => (n + 16).testBit d).map fun n => (bx 2 3, 512 + n)
def seatF (j x : Nat) : List Fact := [(512, [cp (an j) 0, bc (bx 2 3) (528 + j)]), (512, [cp (an j) 512, cp (bx x 0) 1088, cp (bx (3 + j) 3) 512]),
  (512, [cp (bx (3 + j) 0) 0, cp (bx x 0) 1088, cp (an j) 1024]), (512, [cp (bx (3 + j) 0) 512, cp (bx (3 + j) 3) 512, cp (an j) 1024]),
  tag (3 + j) 31 (2 * 2 ^ 40 + (j + 1))]
def akF (o : Nat) : List Fact := [(256, [cp (bx o 0) 256]), rlnk o 512 2, tag o 3 0, rlnk (o + 2) 0 o]
def keyG : List Fact := [(64, [cp (bx 0 0) 0, k 1]), cpy 384 (bx 0 0) 64 (bx 0 3) 512, (576, [cp (bx 0 0) 448]), tag 0 1 56, rlnk 1 0 0, tag 1 2 0,
  (48, [cp (bx 2 0) 1040, k 0x9FF801000000]), (512, [cp (an 4) 0, bc (bx 2 3) 532]), (512, [cp (an 4) 512, cp (bx 6 0) 1088, cp (bx 2 0) 0]),
  (512, [cp (an 4) 1024])]
def feF : List Fact := [cpy 128 (an 13) 0 pub 3840, cpy 128 (an 13) 128 pub 3840, cpy 128 (an 13) 256 pub 3840, cpy 128 (an 13) 384 pub 3840,
  cpy 512 (an 13) 512 (bx 105 0) 0, cpy 512 (bx 107 0) 0 (an 13) 1024, (13, [cp (bx 107 0) 563]), (8, [cp (bx 107 0) 632]), (8, [cp (bx 107 0) 696]),
  (320, [cp (bx 107 0) 704]), tag 107 15 0, rlnk 108 0 107, rlnk 113 512 2, rlnk 114 512 2, tag 114 14 3, rlnk 112 512 114,
  (160, [cp (bx 111 0) 352]), (160, [cp (bx 112 0) 352]), (64, sm 15 128 ++ [cut (bx 107 0) 576 56]), (64, sm 15 256 ++ [cut (bx 107 0) 640 56])]
def stepF : List Fact := [cpy 32 (an 14) 0 pub 4096, (16, [cp (an 14) 512, cp (bx 112 0) 320, cp pub 4160]),
  (16, [cp (an 14) 528, cp (bx 112 0) 336, cp (bx 2 0) 1024, cp pub 4176]),
  cpy 16 (an 14) 64 (bx 2 3) 512, cpy 16 (an 14) 80 (bx 2 3) 512, (16, [cp (an 14) 96, bc (bx 2 3) 532]), (16, [cp (an 14) 576, pre (bx 2 3) 512]),
  (16, [cp (an 14) 592, cp (bx 112 0) 320, cp (an 14) 1024]),
  (16, [cp (an 14) 608, cp (bx 112 0) 336, cut (bx 112 0) 337 15, cp (an 14) 1040, cut (an 14) 1041 15]),
  cpy 17 (an 14) 128 pub 3968, (16, [cp (an 14) 640, cp (bx 112 0) 336, cp pub 4032]), (1, [cp (an 14) 656, cp (bx 2 3) 532, cp pub 4048]),
  (16, [cp (bx 111 0) 320, cp (bx 2 3) 512, cp (an 14) 1024, cp (bx 112 0) 320]), (16, [cp (bx 111 0) 336, cp (an 14) 1120, cp (an 14) 1040, cp (bx 112 0) 336]),
  (32, [cp (an 14) 1088]), (17, [cp (an 14) 1152])]
def factsSeat : List Fact := keyG ++ (feF ++ (stepF ++ (akF 7 ++ (akF 56 ++ (seatF 0 1 ++ (seatF 1 3 ++ (seatF 2 4 ++ (seatF 3 5 ++
  (ad 15 128 [cp pub 3072] [cut (bx 107 3) 512 56] ++ ad 15 256 [cp pub 3200] [cut (bx 107 3) 640 56])))))))))
def akey : Atom → Nat
  | (cell _ a i s _, n) => 16384 * (128 * a + 4 * i + s + 1) + n
  | (_, n) => n
def pairs : List Atom → Bool
  | a :: b :: r => a = b && pairs r
  | l => l.isEmpty
namespace Tables
variable (T : Tables) (m : Std.HashMap Row (List (Nat × Piece)))
/-- The sum l is, up to order and pairs, a bit of an equation. -/
def yhas (l : List Atom) : Bool := let r := l.headD (one, 0)
  (m.getD r.1 []).any fun z => (z.2.s ≤ r.2 && r.2 < z.2.s + z.2.n) && (z.1 < T.ne && z.2.d + (r.2 - z.2.s) < 128 &&
    pairs ((T.xat T.E[z.1]! (z.2.d + (r.2 - z.2.s)) ++ l).mergeSort fun a b => akey a ≤ akey b))
def bhas (f : SB) : Bool := Nat.all 8 fun u _ => T.yhas m (f u)
def gate8 (p : Nat) : Bool := (T.lc 1 0 (2 + p)).T = [⟨0, 1, 26 + p, 0⟩] && (T.lc 1 0 (2 + p)).L = [] && (T.lc 1 0 (2 + p)).C = 0
def censusFacts (hm : Str) : Bool := let m := T.cands
  (T.gate8 0 && T.gate8 1 && factsSeat.all (T.xhas m) && Nat.all 5 fun d _ => T.yhas m (placeF d)) &&
  (Nat.all 16 fun i _ => (Nat.all 13 fun r _ => (keyF r i).all (T.bhas m)) && Nat.all 7 fun j _ => T.bhas m (fstF j i) && Nat.all 14 fun r _ => T.bhas m (rndF r j i)) &&
  Nat.all 7 fun j _ => let M := hmM hm j; Nat.all 128 fun b _ => T.yhas m (pcF M j b)
end Tables
end ByteValidator
