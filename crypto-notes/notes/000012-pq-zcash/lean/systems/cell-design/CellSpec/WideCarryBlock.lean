import BlakeMatrices.Spec
/-! The carry block of wide shapes on 32-bit words: the list of (A v, B v, C v). -/
namespace Wide
open BlakeCompression Bits
abbrev R3 := W × W × W
def ad (x y o : W) : W := x ^^^ o <<< 1 ^^^ y
def row (x y o : W) : R3 := (x ^^^ o <<< 1, y ^^^ o <<< 1, o ^^^ o <<< 1)
def hg (p : List W × List R3) (a b c d : Nat) (m : W) (n1 n2 : Nat) (o0 o1 o2 : W) : List W × List R3 :=
  let s := p.1; let t := ad (rd s a) (rd s b) o0; let s1 := s.set a (ad t m o1); let s2 := s1.set d ((rd s1 d ^^^ rd s1 a).rotateRight n1)
  let s3 := s2.set c (ad (rd s2 c) (rd s2 d) o2)
  (s3.set b ((rd s3 b ^^^ rd s3 c).rotateRight n2), row (rd s2 c) (rd s2 d) o2 :: row t m o1 :: row (rd s a) (rd s b) o0 :: p.2)
def gW (p : List W × List R3) (a b c d : Nat) (x y : W) (o : Nat → W) := hg (hg p a b c d x 16 12 (o 0) (o 1) (o 2)) a b c d y 8 7 (o 3) (o 4) (o 5)
variable (z : Nat → BitVec 64)
def car (h c j : Nat) : W := half z (4 * (if 6 * h + j = 83 then 94 else 6 * h + j) + c)
def roundW (p : List W × List R3) (m : List W) (h : Nat) :=
  let p := gW p 0 4 8 12 (rd m 0) (rd m 1) (car z h 0); let p := gW p 1 5 9 13 (rd m 2) (rd m 3) (car z h 1)
  let p := gW p 2 6 10 14 (rd m 4) (rd m 5) (car z h 2); let p := gW p 3 7 11 15 (rd m 6) (rd m 7) (car z h 3)
  let p := gW p 0 5 10 15 (rd m 8) (rd m 9) (car z (h + 1) 0); let p := gW p 1 6 11 12 (rd m 10) (rd m 11) (car z (h + 1) 1)
  let p := gW p 2 7 8 13 (rd m 12) (rd m 13) (car z (h + 1) 2); gW p 3 4 9 14 (rd m 14) (rd m 15) (car z (h + 1) 3)
def roundsW : Nat → Nat → List W × List R3 → List W → List W × List R3
  | 0, _, p, _ => p
  | n+1, h, p, m => roundsW n (h + 2) (roundW z p m h) (permute m)
def ivW (i : Nat) : W := if (z 167).getLsbD 56 then rd IV i else 0
def fin := roundsW z 7 0 (halves z 352 8 ++ [ivW z 0, ivW z 1, ivW z 2, ivW z 3, half z 332, half z 333, half z 334 &&& 0xff#32, half z 335 &&& 0xff#32], []) (halves z 336 16)
def outR (i : Nat) : W := half z (368 + i) ^^^ (rd (fin z).1 i ^^^ rd (fin z).1 (i + 8))
def hiR (i : Nat) : W := half z (380 + i) ^^^ (half z (352 + i) ^^^ rd (fin z).1 (i + 8))
def selA (u : Nat) : BitVec 64 := if (z 167).getLsbD (57 + u / 2) then .allOnes 64 else 0
def selB (u : Nat) : BitVec 64 := z (180 + u % 4) ^^^ z (if u < 4 then 176 + u else 164 + u)
def Sat : Prop := (∀ r ∈ (fin z).2, r.1 &&& r.2.1 = r.2.2) ∧ (∀ u < 12, selA z u &&& selB z u = 0) ∧ ∀ i < 8, outR z i = 0 ∧ hiR z i = 0
end Wide
