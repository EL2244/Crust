import CommitFirst.CarryUniquenessTest
/-! The carry half: a test that carry words are cells of their own, forced constants, or shared by equal keys. -/
set_option autoImplicit false
namespace CommitFirst
open TowerField RowChecker CompiledCircuits LayoutChecks
variable (b : ByteArray) (d : Dp)
def propF (n : Nat) (L : List Fa) (P : List (Nat × K)) : Kn := L.foldl stepK
  ((P.flatMap fun e => (List.range 64).map fun i => (64 * (e.1 - 122) + i, e.2.getLsbD i)).foldl (fun k e => k.setIfInBounds e.1 (some e.2)) (.replicate n none))
@[irreducible] def span (a n : Nat) : Nat := 2 ^ a * (2 ^ n - 1)
def fcs (a : Array Nat) (l : List Nat) : List Fa := l.map fun p => (factF b d a p, 22785 + p)
def fm (a : Array Nat) (k p : Nat) : Nat := nmF a (dg b d 0 k p) ^^^ nmF a (dg b d 0 3 p)
/-- the adder's rows, the switch of the second half, the rows that do not read the adder's words, the carries of the key -/
def grOk (a : Array Nat) : Bool := let S := span 0 4224 + span 22784 10752; let D := span 3456 256; let A := adders.filter (· < 128)
  (List.range 64).all (fun z => let f := fun c => factF b d a (64 * c + z); decide (f 172 = (io 188 z ^^^ io 190 z, io 189 z ^^^ io 190 z, io 190 z ^^^ io 190 (z + 1)) ∧ f 173 = (io 188 z, io 189 z, io 192 z) ∧
    f 174 = (0, 0, 0) ∧ f 175 = (0, 0, 0) ∧ f 180 = (0, 0, if z = 0 then 0 else if z = 1 then io 190 0 ^^^ io 191 1 else io 191 z)) && (List.range 4).all fun t => fm b d a 0 (OPF (4 + t) z) = io 167 63 ∧ fm b d a 2 (OPF (4 + t) z) = 0) &&
  ((List.range 11520).all (fun p => p / 256 = 43 ∨ fm b d a 0 p &&& S = fm b d a 0 p ∧ fm b d a 2 p &&& S = fm b d a 2 p) && S >>> 40000 = 0 && (List.range 40000).all fun j => S.testBit j → j < 4224 ∨ 22784 ≤ j ∧ j < 33536) &&
  (tri (fcs b d a A) D && D >>> 40000 = 0 && (List.range 40000).all (fun j => D.testBit j → 3456 ≤ j ∧ j < 3712) && (List.range' 10304 128).all fun i => let x := wd b (d.o + i); x < 10752 → 0 < x ∧ x - 1 ∈ A)
variable (o m : Nat) (car : Nat → Bool) (own : Nat → Nat × Nat) (W : Nat → Nat → Lc)
def blkG (P : List (Nat × K)) (k : Kn) (I : Nat) : Bool := (List.range' 44 19).all (fun u => (W I u).all (!car ·.1)) &&
  if W I 57 = [] then (List.range 247).all fun u => 58 ≤ u ∧ u < 128 ∨ W I u = [] else
  P.all (fun e => (166 ≤ e.1 ∧ e.1 < 180) ∧ norm (W I (vwd (e.1 - 122)) ++ [(o, kT e.2)]) = []) && (List.range 163).all fun j => let l := W I (cw j); let x := l.headD (o, T.zero); let J := (own x.1).1
    if car x.1 then l = [(x.1, one)] ∧ (own x.1).2 = cw j ∧ (J = I ∨ 161 ≤ j ∧ J < m ∧ [52, 53, 54, 55].all fun u => norm (W I u ++ W J u) = []) else
    norm (l ++ [(o, kT x.2.c0)]) = [] ∧ (List.range 64).all fun z => wd b (d.o + (64 * j + z)) < 10752 → k.getD (22784 + wd b (d.o + (64 * j + z))) none = some (x.2.c0.getLsbD z)
/-- own, P, pa are advice -/
def cgOk (B : DB) (Cn : Nat) (P : Array (List (Nat × K))) (pa : Nat → Nat) : Bool := let d := B.d; let m := 2 ^ d.NI; let a := masksF b d (min (wd b d.DG[0]!) 100000); let F := fcs b d a adders; let R := P.map fun p => (p, propF 33536 F p)
  let A1 := bkt m (· % 65536) d.RF; let A2 := bkt m (·.1 % 65536) d.CN; let A3 := bkt m (·[0]!) B.RB
  !car (1024 * Cn) && grOk b d a && (List.range m).all fun I => let r := R.getD (pa I) ([], #[]); blkG b d (1024 * Cn) m car own (fun I => WB { B with d := dI d A1 A2 I, RB := A3.getD I [] } Cn I) r.1 r.2 I
end CommitFirst
