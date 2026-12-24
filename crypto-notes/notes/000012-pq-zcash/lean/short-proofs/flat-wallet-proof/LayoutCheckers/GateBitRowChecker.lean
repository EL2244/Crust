import LayoutCheckers.GateBitDumpRelation
import LayoutCheckers.BaseLayoutChecker
/-! The checker with rows as polynomials of degree 2 mod be² = be, up to scalars. -/
namespace LayoutChecks
open TowerField RowChecker CompiledCircuits
section
variable (o : Nat) (ib : Nat → Bool)
/-- the monomial x_i x_j as the key 2^31 i + j -/
def mono (i j : Nat) : Nat := if i = o then 2147483648 * o + j else if j = o ∨ i = j ∧ ib i then 2147483648 * o + i else if i ≤ j then 2147483648 * i + j else 2147483648 * j + i
def pol (r : Row) : Lc := norm (r.ps.flatMap (fun p => let b := norm p.2; (norm p.1).flatMap fun x => b.map fun y => (mono o ib x.1 y.1, fmul x.2 y.2)) ++ r.c.map fun x => (2147483648 * o + x.1, x.2))
def small (n : Nat) (r : Row) : Bool := r.ps.all (fun p => p.1.all (·.1 < n) && p.2.all (·.1 < n)) && r.c.all (·.1 < n)
def invU (a : UInt64) : UInt64 := (63).repeat (fun s : UInt64 × UInt64 => let t := kU s.1 s.1; (t, kU s.2 t)) (a, 1) |>.2
def lead (p : Lc) : K := match p with
  | [] => 1#64
  | e :: _ => if e.2.c0 = 1#64 then 1#64 else (invU ⟨e.2.c0⟩).toBitVec
def canon (p : Lc) : Row := ⟨[], scale (kT (lead p)) p⟩
def inK (R : Array Row) (i : Idx) (p : Lc) : Bool := lead p ≠ 0#64 && let c := canon p; R[i.find c]? = some c
def hasB (k : Lc → Bool) (r : Row) : Bool := small 2147483648 r && let p := pol o ib r; let a := cp T.c1 p; let b := cp T.c2 p
  k (cp T.c0 p) && if k a then k b || k (norm (a ++ b)) else k b && k (norm (a ++ b))
/-- variable i at the values x: the constant (o, x_i) if x gives it a value, else (i, one) -/
def sbv (x : List (Nat × K)) (i : Nat) : Nat × T := match x.lookup i with
  | some c => (o, kT c)
  | none => (i, one)
def sbs (x : List (Nat × K)) (p : Lc) : Lc := norm (p.map fun e => let a := sbv o x (e.1 / 2147483648); let b := sbv o x (e.1 % 2147483648)
  (if a.1 = o then 2147483648 * o + b.1 else if b.1 = o ∧ a.1 < 2147483648 then 2147483648 * o + a.1 else 2147483648 * a.1 + b.1, fmul e.2 (fmul a.2 b.2)))
end
def asg : List (Nat × K × K) → List (List (Nat × K))
  | [] => [[]]
  | e :: l => (asg l).flatMap fun x => [(e.1, e.2.1) :: x, (e.1, e.2.2) :: x]
variable (b : ByteArray) (B : DB) (Cn : Nat) (ib : Nat → Bool)
def co3 (p : Lc) : List Row := ([cp T.c0 p, cp T.c1 p, cp T.c2 p].filter (· ≠ [])).map canon
def tabB : Array Row := let d := B.d; let n := 2 ^ d.NI; let A := buckets d.kb (132 * n) d.rows; let o := 1024 * Cn
  (⟨[], []⟩ :: ((List.range n).flatMap fun I => (instB b B (fun k sl I => (A.getD (key d.kb k sl I) []).flatMap (atF d.kb k sl I)) I).flatMap fun r =>
      if small 2147483648 r then co3 (pol o ib r) else []) ++
    B.LW.flatMap fun q => (List.range (cps B q)).flatMap fun y => let r := gRow B q y; let p := pol o ib r
      ((List.range 3).filter fun t => q[33 + t]! ≠ 0 ∧ q[30 + t]! + 1024 * y < 2 ^ 30 ∧ small (2 ^ 30) r).map fun t =>
        canon (norm ((2147483648 * o + (q[30 + t]! + 1024 * y), one) :: scale (kT (.ofNat 64 q[33 + t]!)) (cp (co t) p)))).toArray
variable (D : Nat → List (Nat × K)) (H : Nat → HB)
/-- vs = words with two values; Q = polynomials of the table -/
def muxB (sel : Bool) (has : Row → Bool) (W : Nat → Lc) (I : Nat) (vs : List (Nat × K × K)) (Q : List Lc) : Bool :=
  let z := fun j => kl (D (256 * I + j)); let o := 1024 * Cn
  vs.all (fun e => has ⟨[([(e.1, one), (o, kT e.2.1)], [(e.1, one), (o, kT e.2.2)])], []⟩) && (List.range 4).all (fun t => !sel || has ⟨[], W (64 + t) ++ []⟩) &&
  small 2147483648 ⟨[], z 167⟩ && (asg vs).all fun x => let Q := Q.map fun q => canon (sbs o x q)
    Q.contains ⟨[], [(2147483648 * o + o, one)]⟩ ||
    let eq := fun a b => has ⟨[], a ++ b⟩ || (small 2147483648 ⟨[], a ++ b⟩ && let p := sbs o x (pol o ib ⟨[], a ++ b⟩); p = [] || lead p ≠ 0#64 && Q.contains (canon p))
    let p := sbs o x (pol o ib ⟨[], z 167⟩); let l0 := (lcv (fun _ => 1#64) (p.filter (·.1 = 2147483648 * o + o))).c0
    p.all (fun e => e.1 = 2147483648 * o + o || e.1 / 2147483648 = o && ib (e.1 % 2147483648) && e.2.c0 >>> 57 = 0#64) &&
    eq (W 57) ((o, kT (l0 &&& ~~~ msk)) :: z 167) && (!l0.getLsbD 63 || (List.range 4).all fun t => eq (z (180 + t)) (var (OB I (4 + t)))) &&
    (List.range 12).all fun u => !l0.getLsbD (57 + u / 2) || eq (z (180 + u % 4)) (z (inW u))
def blkB (sel : Bool) (has : Row → Bool) (W : Nat → Lc) (I : Nat) (mx : Unit → Bool) : Bool :=
  let h := H I; let z := fun j => kl (D (256 * I + j)); let eq := fun a b => has ⟨[], a ++ b⟩
  let rd := fun a n => (List.range' a n).all fun j => eq (z j) (W (vwd (j - 122)))
  (!h.ad || rd 188 5) && if h.m = 0 then eq (z 167) [] else
    rd 166 1 && rd 168 12 && (List.range 4).all (fun t => eq (z (184 + t)) (var (OB I t))) &&
    if h.m = 1 then sel && rd 167 1 && rd 180 4 && (List.range 4).all fun t => eq (var (OB I (4 + t))) [] else mx ()
def isBit (A : Array (List Nat)) (f : Nat → Nat) (i : Nat) : Bool := i < 2 ^ 30 && (A[f i]?.any fun q => q[3]! = i)
/-- f, vs, Q, D, H are untrusted -/
def leB (c : ByteArray) (id : Nat) (f : Nat → Nat) (vs : Nat → List (Nat × K × K)) (Q : Array Row → Nat → List Nat) : Bool :=
  let B := parseB b; let d := B.d; let ib := isBit B.BT.toArray f; let R := tabB b B Cn ib; let has := hasB (1024 * Cn) ib (inK R (index R)); let Q := Q R
  let A1 := bkt d.NB (· % 65536) d.RF; let A2 := bkt d.NB (·.1 % 65536) d.CN; let A3 := bkt d.NB (·[0]!) B.RB; let eq := fun a b => has ⟨[], a ++ b⟩
  exactB b && decide (wd c 2 = wd c 1 + d.NB ∧ d.NB ≤ 2 ^ d.NI ∧ Cn < 65536) && d.RF.all (· >>> 40 < 1024) && B.RB.all (·[3]! < 2 ^ 30) &&
    eq (kl (D 168)) (var (1024 * Cn)) && eq (kl (D 173)) [(1024 * Cn, kT (.ofNat 64 id))] &&
    (List.range 4).all (fun i => eq (kl (D (169 + i))) (G d 3 i 0) && (G d 3 i 0).all (·.1 < 2 ^ 30)) &&
    (rowsG (glueC c)).all (fun r => r.ps.all (fun p => nofree H p.1 && nofree H p.2) && nofree H r.c && has (subR D r)) &&
    (List.range d.NB).all fun I => let W := WB { B with d := dI d A1 A2 I, RB := A3.getD I [] } Cn I
      blkB D H B.sel has W I fun _ => muxB Cn ib D B.sel has W I (vs I) ((Q I).map fun k => (R.getD k ⟨[], []⟩).c)
end LayoutChecks
