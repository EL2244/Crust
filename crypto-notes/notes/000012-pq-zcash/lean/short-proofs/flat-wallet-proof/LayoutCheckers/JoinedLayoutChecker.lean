import LayoutCheckers.CircuitIdAdmission
/-! Product leaf: one dump is tested against one circuit. Block I of the circuit is instance pi I, its public words are forms k..k+3. -/
namespace LayoutChecks
open TowerField RowChecker CompiledCircuits
section
variable (b : ByteArray) (Cn : Nat) (D : Nat → List (Nat × K)) (H : Nat → HB)
/-- pi, f, vs, Q, D, H are untrusted -/
def leC (c : ByteArray) (id k : Nat) (pi : Nat → Nat) (f : Nat → Nat) (vs : Nat → List (Nat × K × K)) (Q : Array Row → Nat → List Nat) : Bool :=
  let B := parseB b; let d := B.d; let ib := isBit B.BT.toArray f; let R := tabB b B Cn ib; let has := hasB (1024 * Cn) ib (inK R (index R)); let Q := Q R
  let A1 := bkt d.NB (· % 65536) d.RF; let A2 := bkt d.NB (·.1 % 65536) d.CN; let A3 := bkt d.NB (·[0]!) B.RB; let eq := fun a b => has ⟨[], a ++ b⟩
  exactB b && decide (d.NB ≤ 2 ^ d.NI ∧ Cn < 65536) && d.RF.all (· >>> 40 < 1024) && B.RB.all (·[3]! < 2 ^ 30) &&
    eq (kl (D 168)) (var (1024 * Cn)) && eq (kl (D 173)) [(1024 * Cn, kT (.ofNat 64 id))] &&
    (List.range 4).all (fun i => eq (kl (D (169 + i))) (G d 3 (k + i) 0) && (G d 3 (k + i) 0).all (·.1 < 2 ^ 30)) &&
    (rowsG (glueC c)).all (fun r => r.ps.all (fun p => nofree H p.1 && nofree H p.2) && nofree H r.c && has (subR D r)) &&
    (List.range (wd c 2 - wd c 1)).all fun I => let J := pi I; let W := WB { B with d := dI d A1 A2 J, RB := A3.getD J [] } Cn J
      decide (J < d.NB) && blkB (fun y => D (y + 256 * I - 256 * J)) (fun y => H (y + I - J)) B.sel has W J fun _ => muxB Cn ib (fun y => D (y + 256 * I - 256 * J)) B.sel has W J (vs I) ((Q I).map fun k => (R.getD k ⟨[], []⟩).c)
end
def msgC (h : List Nat) (lane : Nat) (c b : ByteArray) : List (List K) :=
  blks (h.getD · 0) 48 7 lane ++ (blks (wd c) (c.size / 8) 8 lane ++ (blks (wd b) (b.size / 8) 10 lane ++ blks ([b.size / 8].getD · 0) 1 0 lane))
def cidC (h : List Nat) (lane : Nat) (c b : ByteArray) : List K := (msgC h lane c b).foldl cidStep [0, 0, 0, 0]
/-- s = 30 header numbers; uniform positions at both levels -/
def hdC (s : List Nat) (c : ByteArray) : List Nat :=
  [0x434c46, s[0]!, s[1]!, s[3]!, 0, s[4]!, s[5]!, s[6]!, s[9]! - 3, c.size / 8, 24, s[7]!, 4, s[8]!, s[10]!, s[9]!, s[11]!, s[12]!, s[13]!,
   s[15]!, s[16]!, s[17]!, 0, s[19]!, s[20]!, s[21]!, s[22]!, s[23]!, s[24]!, s[14]!, s[2]! / 32, s[2]! % 32, s[18]! / 32, s[18]! % 32, s[25]!, s[26]!, s[27]!, s[28]!, s[29]!]
structure Hint where
  D : Nat → List (Nat × K)
  H : Nat → HB
  (pi f : Nat → Nat)
  vs : Nat → List (Nat × K × K)
  Q : Array RowChecker.Row → Nat → List Nat
/-- the leaf named cid (shape s, loaded circuit cj, dump b) proves circuit c, whose id word is id, on public words k..k+3 -/
def admitC (cid : List K) (s : List Nat) (cj b c : ByteArray) (id k : Nat) (h : Hint) : Bool :=
  cidC (hdC s cj) s[29]! cj b = cid && decide (k + 4 ≤ s[25]! ∧ wd c 0 = id) && leC b (cnOf s) h.D h.H c id k h.pi h.f h.vs h.Q &&
    gateOk b (parseB b).d (parseB b).sel && (gwf b (parseB b).d (parseB b).sel && wfB (parseB b) (cnOf s) (if 4 * s[4]! ≤ 2 * cnOf s + 2 then 2 else 4) s[25]!)
end LayoutChecks
