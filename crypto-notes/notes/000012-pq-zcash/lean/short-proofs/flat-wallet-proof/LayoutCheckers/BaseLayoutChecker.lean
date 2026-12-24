import LayoutCheckers.ExpandedCircuitRelation
/-! The checker that cells meeting the rows of the proof system give a witness of the circuit: circuit bytes c, dump b, untrusted hints. -/
namespace LayoutChecks
open TowerField RowChecker CompiledCircuits
def bkt {α} (n : Nat) (k : α → Nat) (l : List α) : Array (List α) := l.foldr (fun q a => a.modify (k q) (q :: ·)) (.replicate n [])
variable (d : Dp) (Cn : Nat)
def tabF : Array Row := let n := 2 ^ d.NI; let B := buckets d.kb (132 * n) d.rows
  (⟨[], []⟩ :: (List.range n).flatMap fun I => (instF (fun k sl I => (B.getD (key d.kb k sl I) []).flatMap (atF d.kb k sl I)) I).flatMap parts).toArray
def dI (A : Array (List Nat)) (B : Array (List (Nat × Nat))) (I : Nat) : Dp := { d with RF := A.getD I [], CN := B.getD I [] }
/-- what the verifier's grouping and sets take for granted; cells lie below 2^40 -/
def wf (sel : Bool) : Bool := let C := 2 ^ d.kb; let ok := fun col row => col < Cn ∧ 4 ≤ row ∧ row < d.RD; let vw := fun u => u ≠ 63 ∧ u < if sel then 68 else 64
  d.NB ≤ 2 ^ d.NI ∧ Cn < 65536 ∧ d.RD ≤ 1024 ∧ Cn % C = 0 ∧ d.kb ≤ d.NI ∧
  d.RF.all (fun x => ok (x >>> 24 % 65536) (x >>> 40) ∧ vw (x / 65536 % 256) ∧ x % 65536 < d.NB) ∧ d.CN.all (fun x => vw (x.1 / 65536) ∧ x.1 % 65536 < d.NB) ∧
  (bkt d.NB (· % 65536) d.RF).all (·.Nodup) ∧ (bkt d.NB (·.1 % 65536) d.CN).all (·.Nodup) ∧
  d.rows.all fun q => q.I < 2 ^ d.NI ∧ (if q.kind < 3 then q.slot < (if q.kind < 2 then 38 else 44) else q.kind = 3 ∧ q.slot < 4 ∧ q.I = 0 ∧ !q.rep ∧ q.e.all fun x => x.2.2.2.drop 1 = [0, 0]) ∧
    (q.rep → q.I % C = 0) ∧ q.e.all fun x => (ok x.1 x.2.1 ∨ x.1 = Cn ∧ x.2.1 = 0 ∧ x.2.2.1 = 0) ∧ (x.2.2.1 = 1 → q.rep ∧ x.1 % C = 0)
/-- hint for a block: m = 0 off, 1 the block's rows, 2 LF = l0 + dl be; ad = the adder is read -/
structure HB where
  (m : Nat) (ad f : Bool) (l0 dl al bt : K)
  be : List (Nat × K)
deriving Inhabited
def kl (l : List (Nat × K)) : Lc := l.map fun e => (e.1, kT e.2)
variable (D : Nat → List (Nat × K)) (H : Nat → HB)
/-- C, CO, AND of a block whose adder is not read: computed, named in no row -/
def free (x : Nat) : Bool := !(H (x / 256)).ad && decide (190 ≤ x % 256 ∧ x % 256 < 193)
def sub (l : Lc) : Lc := l.flatMap fun e => scale e.2 (kl (D e.1))
def subR (r : Row) : Row := ⟨r.ps.map fun p => (sub D p.1, sub D p.2), sub D r.c⟩
def nofree (l : Lc) : Bool := l.all fun e => !free H e.1
def msk : K := ~~~ 0x7e00000000000000#64
def blkOk (sel : Bool) (has : Row → Bool) (W : Nat → Lc) (I : Nat) : Bool :=
  let h := H I; let z := fun j => kl (D (256 * I + j)); let eq := fun a b => has ⟨[], a ++ b⟩; let o := 1024 * Cn; let be := kl h.be
  let rd := fun a n => (List.range' a n).all fun j => eq (z j) (W (vwd (j - 122)))
  (!h.ad || rd 188 5) && if h.m = 0 then eq (z 167) [] else
    rd 166 1 && rd 168 12 && (List.range 4).all (fun t => eq (z (184 + t)) (var (OV I t))) &&
    if h.m = 1 then sel && rd 167 1 && rd 180 4 && (List.range 4).all fun t => eq (var (OV I (4 + t))) [] else
      eq (z 167) ((o, kT h.l0) :: scale (kT h.dl) be) && eq (W 57) [(o, kT (h.l0 &&& msk))] && h.dl &&& msk = 0#64 && h.al ≠ 0#64 && h.bt ≠ 0#64 &&
      has ⟨[(scale (kT h.al) be, scale (kT h.bt) (be ++ var o) ++ if h.f then var o else [])], if h.f then scale (kT h.al) be else []⟩ &&
      (List.range 4).all (fun t => (!sel || eq (W (64 + t)) []) && (!h.l0.getLsbD 63 || eq (z (180 + t)) (var (OV I (4 + t))))) &&
      (List.range 12).all fun u => let c := z (180 + u % 4); let mx := fun p q => has ⟨[(be, z (inW p) ++ z (inW q))], z (inW p) ++ c⟩
        !(h.l0.getLsbD (57 + u / 2) || (h.l0 ^^^ h.dl).getLsbD (57 + u / 2)) || eq c (z (inW u)) ||
          ((!h.l0.getLsbD (57 + u / 2) || (List.range 3).any fun j => mx u (u % 4 + 4 * j)) &&
           (!(h.l0 ^^^ h.dl).getLsbD (57 + u / 2) || (List.range 3).any fun j => mx (u % 4 + 4 * j) u))
def hasR (R : Array Row) (i : Idx) (r : Row) : Bool := (parts r).all fun s => R[i.find s]? = some s
/-- cells to witness, for this file and dump -/
def leOk (c b : ByteArray) (sel : Bool) (id : Nat) : Bool :=
  let d := parse b; let R := tabF d; let has := hasR R (index R); let A := bkt d.NB (· % 65536) d.RF; let B := bkt d.NB (·.1 % 65536) d.CN
  let eq := fun a b => has ⟨[], a ++ b⟩
  exact b && wd c 2 = wd c 1 + d.NB && wf d Cn sel && eq (kl (D 168)) (var (1024 * Cn)) && eq (kl (D 173)) [(1024 * Cn, kT (.ofNat 64 id))] &&
    (List.range 4).all (fun i => eq (kl (D (169 + i))) (G d 3 i 0) && (G d 3 i 0).all (·.1 < 2 ^ 40)) &&
    (rowsG (glueC c)).all (fun r => r.ps.all (fun p => nofree H p.1 && nofree H p.2) && nofree H r.c && has (subR D r)) &&
    (List.range d.NB).all fun I => blkOk Cn D H sel has (Wl (dI d A B I) Cn I) I
end LayoutChecks
