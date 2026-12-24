import SealedCellSteps.AuthSoundness
/-! The relation of the flat authority proof A, on 64-bit words, with r signature checks. -/
namespace SealedCell.Flat
open TowerField Leaf
variable (E : Env)

/-- One signature check: its mask, class bits, counting bits, policy, member, seat and signature. -/
structure Check where
  mask : K
  (x y nw nm : Bool)
  t : K
  (kd uw : Dg)
  path : Cell.Path2
  sig : Nat → K
  spol : Mask

namespace Check
variable (c : Check)
def cls : Fin 3 := if c.y then 2 else if c.x then 1 else 0
def seat : Nat := idxOf c.path 4
def kr : Dg := climb E pn (ev E (plQ c.kd c.uw)) c.path 4
def pol : Dg := ev E (com2 E "pol" (polM E c.t (c.kr E)) c.spol)
def msgIn (m : Fin 3 → Dg) : Qy := msgQ (m c.cls) c.mask.toNat
/-- The hash inputs of a check, apart from those inside the signature check. -/
def Q (m : Fin 3 → Dg) : List Qy :=
  [c.msgIn m, plQ c.kd c.uw] ++ climbQ E pn (ev E (plQ c.kd c.uw)) c.path 4 ++ com2Q E "pol" (polM E c.t (c.kr E)) c.spol
end Check

/-- The sum of f i * 2^i over i < n, in GF(2^64). -/
def word (f : Nat → Bool) : Nat → K
  | 0 => 0
  | n+1 => word f n ^^^ (if f n then 1#64 <<< n else 0)

structure Wit where
  m : Fin 3 → Dg
  rk : Nat → Dg
  c : Nat → Check
  /-- the counts -/
  n : Nat → K
  beta : Nat → Bool
  /-- the four-bit pointer of input l of cell i -/
  ptr : Nat → Bool → Fin 16
  srk : Nat → Mask

namespace Wit
variable (w : Wit)
/-- The cells covered by the checks below j. -/
def cov : Nat → K
  | 0 => 0
  | j+1 => if (w.c j).nm then cov j ||| (w.c j).mask else cov j
def e (i : Nat) (l : Bool) (j : Nat) : Bool := w.beta i && (w.ptr i l).val == j
/-- The inputs that point at check j: bit i + 32 l for input l of cell i. -/
def u (j : Nat) : K := word (fun b => if b < 32 then w.e b false j else w.e (b - 32) true j) 64
/-- The sum of e i l j * pol j over j < r. -/
def p (i : Nat) (l : Bool) : Nat → Dg
  | 0 => Z
  | j+1 => Cell.xorD (p i l j) (if w.e i l j then (w.c j).pol E else Z)
def rkIn (r i : Nat) : List K := (w.p E i false r).l ++ (w.p E i true r).l
def M : Dg := ev E (scQ w.m)
def R : Dg := ev E (rQ w.rk)
def part (r : Nat) : Qy := partQ (w.cov r).toNat (w.M E) (w.R E)
/-- The proof's output is the hash of this input. -/
def out (r : Nat) : Qy := snQ (ev E (w.part E r)) Z
/-- The hash inputs of the checks and of the covered cells' commitments. -/
def Qin (r : Nat) : List Qy := ((List.range r).flatMap fun j => (w.c j).Q E w.m) ++
  ((List.range 32).filter w.beta).flatMap fun i => com2Q E "rk" (w.rkIn E r i) (w.srk i)
def Q (r : Nat) : List Qy := [w.out E r, w.part E r, rQ w.rk, scQ w.m] ++ w.Qin E r
end Wit

inductive Clause
  | sig | first | newPolicy | disjoint | sameMask | restart | samePolicy | rise | step
  | cover | opens | count | inMask | high
  deriving DecidableEq

/-- The clauses of section 1 of the page. -/
def Holds (r : Nat) (w : Wit) : Clause → Prop
  | .sig => ∀ j < r, E.Vf (w.c j).kd (ev E ((w.c j).msgIn w.m)) (w.c j).sig
  | .first => (w.c 0).nw ∧ (w.c 0).nm
  | .newPolicy => ∀ j < r, (w.c j).nm → (w.c j).nw
  | .disjoint => ∀ j < r, (w.c j).nm → (w.c j).mask &&& w.cov j = 0
  | .sameMask => ∀ j < r - 1, ¬ (w.c (j+1)).nm →
      (w.c (j+1)).mask = (w.c j).mask ∧ (w.c (j+1)).x = (w.c j).x ∧ (w.c (j+1)).y = (w.c j).y
  | .restart => ∀ j < r, (w.c j).nw → w.n j = 1
  | .samePolicy => ∀ j < r - 1, ¬ (w.c (j+1)).nw → (w.c (j+1)).pol E = (w.c j).pol E
  | .rise => ∀ j < r - 1, ¬ (w.c (j+1)).nw → (w.c j).seat < (w.c (j+1)).seat
  | .step => ∀ j < r - 1, ¬ (w.c (j+1)).nw → w.n (j+1) = w.n j + 1
  | .cover => w.cov r = word w.beta 32
  | .opens => ∀ i < 32, w.beta i → w.rk i = ev E (com2 E "rk" (w.rkIn E r i) (w.srk i))
  | .count => ∀ j < r, kmul (w.u j) (w.n j ^^^ (w.c j).t) = 0
  | .inMask => ∀ j < r, w.u j &&& ~~~ kmul (w.c j).mask 0x100000001 = 0
  | .high => ∀ j < 16, r ≤ j → w.u j = 0

/-- The relation of A. -/
def Rel (r : Nat) (w : Wit) : Prop := ∀ k, Holds E r w k

/-- What an accepted A vouches for: the output of a witness whose hash inputs lie in Q, or the trapdoor. -/
def Obj (Q : Qy → Prop) (r : Nat) (y : Dg) : Prop :=
  (∃ w, Rel E r w ∧ All Q (w.Q E r) ∧ y = ev E (w.out E r)) ∨ Td E Q

/-- The meaning of b on given openings of M and R: cov is a disjoint union of masks, each with a class,
and the commitment of each cell of a mask opens to two policies met on that mask's message. -/
def Authorized (Q : Qy → Prop) (cov : Nat) (m : Fin 3 → Dg) (rk : Nat → Dg) : Prop :=
  ∃ L, Tiles cov L ∧ ∀ M ∈ L, M.1 < 2 ^ 32 ∧ Q (mq m M) ∧ ∀ i, M.1.testBit i → RkMet E Q (ev E (mq m M)) (rk i)
end SealedCell.Flat
