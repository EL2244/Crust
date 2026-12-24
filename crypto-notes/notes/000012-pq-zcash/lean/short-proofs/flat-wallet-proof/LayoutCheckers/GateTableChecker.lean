import LayoutCheckers.ExpandedCircuitRelation
/-! The checker of the gate tables: BLAKE3 run on linear forms (bit masks).  Variable j < 6400 = bit j, 6400 + 4096 l + p = T_l[p]. -/
namespace LayoutChecks
open CompiledCircuits
def tv (l p : Nat) : Nat := 2 ^ (6400 + 4096 * l + p)
variable (b : ByteArray) (d : Dp)
/-- forms of the nodes of layer l (index = node + 1) -/
def leaf (l c : Nat) : Nat := if c = 0 then 0 else if c ≤ 4096 then (if l = 0 then 0 else tv (l - 1) (c - 1)) else 2 ^ (c - 4097)
def nm (l : Nat) (a : Array Nat) (c : Nat) : Nat := if c ≤ 10496 then leaf l c else a.getD (c - 10497) 0
def masks (l : Nat) : Nat → Array Nat
  | 0 => #[]
  | n + 1 => let a := masks l n; let x := wd b (d.DG[l]! + n + 1); a.push (nm l a (f3 x 0) ^^^ nm l a (f3 x 1) ^^^ nm l a (f3 x 2))
def zr (l p : Nat) : Bool := !isO p && if l = 3 then p < 3968 ∧ ¬ (3520 ≤ p ∧ p < 3552) else 1 < dg b d l 5 p
/-- (A, B, C') with A B = C' on every table that meets the rows -/
def fact (a : Array Nat) (l p : Nat) : Nat × Nat × Nat := let n := fun k => nm l a (dg b d l k p)
  (n 0 ^^^ n 3, n 1 ^^^ n 3, n 2 ^^^ n 3 ^^^ n 4 ^^^ if zr b d l p then 0 else tv l p)
abbrev SW := List Nat
def mkS (f : Nat → Nat) : SW := (List.range 32).map f
def xs (p r : SW) : SW := mkS fun i => p.getD i 0 ^^^ r.getD i 0
def ro (p : SW) (n : Nat) : SW := mkS fun i => p.getD ((i + n) % 32) 0
def pos (n a j : Nat) : Nat := PP (n % 4 / 2 + 2 * a + 16 * (n / 4)) (8 * (n % 2) + j)
variable (F : Nat → Nat → Nat × Nat × Nat)
def car (n a : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => car n a i ^^^ (F (i % 4) (pos n a (i / 4))).2.2
def add (n a : Nat) (p r : SW) : Option SW := let k := mkS (car F n a)
  if (List.range 31).all fun i => let f := F (i % 4) (pos n a (i / 4)); f.1 = p.getD i 0 ^^^ k.getD i 0 ∧ f.2.1 = r.getD i 0 ^^^ k.getD i 0 then some (xs (xs p r) k) else none
def ren (n : Nat) (p : SW) : Option SW := let f := fun i => F ((i + 31) % 32 % 4) (pos n 6 ((i + 31) % 32 / 4))
  if (List.range 32).all fun i => (f i).1 = 0 then some (mkS fun i => p.getD i 0 ^^^ (f i).2.2) else none
def rs (s : List SW) (i : Nat) : SW := s.getD i []
def hG (n j : Nat) (s : List SW) (a b c d : Nat) (m : SW) (r1 r2 : Nat) : Option (List SW) :=
  (add F n j (rs s a) (rs s b)).bind fun x => (add F n (j + 1) x m).bind fun x => let s := s.set a x; let s := s.set d (ro (xs (rs s d) (rs s a)) r1)
  (add F n (j + 2) (rs s c) (rs s d)).map fun x => let s := s.set c x; s.set b (ro (xs (rs s b) (rs s c)) r2)
def gS (n a b c d : Nat) (m₀ m₁ : SW) (s : List SW) : Option (List SW) :=
  (hG F n 0 s a b c d m₀ 16 12).bind fun s => (hG F n 3 s a b c d m₁ 8 7).bind fun s => (ren F n (rs s b)).map (s.set b)
def roundS (n : Nat) (s m : List SW) : Option (List SW) :=
  (gS F n 0 4 8 12 (rs m 0) (rs m 1) s).bind fun s => (gS F (n + 1) 1 5 9 13 (rs m 2) (rs m 3) s).bind fun s => (gS F (n + 2) 2 6 10 14 (rs m 4) (rs m 5) s).bind fun s =>
  (gS F (n + 3) 3 7 11 15 (rs m 6) (rs m 7) s).bind fun s => (gS F (n + 4) 0 5 10 15 (rs m 8) (rs m 9) s).bind fun s => (gS F (n + 5) 1 6 11 12 (rs m 10) (rs m 11) s).bind fun s =>
  (gS F (n + 6) 2 7 8 13 (rs m 12) (rs m 13) s).bind (gS F (n + 7) 3 4 9 14 (rs m 14) (rs m 15))
def roundsS : Nat → Nat → List SW → List SW → Option (List SW)
  | 0, _, s, _ => some s
  | k + 1, n, s, m => (roundS F n s m).bind fun s => roundsS k (n + 8) s (BlakeCompression.wordOrder.map (rs m))
/-- bit i of word j in the block's word numbering; half q -/
def io (j i : Nat) : Nat := 2 ^ (64 * (j - 122) + i)
def hf (q : Nat) : SW := mkS fun i => io (q / 2) (32 * (q % 2) + i)
def lo8 (p : SW) : SW := mkS fun i => if i < 8 then p.getD i 0 else 0
def s0 : List SW := (List.range' 352 8).map hf ++ (BlakeCompression.IV.take 4).map (fun c => mkS fun i => if c.getLsbD i then io 167 56 else 0) ++ [hf 332, hf 333, lo8 (hf 334), lo8 (hf 335)]
def om (t z : Nat) : Nat := tv (z % 4) (OP t (z / 4)) ^^^ ((List.range 32).map fun i => if wd b (d.o + 2768 + i) = 64 * t + z then tv 3 (3520 + i) else 0).foldr (· ^^^ ·) 0
def last (sel : Bool) (v : List SW) : Bool := (List.range 64).all fun z => let f := fun c => F (z % 4) (PP (224 + c) (z / 4)); let o := fun i => (rs v (i + z / 32)).getD (z % 32) 0
  (List.range 4).all (fun t => (f (20 + t)).1 = 0 ∧ (f (20 + t)).2.2 ^^^ om b d t z = o (2 * t) ^^^ o (2 * t + 8) ∧
    f (12 + t) = (io 167 63, (if sel then io (180 + t) z else 0) ^^^ io (176 + t) z ^^^ o (2 * t + 8), om b d (4 + t) z)) &&
  (!sel || (List.range 12).all fun u => f u = (io 167 (57 + u / 2), io (180 + u % 4) z ^^^ io (RowChecker.inW u) z, 0)) &&
  decide (f 16 = (io 188 z ^^^ io 190 z, io 189 z ^^^ io 190 z, io 190 z ^^^ io 190 (z + 1)) ∧ f 17 = (io 188 z, io 189 z, io 192 z) ∧
    (z = 0 ∨ f 18 = (0, 0, if z = 1 then io 190 0 ^^^ io 191 1 else io 191 z)))
/-- gate soundness for this dump -/
def gateOk (sel : Bool) : Bool := let n := fun l => min (wd b d.DG[l]!) 100000; let M := (Array.range 4).map fun l => masks b d l (n l)
  let F := fun l p => if l < 4 ∧ p < 4096 then fact b d (M.getD l #[]) l p else (0, 0, 0)
  (List.range 2768).all (fun i => wd b (d.o + i) < 2816) && (List.range 4).all (fun l => (List.range 5).all fun k => (List.range 4096).all fun p => dg b d l k p ≤ 10496 + n l) &&
  (roundsS F 7 0 s0 ((List.range' 336 16).map hf)).any (last b d F sel)
end LayoutChecks
