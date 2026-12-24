import Validator.AcceptedShows
/-! Codes of outer proofs; folds have k = 0. -/
namespace ReadStatement
open RecursiveVerifier LedgerRules.BackendDecider
/-- The value at place q of the row with the k coefficients t. -/
def evU (q k : Nat) (t : Nat → U) : U := let p := (Array.range 32).map fun b => (⟨NodeText.omK (q / 2 ^ b)⟩ : U)
  k.fold (fun i _ s => s ^^^ RowChecker.kU ((32).fold (fun b _ x => if i.testBit b then RowChecker.kU x p[b]! else x) 1) (t i)) 0
/-- w rows of k coefficients; coefficient i of row j is limb ix j i. -/
def rs (n k a w : Nat) (route : Nat → List (List (Fin 3))) (ix : Nat → Nat → Nat) (dec : Nat → (Nat → U) → U) : Code :=
  ⟨n, w * k, a, route, w, fun q j v => evU q k fun i => v (ix j i), dec⟩
/-- All calls on a path, the deepest first; the place of word j of consecutive blocks. -/
def pre (r : List (Fin 3)) : List (List (Fin 3)) := r.inits.reverse
def at8 (j : Nat) : Nat := 14 * (j / 8) + 6 + j % 8
/-- From the digest of a message with last block e to block b. -/
def toB (e b : Nat) : Nat → Nat → Nat → List (Fin 3)
  | 0, a, _ => .replicate (min (16 * a + 15) e - b) 0
  | h + 1, a, n => if n ≤ 2 ^ h then toB e b h a n else if b < 16 * (a + 2 ^ h) then 1 :: toB e b h a (2 ^ h) else 2 :: toB e b h (a + 2 ^ h) (n - 2 ^ h)
/-- From a root to block 0 of leaf q: t strata of depth d, w words and the place. -/
def toL (t d w q : Nat) : List (Fin 3) := toB (t - 1) (q / 2 ^ d) 4 0 ((t + 15) / 16) ++ ((List.range d).map fun h => if q.testBit h then 2 else 1).reverse ++ .replicate (w / 8) 0
def nil : Code := ⟨0, 0, 0, fun _ => [[]], 0, fun _ _ _ => 0, fun _ _ => 0⟩
variable (w : Shw) (c l : Nat)
def lv : Ln := (w.l0 :: w.ls).getD l w.l0
/-- Rows. -/
def rw : Nat := if l = 0 then 2 ^ w.s.k0 + 3 * w.s.zk.toNat else 3 * 2 ^ (lv w l).R
/-- Level 0: c blocks, the zone blocks, the mask row. Later levels: the message, three limbs an element. -/
def ixU (j i : Nat) : Nat := let o := 2 ^ (8 - w.s.k0); let n := c + w.s.zb
  if l ≠ 0 then j + rw w l * i else if j < 2 ^ w.s.k0 then i % o + o * j + 256 * ((i / o + c) % n) else 256 * n + 3 * i + (j - 2 ^ w.s.k0)
/-- Words of the leaf, unmasked by the key in the head. -/
def decU (j : Nat) (x : Nat → U) : U := let y := fun j => x (14 * (hb w l + 1) + at8 j); let s := w.s
  let un := fun a => s.ns.fold (fun i _ u => u ^^^ RowChecker.kU (x (at8 (8 + a + i))) (y i)) (y (s.ns + a))
  if l ≠ 0 then y j else if j < s.R then un j else if j < 2 ^ s.k0 then 0 else un (s.R + (j - 2 ^ s.k0))
def codeU : Code := let n := lv w l; let h := List.replicate (hb w l) 0
  rs (n.t * 2 ^ n.d) n.k n.a (rw w l) (fun q => pre (if q < n.t * 2 ^ n.d then h ++ 2 :: toL n.t n.d ((w.shU 0).w l) q else h)) (ixU w c l) (decU w l)
def codeN (i : Fin 512) (l : Nat) : Code := if i.1 ∈ CompiledCircuits.DerivationTables.ids ∧ l ≤ (shw i).ls.length then codeU (shw i) (capR i) l else nil
/-- No call is a later output block, and lengths and flags are short. -/
def plain (t lf : U) : Bool := lf.toNat < 2 ^ 40 ∧ ((lf.toNat / 2 ^ 32).testBit 3 → t = 0)
/-- The column folds to the value of the next message at q. -/
def passN (z : Shown) (l : Nat) (v : Table) (q : Nat) (s : List U) : Bool := let w := shw z.kind; let n := lv w l; let x := s.toArray; let d := fun j => decU w l j (x.getD · 0)
  let g := (if l = w.ls.length then z.ctx.drop 1024 else v).toArray; let f := fun (t : Nat → U) o => F.mk (t o) (t (o + 1)) (t (o + 2)); let co := fun a => f (z.ctx.getD · 0) (4 * a + min w.s.gf 1)
  let a := if l = 0 then rowEval w else segAt w (l - 1) + 2; let e := eq ((Array.range n.R).map fun i => co (a + i))
  (List.range (s.length / 14)).all (fun j => plain (x.getD (14 * j) 0) (x.getD (14 * j + 1) 0)) &&
  sum (2 ^ n.R) (fun r => e[r]! * if l = 0 then kf (d r) else f d (3 * r)) + (if l = 0 ∧ w.s.zk then co (a + n.R) * f d (2 ^ n.R) else 0) = f (fun j => evU q n.k fun i => g.getD (3 * i + j) 0) 0
end ReadStatement
