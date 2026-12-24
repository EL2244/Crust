import Validator.WordsAndItems
/-! What an accepted outer proof shows. -/
namespace ReadStatement
open RecursiveVerifier
def shw (i : Nat) : Shw := (Sx.un (RecursiveGate.shOf (shapeE i))).getD (RecursiveGate.shU #[])
/-- First row round; the segment of root l + 1, at the end that of the last message. -/
def rowEval (w : Shw) : Nat := if w.s.k0 = 7 then 2 * w.s.nb + 23 else 21 + w.s.nb + 2 * w.s.zk.toNat
def segAt (w : Shw) : Nat → Nat | 0 => rowEval w + w.s.k0 + w.s.zk.toNat | l + 1 => segAt w l + 2 + (w.ls.map (·.R)).getD l 0
/-- The segment of root l; its blocks, less one; the test on the lengths n of segments. -/
def rootAt (w : Shw) : Nat → Nat | 0 => 1 | l + 1 => segAt w l
def hb (w : Shw) (l : Nat) : Nat := if l = 0 ∧ w.s.zk then (w.s.R + w.s.ns + 9) / 8 else 0
def lenOk (i : Nat) (n : List Nat) : Bool := let w := shw i; segAt w w.ls.length < n.length && (List.range (w.ls.length + 1)).all fun l => let x := n.getD (rootAt w l) 0; 0 < x ∧ (x + 3) / 8 = hb w l
/-- G: words and end state of each segment. ds: end states of the segments with a root; ctx: 256 end states, the last message, then t. -/
def shown (i : Nat) (G : List (List TowerField.K × W)) (t : List U) : Shown := let w := shw i; let g := fun a => G.getD a ([], 0)
  ⟨kd i, (List.range (w.ls.length + 1)).map fun l => (g (rootAt w l)).2,
    (List.range 1024).map (fun j => (g (j / 4)).2.l.getD (j % 4) 0) ++ (List.range 2048).map (fun j => ⟨(g (segAt w w.ls.length)).1.getD j 0⟩) ++ t⟩
end ReadStatement
