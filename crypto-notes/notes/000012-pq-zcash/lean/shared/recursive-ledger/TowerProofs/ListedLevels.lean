import TowerProofs.FormatKinds
import TowerProofs.MaskedTopLemmas
/-! The tests of a format's levels read only four of its fields. So they can be evaluated once, in the kernel, for a list of shapes. -/
namespace TowerProofs
open ReferenceVerifier SliceQuantum
deriving instance DecidableEq for ReferenceVerifier.Lv
/-- Extra bits of grinding, the logarithm of the table's height, the length of the last message, the levels, and a certificate for each level. -/
structure Shape where
  (X LN mf : ℕ)
  lv : List ReferenceVerifier.Lv
  c : List LvC
namespace Shape
variable (e : Shape) (f : ReferenceVerifier.Fmt)
/-- The format has this shape. -/
def fits : Bool := f.X = e.X ∧ f.LN = e.LN ∧ f.mf = e.mf ∧ f.lv = e.lv
/-- A format with this shape and nothing else. -/
def bare : ReferenceVerifier.Fmt := ⟨0, e.X, 0, e.LN, 0, 0, e.mf, 0, 0, false, e.lv, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, id, id, id, [], [], []⟩
variable {e f}
theorem up (h : e.fits f = true) : ∀ r s k nv, Up e.bare k nv r s → Up f k nv r s
  | [], [], _, _, u => by have h := of_decide_eq_true h; rw [Up, h.2.2.1]; exact u
  | _ :: r, _ :: s, _, _, ⟨a, b, c, d, x, y, z, u⟩ => ⟨a, b, ⟨c.1.trans (of_decide_eq_true h).1.symm, c.2⟩, d, x, y, z, up h r s _ _ u⟩
  | [], _ :: _, _, _, u | _ :: _, [], _, _, u => u.elim
theorem plain (h : e.fits f = true) {p s} (u : TL.lvB e.bare (.inl p, s) = true) : TL.lvB f (.inl p, s) = true := by
  have ⟨x, n, _, l⟩ := of_decide_eq_true h; have ⟨a, b, c, d, g, i, j, k, m, o⟩ := of_decide_eq_true u
  refine decide_eq_true ⟨l ▸ a, ?_⟩; rw [TL.q0, l]; exact ⟨b, c, d, g, i, ⟨j.1.trans x.symm, j.2⟩, k, n ▸ m, up h _ _ _ _ o⟩
/-- The same with a first level that has no pins. -/
theorem free (h : e.fits f = true) {p s} (u : TL.lvB e.bare (.inr p, s) = true) : TL.lvB f (.inr p, s) = true := by
  have ⟨x, n, _, l⟩ := of_decide_eq_true h; have ⟨a, b, c, d, j, k, m, o⟩ := of_decide_eq_true u
  refine decide_eq_true ⟨l ▸ a, ?_⟩; rw [TL.q0, l]; exact ⟨b, c, d, ⟨j.1.trans x.symm, j.2⟩, k, n ▸ m, up h _ _ _ _ o⟩
theorem masked (h : e.fits f = true) {q u r p v s} (b : BotM e.bare q u r p v s) : BotM f q u r p v s :=
  have ⟨x, n, _⟩ := of_decide_eq_true h; have ⟨⟨a, c, d, j, k, m, o⟩, z⟩ := b; ⟨⟨a, c, d, ⟨j.1.trans x.symm, j.2⟩, k, n ▸ m, up h _ _ _ _ o⟩, z⟩
end Shape
end TowerProofs
