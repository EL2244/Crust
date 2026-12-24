import Foundations.PolyTime.Bridge.PolySize

/-! Proves that the pair formed from two trees of polynomially bounded size again has polynomially bounded size. -/

noncomputable section

namespace Pke.Unif

open Crypto
open Notions (Algorithm Efficiency PolySize PolyTime)

/-- Two small trees form a small pair; this is a general fact about the calculus. -/
theorem PBound.size_node {α : Type} {e f g : α → Tree} (hf : PBound e fun a => (f a).size)
    (hg : PBound e fun a => (g a).size) : PBound e fun a => (Tree.node (f a) (g a)).size :=
  (hf.add hg).add (.const 1)

end Pke.Unif
