import Foundations.PolyTime.Bits.Linear

/-! Rules for strings that are cut, padded or overwritten, and rules for blocks. -/

noncomputable section

namespace Pke.Unif

universe u

variable {α : Type u} {e : α → Tree} {m n : α → ℕ} {X : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))]

theorem PTime.resize_apply {x : ∀ a, Fin (m a) → F2} (hn : PTime e n) (hx : PTime e x) :
    PTime e fun a => resize (m a) (n a) (x a) := by
  have hm := of_listed_fin hx.listed
  show PTime e fun a (i : Fin (n a)) => if h : i.1 < m a then x a ⟨i, h⟩ else 0
  ptime
@[ptime] theorem PTime.resize (hm : PTime e m) (hn : PTime e n) : PTime e fun a => resize (m a) (n a) :=
  .linear (by ptime) (.resize_apply hn.weaken .var)
theorem UProj.resize {f : ∀ a, X a → Fin (m a) → F2} (hm : PTime e m) (hf : UProj e f) :
    UProj e fun a x => resize (m a) (n a) (f a x) := by
  show UProj e fun a x (i : Fin (n a)) => if h : i.1 < m a then f a x ⟨i, h⟩ else 0
  ptime
@[ptime] theorem PTime.overwrite {κ : ∀ a, V (m a)} {r : ∀ a, V (n a)} (hκ : PTime e κ) (hr : PTime e r) :
    PTime e fun a => Pke.overwrite (κ a) (r a) := by
  have hm := PTime.of_listed_fin hκ.listed
  have hn := hr.listed
  unfold Pke.overwrite
  ptime

theorem PTime.blocks (hm : PTime e m) (hn : PTime e n) : PTime e fun a => (Pke.blocks (m a) (n a)).toLinearMap :=
  .linear (by ptime) (show PTime (ext e fun a => V (m a * n a)) fun p r i =>
    p.2 (_root_.finProdFinEquiv (r, i)) by ptime)

theorem PTime.blocks_symm (hm : PTime e m) (hn : PTime e n) :
    PTime e fun a => (Pke.blocks (m a) (n a)).symm.toLinearMap :=
  .linear (by ptime) (show PTime (ext e fun a => Fin (m a) → V (n a)) fun p q =>
    p.2 (_root_.finProdFinEquiv.symm q).1 (_root_.finProdFinEquiv.symm q).2 by ptime)

end Pke.Unif
