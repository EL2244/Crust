import Mathlib
import Foundations.Bits.Coeff
import Foundations.PolyTime.Search.Solve

/-! Interpolation recovers the coefficients of low-degree functions. -/

noncomputable section

namespace Pke.Unif

universe u

variable {α : Type u} {e : α → Tree} {ι κ : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] {d : α → ℕ}

@[ptime] theorem PTime.monVal [∀ a, Finite (ι a)] {T : ∀ a, Fin (d a) → Option (ι a)} {z : ∀ a, ι a → F2}
    (hT : PTime e T) (hz : PTime e z) : PTime e fun a => Pke.monVal (T a) (z a) := by
  have := hT.listed
  unfold Pke.monVal
  ptime

variable [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]

/-- The values at low-weight points suffice to find a linear relation among low-degree functions. -/
theorem PTime.exists_combination [∀ a, Fintype (κ a)] {f : ∀ a, (ι a → F2) → F2} {g : ∀ a, κ a → (ι a → F2) → F2}
    (hf : PTime (ext e fun a => ι a → F2) fun p => f p.1 p.2)
    (hg : PTime (ext e fun a => κ a × (ι a → F2)) fun p => g p.1 p.2.1 p.2.2) (h : Listed e ι) (hκ : Listed e κ)
    (hd : PTime e d) (bd : PBound e fun a => (Fintype.card (ι a) + 1) ^ d a) (degf : ∀ a, DegLE (f a) (d a))
    (degg : ∀ a k, DegLE (g a k) (d a)) (ex : ∀ a, ∃ c : κ a → F2, ∀ x, f a x = ∑ k, c k * g a k x) :
    ∃ c : ∀ a, κ a → F2, PTime e c ∧ ∀ a x, f a x = ∑ k, c a k * g a k x := by
  have points := h.card_le hd bd
  obtain ⟨c, hc, eq⟩ := PTime.exists_solution (e := e)
    (v := fun a k (T : {T : Finset (ι a) // T.card ≤ d a}) =>
      g a k fun i => if i ∈ T.1 then 1 else 0)
    (b := fun a T => f a fun i => if i ∈ T.1 then 1 else 0)
    (.lam hκ (.lam (points.pull _ Unif.ptree_ext) (hg.pull
      (fun p : Σ q : Σ a, κ a, {T : Finset (ι q.1) // T.card ≤ d q.1} =>
        ⟨p.1.1, p.1.2, fun i => if i ∈ p.2.1 then 1 else 0⟩)
      ((Unif.ptree_ext.pull _ Unif.ptree_ext).node (show PTime _ _ by ptime)))))
    (.lam points (PTime.substAlong (f := f) hf _ Unif.ptree_ext (by ptime)))
    fun a => (ex a).imp fun c hc => funext fun T => by simpa using hc _
  refine ⟨c, hc, fun a x => CharTwo.add_eq_zero.1 ?_⟩
  have deg : DegLE (fun x => f a x + ∑ k, c a k * g a k x) (d a) :=
    (degf a).add (.sum _ fun k _ => ((DegLE.const (d := 0) _).mul (degg a k)).mono (by omega))
  refine congrFun (deg.eq_zero_of_low_weight fun T hT => CharTwo.add_eq_zero.2 ?_) x
  simpa using congrFun (eq a) ⟨T, hT⟩

variable (h : Listed e ι) (hd : PTime e d) (bd : PBound e fun a => (Fintype.card (ι a) + 1) ^ d a)
include h hd bd

omit [∀ a, DecidableEq (ι a)] in
theorem Listed.monomials : Listed e fun a => Fin (d a) → Option (ι a) :=
  .pi (.fin hd) (by ptime) (bd.of_le fun a => by simp)

/-- The coefficients of `f a` as a sum of monomials are computed. -/
theorem PTime.exists_monVal {f : ∀ a, (ι a → F2) → F2}
    (hf : PTime (ext e fun a => ι a → F2) fun p => f p.1 p.2) (deg : ∀ a, DegLE (f a) (d a)) :
    ∃ c : ∀ a, (Fin (d a) → Option (ι a)) → F2, PTime e c ∧ ∀ a z, f a z = ∑ T, c a T * Pke.monVal T z :=
  PTime.exists_combination (g := fun _ T => Pke.monVal T) hf (by ptime) h (h.monomials hd bd) hd bd deg
    (fun _ => degLE_monVal) fun a => (deg a).exists_tuple

end Pke.Unif
