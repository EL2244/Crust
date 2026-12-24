import TriangleKeys.Cost.Formula

/-!
# The sizes of objects

Instance search finds the exponent of the size of a type from its shape, and the tactic `exponents` compares such exponents.
-/

namespace TriangleKeys

variable {X Y : ℕ → Type} [∀ n, Written (X n)] [∀ n, Written (Y n)] {a b : ℝ} {N : ℕ → ℕ}

theorem Sized.nonneg (h : Sized X a) : 0 ≤ a := h.param.nonneg

theorem Sized.mono (h : Sized X a) (le : a ≤ b) : Sized X b := ⟨h.param.mono le⟩

open Lean Meta Elab Tactic in
/-- Note that the exponent in each hypothesis about a size is nonnegative. -/
elab "nonnegative_exponents" : tactic => liftMetaTactic1 fun goal => do
  let mut goal := goal
  for h in ← getLocalHyps do
    let type := (← instantiateMVars (← inferType h)).cleanupAnnotations
    for c in [`TriangleKeys.Param, `TriangleKeys.Width, `TriangleKeys.Sized, `TriangleKeys.Index] do
      if type.isAppOf c then goal := (← goal.note `nonneg (mkAppN (mkConst (c ++ `nonneg)) (type.getAppArgs.push h))).2
  return goal

/-- Prove a linear inequality between exponents, with maxima on its left side. -/
macro "exponents" : tactic => `(tactic|
  (try simp only [zero_add, add_zero, sub_zero, mul_zero, zero_div, max_self, le_refl, and_true, true_and, and_self,
      Nat.cast_ofNat, ← max_add_add_left, ← max_add_add_right, max_le_iff, le_sub_iff_add_le]) <;>
    (nonnegative_exponents; and_intros <;> linarith))

theorem Param.sum {ι : Type} {N : ι → ℕ → ℕ} (s : Finset ι) (h : ∀ i, Param (N i) a) :
    Param (fun n => ∑ i ∈ s, N i n) (max a 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Param.const 0).mono (le_max_right ..)
  | insert i s new ih => exact ((Param.add (hM := h i) (hN := ih)).mono (by simp)).congr fun _ => Finset.sum_insert new

namespace Sized

instance length [h : Sized X a] : Param (fun n => length (X n)) a := h.param

instance (priority := high) const (A : Type) [Written A] : Sized (fun _ => A) 0 := ⟨.const _⟩

instance fin [Param N a] : Sized (fun n => Fin (N n)) 0 := ⟨.clog 2⟩

instance pair [hX : Sized X a] [hY : Sized Y b] : Sized (fun n => X n × Y n) (max a b) :=
  ⟨.add (hM := hX.param) (hN := hY.param)⟩

instance option [h : Sized X a] : Sized (fun n => Option (X n)) a :=
  ⟨(Param.add (hM := h.param) (hN := .const 1)).mono (max_le le_rfl h.nonneg)⟩

/-- A tuple with a fixed number of components. -/
instance tuple {ι : Type} [Finite ι] [Written ι] {X : ℕ → ι → Type} [∀ n i, Written (X n i)] [h : ∀ i, Sized (X · i) a] :
    Sized (fun n => ∀ i, X n i) (max a 0) :=
  have := Fintype.ofFinite ι
  ⟨(Param.sum .univ fun i => (h i).param).congr fun _ => length_tuple⟩

end Sized
end TriangleKeys
