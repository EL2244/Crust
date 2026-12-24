import Seal.WirePlan
/-! The circuit: rows that are views, constants and weighted gates on vectors of views form a thin type,
of the depth of the gates. A hash-linear test has such rows. -/
open Finset Module
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace Seal
variable {F : Type} [Field F] [Fintype F]
/-- The view of an additive map on bits: its values on single bits are the weights. -/
noncomputable def viewOf {I N : Type} [Fintype I] [Fintype N] (f : (I → N → F2) →+ F) : (I → N → F) →ₗ[F] F :=
  ∑ c, ∑ n, f (Pi.single c (Pi.single n 1)) • (LinearMap.proj n ∘ₗ (LinearMap.proj c : (I → N → F) →ₗ[F] N → F))
theorem viewOf_up [Algebra F2 F] {I N : Type} [Fintype I] [Fintype N] (f : (I → N → F2) →+ F) (x) : viewOf f (fun c => up F (x c)) = f x := by
  conv_rhs => rw [← univ_sum_single x, map_sum]
  rw [viewOf, LinearMap.sum_apply]
  refine sum_congr rfl fun c _ => ?_
  conv_rhs => rw [← univ_sum_single (x c), ← AddMonoidHom.single_apply (f := fun _ => N → F2), map_sum, map_sum]
  rw [LinearMap.sum_apply]
  refine sum_congr rfl fun n _ => ?_
  rcases (by decide : ∀ a : F2, a = 0 ∨ a = 1) (x c n) with h | h <;> simp [up, h]
theorem view_of [Algebra F2 F] {I N : Type} [Fintype I] [Fintype N] (f : (I → N → F2) →+ F) :
    ∃ v : (I → N → F) →ₗ[F] F, ∀ x, v (fun c => up F (x c)) = f x := ⟨_, viewOf_up f⟩
variable {Gk Gm Wg Cg Ve Cn : Type} [Fintype Gm] [Fintype Wg] [Fintype Cg] [Fintype Ve] [Fintype Cn] (G : Circ F Wg Cg)
  (out : Gm → Wg) (g : Cn → Ve → Gm → F) (d : ℕ) (hd : ∀ w, G.dep w ≤ d)
/-- A copy of the gates' circuit for each vector, and a wire for each row. -/
noncomputable def thin : Circ F ((Ve × Wg) ⊕ Cn) (Ve × Cg) where
  dep := Sum.elim (G.dep ·.2) fun _ => d
  rank := Sum.elim (G.rank ·.2) fun _ => univ.sup G.rank + 1
  k := Sum.elim (G.k ·.2) 0
  lin := Sum.elim (fun x => Sum.elim (fun y => if x.1 = y.1 then G.lin x.2 y.2 else 0) 0)
    fun e => Sum.elim (fun y => ∑ j, if out j = y.2 then g e y.1 j else 0) 0
  cov c := .inl (c.1, G.cov c.2)
  cd c := G.cd c.2
  b := Sum.elim (fun x c => Sum.elim (fun y => if x.1 = c.1 then if x.1 = y.1 then G.b x.2 c.2 y.2 else 0 else 0) 0) 0
  hl := by
    rintro (x | e) (y | y) h
    exacts [G.hl _ _ fun z => h (by simp [z]), absurd rfl h, ⟨hd _, Nat.lt_succ_of_le (le_sup (mem_univ y.2))⟩, absurd rfl h]
  hb := by
    rintro (x | e) c (y | y) h
    exacts [G.hb _ _ _ fun z => h (by simp [z]), absurd rfl h, absurd rfl h, absurd rfl h]
theorem thin_row {ga : Gm → (Gk → F) → F} (inp : (Gk → F) → Wg → F) (hG : ∀ v x, G.Sat (inp v) x → ∀ j, x (out j) = ga j v)
    (v : Ve → Gk → F) (a : Cn → F) {x} (h : (thin G out g d hd).Sat (Sum.elim (fun z => inp (v z.1) z.2) a) x) (e) :
    x (.inr e) = a e + ∑ w, ∑ j, g e w j * ga j (v w) := by
  have : ∀ w j, x (.inl (w, out j)) = ga j (v w) := fun w => hG (v w) (fun y => x (.inl (w, y))) fun y =>
    (h _).trans (by simp [Circ.rhs, thin, Fintype.sum_prod_type])
  rw [h]
  simp only [Circ.rhs, thin, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inr, Sum.elim_inl, Pi.zero_apply, zero_mul,
    sum_const_zero, add_zero, zero_add, mul_zero, sum_mul, ← this]
  exact congrArg _ (sum_congr rfl fun w _ => sum_comm.trans (by simp))
end Seal
