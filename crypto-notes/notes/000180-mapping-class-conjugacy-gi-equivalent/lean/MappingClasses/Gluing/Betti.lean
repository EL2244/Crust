import Shared.Algebra.Groups.Cycles
import MappingClasses.Pieces.Iterate
import MappingClasses.Cover.Loops

/-!
# The dual graph has first Betti number at most the genus

Section 7.5 uses this without proof. Euler characteristics add up when pieces are glued, and no piece has negative
genus. For the second fact we compare dimensions. Every oriented edge has an initial vertex, a triangle on its left and
an unoriented edge. If functions of these three add up to zero on every oriented edge, then all three are constant.
Hence `V + F + E - 2 ≤ 2E`.
-/

noncomputable section

namespace MappingClasses

open Equiv Finset

private theorem le_mul_numCycles {n k : ℕ} {σ : Perm (Fin n)} (pos : 0 < k) (order : σ ^ k = 1) :
    n ≤ σ.numCycles * k := by
  have onto : Function.Surjective fun p : Quotient (Perm.SameCycle.setoid σ) × Fin k => (σ ^ p.2.1) p.1.out := by
    intro x
    obtain ⟨i, eq⟩ := Perm.SameCycle.exists_nat_pow_eq (Quotient.mk_out (s := Perm.SameCycle.setoid σ) x)
    exact ⟨(⟦x⟧, ⟨i % k, Nat.mod_lt _ pos⟩), by rwa [pow_eq_pow_mod i order] at eq⟩
  simpa [σ.numCycles_eq_card_quotient] using Nat.card_le_card_of_surjective _ onto

namespace Triangulation

variable (T : Triangulation)

/-- A function on the vertices that has the same differences across the edges as a function on the triangles is
constant. -/
private theorem eq_zero_of_same_differences {u w : Fin T.size → ℚ} (vertex : ∀ e, u (T.next e) = u (T.rev e))
    (triangle : ∀ e, w (T.next e) = w e) (edge : ∀ e, u (T.rev e) + w (T.rev e) = u e + w e) {e₀ : Fin T.size}
    (hu : u e₀ = 0) (hw : w e₀ = 0) (e : Fin T.size) : u e = 0 ∧ w e = 0 := by
  have orthogonal : ∑ e, (u (T.rev e) - u e) * w e = 0 := by
    simp only [sub_mul, sum_sub_distrib]
    rw [← Equiv.sum_comp T.next fun e => u e * w e]
    simp only [vertex, triangle, sub_self]
  have squares : ∑ e, (u (T.rev e) - u e) ^ 2 = 0 := by
    rw [← add_zero 0, ← congrArg₂ (· + ·) orthogonal ((Equiv.sum_comp T.rev _).trans orthogonal), ← sum_add_distrib]
    exact sum_congr rfl fun e _ => by rw [T.rev_rev]; linear_combination (u (T.rev e) - u e) * edge e
  have flat (e : Fin T.size) : u (T.rev e) = u e := by
    simpa [sub_eq_zero] using (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 squares e (mem_univ e)
  induction T.connected e₀ e with
  | refl => exact ⟨hu, hw⟩
  | @tail a _ _ step ih =>
    obtain rfl | rfl := step
    · exact ⟨(flat a).trans ih.1, by linarith [edge a, flat a, ih.2]⟩
    · rwa [vertex, flat, triangle]

/-- With its punctures filled in, a surface has Euler characteristic at most `2`. -/
theorem six_mul_vertices_le : 6 * T.vertices ≤ T.size + 12 := by
  classical
  let Q (σ : Perm (Fin T.size)) : Type := Quotient (Perm.SameCycle.setoid σ)
  have (σ : Perm (Fin T.size)) : Fintype (Q σ) := Fintype.ofFinite (Quotient _)
  have same (σ : Perm (Fin T.size)) (e : Fin T.size) : (⟦σ e⟧ : Q σ) = ⟦e⟧ :=
    Quotient.sound (σ.sameCycle_apply_self e).symm
  let e₀ : Fin T.size := ⟨0, T.size_pos⟩
  let add : ((Q (T.next * T.rev) → ℚ) × (Q T.next → ℚ) × (Q T.rev → ℚ)) →ₗ[ℚ] (Fin T.size → ℚ) × ℚ × ℚ :=
    { toFun p := (fun e => p.1 ⟦e⟧ + p.2.1 ⟦e⟧ + p.2.2 ⟦e⟧, p.1 ⟦e₀⟧, p.2.1 ⟦e₀⟧)
      map_add' p q := Prod.ext (funext fun e => by simp; ring) rfl
      map_smul' a p := Prod.ext (funext fun e => by simp; ring) rfl }
  have dimensions := add.finrank_le_finrank_of_injective <| (injective_iff_map_eq_zero add).2 fun (u, w, s) zero => by
    have sum (e : Fin T.size) : u ⟦e⟧ + w ⟦e⟧ + s ⟦e⟧ = 0 := congrFun (congrArg Prod.fst zero) e
    have both := T.eq_zero_of_same_differences (u := fun e => u ⟦e⟧) (w := fun e => w ⟦e⟧) (e₀ := e₀)
      (fun e => by simpa [T.rev_rev] using congrArg u (same (T.next * T.rev) (T.rev e)))
      (fun e => congrArg w (same _ e)) (fun e => by linarith [sum e, sum (T.rev e), congrArg s (same _ e)])
      (congrArg (·.2.1) zero) (congrArg (·.2.2) zero)
    refine Prod.ext (funext (Quotient.ind fun e => (both e).1))
      (Prod.ext (funext (Quotient.ind fun e => (both e).2)) (funext (Quotient.ind fun e => ?_)))
    simpa [both e] using sum e
  simp only [Module.finrank_prod, Module.finrank_pi, Module.finrank_self, Fintype.card_fin] at dimensions
  simp only [← Nat.card_eq_fintype_card, Q, ← Perm.numCycles_eq_card_quotient] at dimensions
  have triangles := le_mul_numCycles (k := 3) (σ := T.next) (by omega) (Equiv.ext T.next_next_next)
  have edges := le_mul_numCycles (k := 2) (σ := T.rev) (by omega) (Equiv.ext T.rev_rev)
  rw [vertices]
  omega

end Triangulation

/-- Let the Euler characteristics of the pieces add up to that of `T`, and let at least as many ends be left unjoined as
`T` has punctures. Then the dual graph has first Betti number at most the genus of `T`. -/
theorem Dissection.Valid.betti {D : Dissection} {T : Triangulation} (h : D.Valid)
    (size : ∑ i, (D.piece i).size = T.size) (punctures : T.vertices ≤ #{x | D.opp x = x}) :
    #{x | D.opp x ≠ x} + 2 ≤ 2 * (D.count + T.genus) := by
  -- No piece has negative genus.
  have each (i : Fin D.count) : 6 * #{x | D.pieceOf x = i} ≤ (D.piece i).size + 12 := by
    refine le_trans (Nat.mul_le_mul_left 6 ?_) (D.piece i).six_mul_vertices_le
    rw [← Triangulation.ncard_range_puncture, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn D.puncture (fun x hx => (mem_filter.1 hx).2 ▸ ⟨_, rfl⟩)
      (fun x hx y hy => h.end_ext ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm))
      ((range (D.piece i).size).finite_toSet.subset fun _ ⟨p, eq⟩ => eq ▸ mem_range.2 ((D.piece i).puncture_lt p))
  have ends := sum_le_sum (s := univ) fun i _ => each i
  rw [← mul_sum, ← card_eq_sum_card_fiberwise fun _ _ => mem_univ _, sum_add_distrib, size,
    ← card_filter_add_card_filter_not fun x => D.opp x = x, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at ends
  -- The sides of the curves come in pairs.
  have even : 2 ∣ #{x | D.opp x ≠ x} :=
    Perm.two_dvd_card_support (σ := Function.Involutive.toPerm D.opp h.opp_opp) (Equiv.ext h.opp_opp)
  simp only [Triangulation.genus, ne_eq] at even ⊢
  omega

end MappingClasses
