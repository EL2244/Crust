import Join.PartWeightFormulas
/-! The honest messages R, V in the specified form, and the weights of lifts. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger.ApprovalProof

namespace Forms
variable {E B L D I S J Gc Gs Gp V Wc Qc Tm : Type} {m : ℕ} [Field E] [Field B] [Field L] [Algebra B L] [Algebra E B]
  [Algebra E L] [Fintype E] [Fintype B] [Fintype L] [Fintype D] [Fintype I] [Fintype S] [Fintype J] [Fintype Gc]
  [Fintype Gs] [Fintype Gp] [Fintype V] [Fintype Wc] [Fintype Qc] [Fintype Tm]
  {F : Forms E B L J V Wc Tm m} {Z : Circ E L V Gc m} {Y : Lay B L D I S J (Fin 2) (Gc ⊕ Gs) Gp Wc Qc m}
  {β : B →ₗ[E] E} (h : F.OK Z Y β) (hc : F.c ^ 256 = F.c)
include h hc
theorem OK.back (i : ℕ) (j : J) : (Y.τ.ψ j).symm (algebraMap B L (F.two i j)) =
    if (F.n j : ℕ) % 8 = i then algebraMap B L F.c else 0 := by
  rw [two]
  split_ifs with e
  · rw [RingEquiv.symm_apply_eq, Y.τ.comm, h.pow]
    have := (F.n j).2
    rcases (by omega : (F.n j : ℕ) = i ∨ (F.n j : ℕ) = 8 + i) with q | q <;> rw [q]
    rw [pow_add, pow_mul, show 2 ^ 8 = 256 from rfl, hc]
  · simp
/-- The weight of a wire cell: lifts of v_u, of x_u (c times the classes e_0, e_8, v_7, v_15), of claim forms (v_0, v_8). -/
theorem OK.weights (r : ∀ σ, (F.lay Z Y).gates.Rs σ) (θ : Coin2 L S J (Fin 2)) (a : Wc) : (F.lay Z Y).cw r θ (.inl a) =
    ∑ u, F.one (Z.out u) a • ∑ j, (θ.1.2 (.inr (.inl j)) * (Y.τ.ψ j).symm (algebraMap B L (F.al (F.n j % 8))) +
      θ.1.2 (.inr (.inr j)) * (Y.τ.ψ j).symm (algebraMap B L (F.ga (F.n j % 8)))) * (Y.τ.ψ j).symm (Y.La r θ (.inl (.inl u))) +
    ∑ u, F.lf (Z.xa u) a • F.c • (∑ j, θ.1.2 (.inl j) * (Y.τ.ψ (Y.je j)).symm (Y.La r θ (.inl (.inl u))) +
      ∑ j with (F.n j : ℕ) % 8 = 7, θ.1.2 (.inr (.inr j)) * (Y.τ.ψ j).symm (Y.La r θ (.inl (.inl u)))) +
    ∑ p, F.lf (F.fa p) a • F.c • ∑ j with (F.n j : ℕ) % 8 = 0, θ.1.2 (.inr (.inr j)) * (Y.τ.ψ j).symm
      (∑ σ, ∑ i : Fin m, θ.1.1 σ * (Y.Z (r σ) ^ 2 * ((r σ : L) ^ (i : ℕ) * F.wt i p))) := by
  have un : ∀ j t, (Y.τ.ψ j).symm (algebraMap B L (Y.τ.φ j t)) = algebraMap B L t := fun j t => by
    rw [← Y.τ.comm, RingEquiv.symm_apply_apply]
  have c0 : ∀ j, (Y.τ.ψ (Y.je j)).symm (algebraMap B L F.c) = algebraMap B L F.c := fun j => by
    simpa [two, h.je] using h.back hc 0 (Y.je j)
  have la : (F.lay Z Y).La r θ = Y.La r θ := rfl
  have ex : ∀ j, ∑ σ, θ.1.1 σ * (F.lay Z Y).ex (r σ) (.inr (.inr j)) a = ∑ p, algebraMap B L (F.two 0 j * Y.τ.φ j (F.lf (F.fa p) a)) *
      ∑ σ, ∑ i : Fin m, θ.1.1 σ * (Y.Z (r σ) ^ 2 * ((r σ : L) ^ (i : ℕ) * F.wt i p)) := fun j => by
    simp only [Lay.ex, Lay.Z, lay, Sum.elim_inr, mul_sum]
    refine ((sum_congr rfl fun _ _ => sum_comm).trans sum_comm).trans ?_
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [Lay.cw_wire, la, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [ex]
  generalize (fun p => ∑ σ, ∑ i : Fin m, θ.1.1 σ * (Y.Z (r σ) ^ 2 * ((r σ : L) ^ (i : ℕ) * F.wt i p))) = Cw at *
  simp only [Lay.ex, Lay.tw, lay, co, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, id, Pi.zero_apply, map_zero, zero_mul,
    mul_zero, sum_const_zero, add_zero, map_add, map_sum (s := (univ : Finset Gc)), map_sum (s := (univ : Finset Tm)), map_mul,
    un, c0, h.back hc, sum_filter, Algebra.smul_def, mul_add, add_mul, mul_sum (s := (univ : Finset Gc)),
    mul_sum (s := (univ : Finset Tm)), mul_sum (s := (univ : Finset J)), mul_sum (s := (univ : Finset (Fin 2))), sum_add_distrib,
    sum_comm (s := (univ : Finset Gc)), sum_comm (s := (univ : Finset Tm)), ite_mul, mul_ite, mul_assoc,
    mul_left_comm (algebraMap B L (F.one _ _)), mul_left_comm (algebraMap B L (F.lf _ _)), mul_left_comm (algebraMap B L F.c) (θ.1.2 _)]
  ring
end Forms
end LoggedLedger.ApprovalProof
