import Shared.Quantum.Programs.Classical

/-! # One program on each register of an array, and one program on each value of a coin -/

noncomputable section
namespace Shared.Quantum
open Matrix Complexity Assertion
open scoped Kronecker
variable {α β ι X : Type} [Register α] [Register β] [Register X] [Fintype ι] [DecidableEq ι]

theorem opNorm_tensorPi (A : ι → Matrix β α ℂ) : (tensorPi A).opNorm ≤ ∏ i, (A i).opNorm := by
  suffices h : ∀ n (A : Fin n → Matrix β α ℂ), (tensorPi A).opNorm ≤ ∏ i, (A i).opNorm by
    have e := (Fintype.equivFin ι).symm
    have := h _ fun k => A (e k)
    rw [← opNorm_submatrix_equiv _ (e.symm.arrowCongr (.refl β)) (e.symm.arrowCongr (.refl α)),
      e.prod_comp fun i => (A i).opNorm] at this
    refine le_of_eq_of_le (congrArg _ ?_) this
    ext y x
    exact (e.prod_comp fun i => A i (y i) (x i)).symm
  intro n
  induction n with
  | zero => exact fun A => opNorm_le_of_row_col_sums (by simp) (by simp [tensorPi_apply]) (by simp [tensorPi_apply])
  | succ n ih =>
    intro A
    have : tensorPi A = (A 0 ⊗ₖ tensorPi fun i : Fin n => A i.succ).submatrix
        (Fin.consEquiv fun _ => β).symm (Fin.consEquiv fun _ => α).symm := by
      ext y x; exact Fin.prod_univ_succ _
    rw [this, opNorm_submatrix_equiv, opNorm_kronecker, Fin.prod_univ_succ]
    exact mul_le_mul_of_nonneg_left (ih _) (opNorm_nonneg _)

namespace Program
variable [Model] {H : Oracle} {p : Program α β} {P : ι → Assertion α} {Q : ι → Assertion β}

/-- Runs `p` on each register of an array. -/
def each (ι : Type) [Fintype ι] [DecidableEq ι] (p : Program α β) : Program (ι → α) (ι → β) :=
  withOutput (Runs.pi fun _ : ι => p.runs) _ IsWiring.unzip.symm

@[simp] theorem cost_each : (p.each ι).cost = Fintype.card ι * p.cost := by simp [each, withOutput]

theorem part_each (Q : ι → Assertion β) (P : ι → Assertion α) : (p.each ι).part H (all Q) * (all P).op =
    (tensorPi fun i => p.part H (Q i) * (P i).op).submatrix
      (Equiv.arrowProdEquivProdArrow ι (fun _ => β) fun _ => p.Junk).symm (Equiv.refl _) := by
  let zip := (Equiv.arrowProdEquivProdArrow ι (fun _ => β) fun _ => p.Junk).symm
  have : (all Q).op ⊗ₖ (1 : Op (ι → p.Junk)) =
      (tensorPi fun i => (Q i).op ⊗ₖ (1 : Op p.Junk)).submatrix zip zip := by
    rw [← tensorPi_one]
    ext x y
    exact Finset.prod_mul_distrib.symm
  change (all Q).op ⊗ₖ (1 : Op (ι → p.Junk)) * (tensorPi fun _ => p.op H).submatrix zip (Equiv.refl _) * _ = _
  rw [this, submatrix_mul_equiv, ← tensorPi_mul, tensorPi_mul]
  rfl

theorem Sends.each (h : ∀ i, p.Sends H 0 (P i) (Q i)) : (p.each ι).Sends H 0 (all P) (all Q) := by
  have whole {α β : Type} [Register α] [Register β] (p : Program α β) : p.op H = p.part H anything := by
    simp [part, anything]
  have exact i : p.part H anything * (P i).op = p.part H (Q i) * (P i).op := by
    have := opNorm_eq_zero.1 (le_antisymm (h i) (opNorm_nonneg _))
    rwa [part_not, Matrix.sub_mul, sub_eq_zero, whole] at this
  rw [Sends, part_not, Matrix.sub_mul, whole, show anything = all fun _ : ι => (anything : Assertion β) from
    Assertion.ext tensorPi_one.symm, part_each, part_each, funext exact]
  exact (opNorm_eq_zero.2 (sub_self _)).le

/-- **Errors multiply** if one success is enough. -/
theorem Sends.some {ε : ι → ℝ} {E : ι → β → Prop} (h : ∀ i, p.Sends H (ε i) (P i) (among (E i))) :
    (p.each ι).Sends H (∏ i, ε i) (all P) (among fun y => ∃ i, E i (y i)) := by
  have : (among fun y : ι → β => ∃ i, E i (y i)).not = all fun i => (among (E i)).not := by
    simp only [not_among, all_among, not_exists]
  rw [Sends, this, part_each]
  exact (opNorm_submatrix_equiv _ _ _).trans_le <| (opNorm_tensorPi _).trans <|
    Finset.prod_le_prod₀ (fun _ _ => opNorm_nonneg _) fun i _ => h i

/-- The uniform superposition of the values `x` of a coin, each beside the state `ψ x`. -/
def _root_.Shared.Quantum.overCoin (ψ : X → Ket α) : Ket (X × α) := fun y => uniformKet X y.1 * ψ y.1 y.2

omit [Model] in
theorem _root_.Shared.Quantum.controlled_overCoin (V : X → Matrix β α ℂ) (ψ : X → Ket α) :
    controlled V *ᵥ overCoin ψ = overCoin fun x => V x *ᵥ ψ x := by
  ext y
  rw [controlled_mulVec]
  exact congrFun (mulVec_smul (V y.1) (uniformKet X y.1) (ψ y.1)) y.2

omit [Model] in
theorem _root_.Shared.Quantum.normSq_overCoin (ψ : X → Ket α) : normSq (overCoin ψ) = (∑ x, normSq (ψ x)) / Fintype.card X := by
  rw [normSq_eq_sum_fst, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => (normSq_smul (uniformKet X x) (ψ x)).trans ?_
  rw [norm_uniformKet_sq, inv_mul_eq_div]

omit [Model] in
theorem _root_.Shared.Quantum.isState_overCoin {ψ : X → Ket α} (h : ∀ x, IsState (ψ x)) : IsState (overCoin ψ) := by
  simp [IsState, normSq_overCoin, fun x => (h x).normSq_eq]

/-- **Squared errors average** over a coin that the program reads. -/
theorem average (p : Program (X × α) β) : ∃ q : Program (X × α) β, q.cost ≤ p.cost + 2 ^ 8 * len X ∧
    ∀ H (ψ : X → Ket α) (ε : X → ℝ) (b : β), (∀ x, IsState (ψ x)) → (∀ x, p.Sends H (ε x) (value x ⊠ state (ψ x)) (value b)) →
      q.Sends H (√((∑ x, ε x ^ 2) / Fintype.card X)) (state (overCoin ψ)) (value b) := by
  obtain ⟨W, reads, hW⟩ := p.runs.readsFirst
  refine ⟨withOutput reads _ (IsWiring.assoc.symm.trans .comm), le_rfl, fun H ψ ε b unit h => .of_state (Real.sqrt_nonneg _) ?_⟩
  rw [(isState_overCoin unit).norm₂_eq, mul_one, norm₂_eq_sqrt, value, not_among, normSq_part_among]
  refine Real.sqrt_le_sqrt ((outcomeProb_comp_equiv (controlled (W H) *ᵥ overCoin ψ) (fun y => ¬y.2.1 = b)
    ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodComm _ _))).trans_le ?_)
  rw [controlled_overCoin, outcomeProb_eq_sum_fst, Finset.sum_div]
  refine Finset.sum_le_sum fun x _ => (outcomeProb_smul (uniformKet X x) (W H x *ᵥ ψ x) _).trans_le ?_
  rw [norm_uniformKet_sq, inv_mul_eq_div, hW]
  gcongr
  have := h x
  rw [← state_ket, ← state_tensor] at this
  exact this.outcomeProb_le ((isState_ket x).tensor (unit x))

end Program
end Shared.Quantum
