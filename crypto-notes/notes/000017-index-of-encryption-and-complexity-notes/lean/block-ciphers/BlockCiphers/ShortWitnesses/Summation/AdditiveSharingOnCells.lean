import BlockCiphers.ShortWitnesses.Summation.CellsSharingsAndGrids
import Foundations.Bits.Linear
import Foundations.Math.Span

/-! Every system of cells has an additive sharing (`nonempty_sharing`): a function is split into uniform summands,
which are expressed by coefficients on each cell. Correcting every cell according to the bit of its owner gives the
distribution of a fresh sharing of the correspondingly shifted function. -/

open scoped Classical

noncomputable section

namespace Pke.Kdm.Cells

variable (g : Cells) {O : Type}

/-- For each cell, coefficients that express a function on the cell and are determined by its values there. -/
private theorem exists_coefficients : ∃ sh : g.Θ × g.Fs → (g.Word → F2) →ₗ[F2] g.U → F2,
    (∀ Φ ∈ g.span, ∀ θ z, ∑ u, g.basic z u * sh (θ, g.restr z θ) Φ u = Φ z) ∧
      ∀ c Φ, (∀ z, g.restr z c.1 = c.2 → Φ z = 0) → sh c Φ = 0 := by
  classical
  let comb : (g.U → F2) →ₗ[F2] g.Word → F2 := Fintype.linearCombination F2 fun u z => g.basic z u
  let onCell (c : g.Θ × g.Fs) : (g.Word → F2) →ₗ[F2] g.Word → F2 :=
    LinearMap.mulLeft F2 fun z => if g.restr z c.1 = c.2 then 1 else 0
  choose inv hinv using fun c => exists_apply_eq_of_mem_range (onCell c ∘ₗ comb)
  refine ⟨fun c => inv c ∘ₗ onCell c, fun Φ hΦ θ z => ?_, fun c Φ h => ?_⟩
  · obtain ⟨a, rfl⟩ : Φ ∈ LinearMap.range comb := by rwa [Fintype.range_linearCombination]
    have onCell_apply (Φ : g.Word → F2) : onCell (θ, g.restr z θ) Φ z = Φ z := by simp [onCell]
    have comb_apply (b : g.U → F2) : ∑ u, g.basic z u * b u = comb b z := by
      simp [comb, Fintype.linearCombination_apply, mul_comm]
    have value := congrFun (hinv (θ, g.restr z θ) _ ⟨a, rfl⟩) z
    simpa only [LinearMap.comp_apply, onCell_apply, comb_apply] using value
  · have vanish : onCell c Φ = 0 := funext fun z => by simpa [onCell] using h z
    rw [LinearMap.comp_apply, vanish, map_zero]

/-- The splitting of a function over the positions, given by a map defined on all arguments. -/
private theorem exists_split : ∃ T : (g.Θ × g.Fs → O) → O → (g.Word → F2) → g.Θ → g.span,
    ∀ own j Φ, g.Owned own j Φ → ∑ θ, (T own j Φ θ : g.Word → F2) = Φ ∧
      ∀ θ z, own (θ, g.restr z θ) ≠ j → (T own j Φ θ : g.Word → F2) z = 0 := by
  classical
  choose T mem hT using fun own j Φ (h : g.Owned (O := O) own j Φ) => h
  refine ⟨fun own j Φ θ => if h : g.Owned own j Φ then ⟨T own j Φ h θ, mem own j Φ h θ⟩ else 0, fun own j Φ h => ?_⟩
  simpa only [h, dite_true] using hT own j Φ h

theorem nonempty_sharing (O : Type) [Fintype O] : Nonempty (g.Sharing O) := by
  classical
  obtain ⟨sh, value, vanish⟩ := g.exists_coefficients
  obtain ⟨T, hT⟩ := g.exists_split (O := O)
  obtain ⟨θ₁⟩ := g.neΘ
  -- uniform summands adding up to Ψ
  let part (σ : g.Θ → g.span) (Ψ : g.Word → F2) : g.Θ → g.Word → F2 :=
    (fun θ => (σ θ : g.Word → F2)) + Pi.single θ₁ (Ψ + ∑ θ, (σ θ : g.Word → F2))
  refine ⟨{ Coin := g.Θ → g.span
            deal := fun σ Ψ c => sh c (part σ Ψ c.1)
            corr := fun own Φ c => sh c (T own (own c) (Φ (own c)) c.1)
            opens := fun σ Ψ hΨ z => ?_
            switch := fun own Ψ Φ hΦ β => ?_ }⟩
  · have mem (θ : g.Θ) : part σ Ψ θ ∈ g.span := by
      simp only [part, Pi.add_apply, Pi.single_apply]
      refine add_mem (σ θ).2 ?_
      split_ifs
      · exact add_mem hΨ (sum_mem fun θ _ => (σ θ).2)
      · exact Submodule.zero_mem _
    have total : ∑ θ, part σ Ψ θ = Ψ := by
      simp only [part, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true]
      rw [add_comm Ψ, CharTwo.add_cancel_left]
    simp only [value _ (mem _), ← Finset.sum_apply, total]
  · let t : g.Θ → g.span := fun θ => ∑ j, β j • T own j (Φ j) θ
    have total : ∑ θ, (t θ : g.Word → F2) = ∑ j, β j • Φ j := by
      simp only [t, Submodule.coe_sum, Submodule.coe_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.smul_sum, (hT own j _ (hΦ j)).1]
    have shift (σ : g.Θ → g.span) (θ : g.Θ) : part (σ + t) (Ψ + ∑ j, β j • Φ j) θ = part σ Ψ θ + t θ := by
      simp only [part, Pi.add_apply, Submodule.coe_add, Finset.sum_add_distrib, total]
      rw [add_add_add_comm Ψ, CharTwo.add_self_eq_zero, add_zero, add_right_comm]
    have owned (c : g.Θ × g.Fs) : sh c (t c.1) = β (own c) • sh c (T own (own c) (Φ (own c)) c.1) := by
      simp only [t, Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul]
      refine Fintype.sum_eq_single _ fun j ne => ?_
      rw [vanish c _ fun z hz => (hT own j _ (hΦ j)).2 c.1 z (by rw [hz]; exact ne.symm), smul_zero]
    rw [← law_comp (law_add_right t) fun σ c => sh c (part σ (Ψ + ∑ j, β j • Φ j) c.1)]
    exact law_congr fun σ => funext fun c => by rw [shift, map_add, owned]

end Pke.Kdm.Cells
