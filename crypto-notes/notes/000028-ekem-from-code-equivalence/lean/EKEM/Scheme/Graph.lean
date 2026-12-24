import EKEM.Scheme.Words
import EKEM.Background.Forms

/-! # Self-dual codes and skew-symmetric matrices -/

noncomputable section
namespace EKEM
open Matrix Module

variable {T : Matrix (Fin R) (Fin R) F} {C : Submodule F Word}

/-- A self-dual code whose pad is a linear function of the codeword. -/
def IsSelfDual (X : Padded) : Prop := ∃ C θ, Submodule.SelfDual C ∧ X = withPad C θ

theorem IsSelfDual.move {X : Padded} (h : IsSelfDual X) (g : Mask n) (a₁ a₂ : Isometries Block) :
    IsSelfDual (move g a₁ a₂ X) := by
  obtain ⟨C, θ, hC, rfl⟩ := h
  exact ⟨_, _, (QuadraticSpace.Orthogonal.selfDual_smul _).2 hC, move_withPad ..⟩

theorem form_eq_parts (c c' : Word) : form c c' = xPart c ⬝ᵥ zPart c' + zPart c ⬝ᵥ xPart c' := dot_eq_parts c c'

theorem finrank_of_selfDual (h : C.SelfDual) : finrank F C = R := by
  have := h.finrank_eq.trans finrank_word
  omega

theorem selfDual_matrixCode (skew : Tᵀ = -T) : (matrixCode T).SelfDual := by
  have product {c} (hc : c ∈ matrixCode T) (v : Word) : form c v = (zPart v - xPart v ᵥ* T) ⬝ᵥ xPart c := by
    rw [form_eq_parts, mem_matrixCode.1 hc, ← dotProduct_mulVec, ← vecMul_transpose, skew, vecMul_neg,
      ← dotProduct_add, dotProduct_comm, sub_eq_add_neg]
  refine Submodule.ext fun v => ⟨fun h => sub_eq_zero.1 (dotProduct_eq_zero _ fun x => ?_), fun h c hc => ?_⟩
  · have mem : parts.symm (x, x ᵥ* T) ∈ matrixCode T := by simp [mem_matrixCode]
    simpa only [xPart_parts_symm] using (product mem v).symm.trans (h _ mem)
  · rw [product hc, mem_matrixCode.1 h, sub_self, zero_dotProduct]

theorem graph_eq_withPad (T : Matrix (Fin R) (Fin R) F) (t : Fin R → F) :
    graph T t = withPad (matrixCode T) (parts.symm (0, t)) :=
  Submodule.ext fun c => by
    rw [mem_graph, mem_withPad, mem_matrixCode, form_eq_parts]
    simp [dotProduct_comm]

theorem isSelfDual_graph (skew : Tᵀ = -T) (t : Fin R → F) : IsSelfDual (graph T t) :=
  ⟨_, _, selfDual_matrixCode skew, graph_eq_withPad T t⟩

/-- A self-dual code in which no nonzero word has `x = 0` comes from a skew-symmetric matrix. -/
theorem exists_matrixCode (hC : C.SelfDual) (inj : ∀ c ∈ C, xPart c = 0 → c = 0) : ∃ T, Tᵀ = -T ∧ matrixCode T = C := by
  let x := isLinear_xPart.mk' _
  have inj : Function.Injective (x ∘ₗ C.subtype) := fun c c' h =>
    Subtype.ext (sub_eq_zero.1 (inj _ (C.sub_mem c.2 c'.2) ((xPart_sub ..).trans (sub_eq_zero.2 h))))
  choose row hrow using fun i => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [finrank_of_selfDual hC])).1 inj (Pi.single i 1)
  have unit (i) : xPart (row i) = Pi.single i 1 := hrow i
  let T : Matrix (Fin R) (Fin R) F := .of fun i => zPart (row i)
  have skew : Tᵀ = -T := Matrix.ext fun i j => eq_neg_of_add_eq_zero_left <| by
    have := hC.form_eq_zero (row i).2 (row j).2
    rw [form_eq_parts] at this
    simpa [unit, T] using this
  have le : C ≤ matrixCode T := fun c hc => by
    have sum : (⟨c, hc⟩ : C) = ∑ i, xPart c i • row i := inj <| by
      simp only [map_sum, map_smul, hrow]
      exact funext fun j => by simp [x, Finset.sum_apply, Pi.single_apply]
    refine (congrArg (isLinear_zPart.mk' _ ∘ₗ C.subtype) sum).trans (funext fun j => ?_)
    simp [Finset.sum_apply, vecMul, dotProduct, T]
  exact ⟨T, skew, le_antisymm ((selfDual_matrixCode skew).le.trans ((Submodule.ortho_anti le).trans (le_of_eq hC))) le⟩

theorem exists_graph (hC : C.SelfDual) (inj : ∀ c ∈ C, xPart c = 0 → c = 0) (θ : Word) :
    ∃ T t, Tᵀ = -T ∧ graph T t = withPad C θ := by
  obtain ⟨T, skew, rfl⟩ := exists_matrixCode hC inj
  refine ⟨T, T *ᵥ xPart θ + zPart θ, skew, Submodule.ext fun c => ?_⟩
  rw [mem_graph, mem_withPad, mem_matrixCode, form_comm, form_eq_parts]
  exact and_congr_right fun h => by rw [h, dotProduct_add, dotProduct_mulVec, add_comm]

end EKEM
