import ShiftConjugacy.NegativeCoefficients.Hubs.Operations
/-!
Hubs that are graphs. If the satellites are rich and are joined to the hub both ways, then the first returns grow and
the whole graph is rich. Recoding pushes the edges out of the hub beyond any time K, and turns the first returns shorter
than K into loops (`Hub.push`).
-/
namespace ShiftConjugacy
open PowerSeries Matrix Finset Filter
noncomputable section

/-- A finite set of edges of positive length. -/
structure Edges (x : Series) : Prop where
  mem : x ∈ polys
  nonneg : 0 ≤ x
  const : constantCoeff x = 0

section
variable {x y : Series}
theorem Edges.zero : Edges 0 := ⟨zero_mem _, le_rfl, map_zero _⟩
theorem Edges.add (h : Edges x) (h' : Edges y) : Edges (x + y) :=
  ⟨add_mem h.mem h'.mem, add_nonneg h.nonneg h'.nonneg, by simp [h.const, h'.const]⟩
theorem Edges.mul_right (h : Edges x) (hy : y ∈ polys) (h0 : 0 ≤ y) : Edges (x * y) :=
  ⟨mul_mem h.mem hy, mul_nonneg h.nonneg h0, by simp [h.const]⟩
theorem Edges.mul_left (h : Edges x) (hy : y ∈ polys) (h0 : 0 ≤ y) : Edges (y * x) := mul_comm x y ▸ h.mul_right hy h0
theorem Edges.mul (h : Edges x) (h' : Edges y) : Edges (x * y) := h.mul_right h'.mem h'.nonneg
theorem Edges.ite {p : Prop} [Decidable p] (h : Edges x) (h' : Edges y) : Edges (if p then x else y) := by
  split_ifs <;> assumption
theorem edges_X_pow {n : ℕ} (h : 1 ≤ n) : Edges (X ^ n) := ⟨by mem, X_pow_nonneg n, const_of_dvd dvd_rfl h⟩
theorem edges_sum {α : Type} {s : Finset α} {f : α → Series} (h : ∀ i, Edges (f i)) : Edges (∑ i ∈ s, f i) :=
  sum_induction _ Edges (fun _ _ => Edges.add) .zero fun i _ => h i
end

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {N : SeriesMatrix ι} {D : Hub ι}

theorem Plain.edges (h : Plain N) (i j : ι) : Edges ((1 - N) i j) :=
  ⟨MatrixIn.one.sub h.polys i j, h.nonneg i j, h.const i j⟩

theorem plain_of_edges (h : ∀ i j, Edges ((1 - N) i j)) : Plain N :=
  ⟨sub_sub_cancel 1 N ▸ MatrixIn.one.sub fun i j => (h i j).mem, fun i j => (h i j).nonneg, fun i j => (h i j).const⟩

/-- The hub is a graph without edges of length 0. -/
structure PlainHub (D : Hub ι) : Prop where
  h : Edges D.h
  a : ∀ j, Edges (D.a j)
  b : ∀ i, Edges (D.b i)
  W : Plain D.W

/-- The satellites form a rich graph that is joined to the hub in both directions. -/
structure RichHub (D : Hub ι) : Prop extends PlainHub D where
  grows : ∀ i j, Grows (D.W⁻¹ i j)
  a_ne : D.a ≠ 0
  b_ne : D.b ≠ 0

theorem Hub.flip_row (D : Hub ι) : D.flip.a ᵥ* D.flip.W⁻¹ = D.W⁻¹ *ᵥ D.b := by
  rw [← vecMul_transpose, transpose_nonsing_inv]; rfl

theorem Hub.firstReturns_eq (D : Hub ι) : D.firstReturns = D.h + D.a ⬝ᵥ (D.W⁻¹ *ᵥ D.b) := by rw [dotProduct_mulVec]; rfl

namespace PlainHub
variable (h : PlainHub D)
include h

theorem plain : Plain D.mat :=
  plain_of_edges (D.one_sub_mat ▸ (forall_bordered Edges).2 ⟨h.h, h.a, h.b, h.W.edges⟩)

theorem presentation : Presentation D.mat := h.plain.presentation

theorem isPolynomial : D.IsPolynomial := ⟨h.h.mem, fun j => (h.a j).mem, fun i => (h.b i).mem, h.W.polys⟩

theorem flip : PlainHub D.flip := ⟨h.h, h.b, h.a, h.W.transpose⟩

theorem a_nonneg : 0 ≤ D.a := fun j => (h.a j).nonneg

theorem b_nonneg : 0 ≤ D.b := fun j => (h.b j).nonneg

theorem row_nonneg : 0 ≤ D.a ᵥ* D.W⁻¹ := h.W.inv_nonneg.vecMul h.a_nonneg

theorem col_nonneg : 0 ≤ D.W⁻¹ *ᵥ D.b := h.W.inv_nonneg.mulVec h.b_nonneg

theorem firstReturns_nonneg : 0 ≤ D.firstReturns :=
  add_nonneg h.h.nonneg (dotProduct_nonneg_of_nonneg h.row_nonneg h.b_nonneg)

theorem le_firstReturns (j : ι) : D.a j * (D.W⁻¹ *ᵥ D.b) j ≤ D.firstReturns :=
  D.firstReturns_eq ▸ (le_dot h.a_nonneg h.col_nonneg j).trans (le_add_of_nonneg_left h.h.nonneg)

theorem firstReturns_const : constantCoeff D.firstReturns = 0 := by
  simp [Hub.firstReturns, dotProduct, h.h.const, fun i => (h.b i).const]

/-- A path avoids the hub, or goes to it, makes some first returns, and leaves it for the last time. -/
theorem inv : D.mat⁻¹ = bordered (geomSeries D.firstReturns) (geomSeries D.firstReturns • (D.a ᵥ* D.W⁻¹))
    (geomSeries D.firstReturns • (D.W⁻¹ *ᵥ D.b))
    (D.W⁻¹ + geomSeries D.firstReturns • vecMulVec (D.W⁻¹ *ᵥ D.b) (D.a ᵥ* D.W⁻¹)) := by
  have e := mul_geomSeries h.firstReturns_const
  generalize geomSeries D.firstReturns = s at e ⊢
  rw [D.firstReturns_eq] at e
  refine inv_eq_right_inv ?_
  rw [Hub.mat, bordered_mul, ← bordered_one]
  apply bordered_congr
  · simp only [neg_dotProduct, dotProduct_smul, smul_eq_mul]; linear_combination e
  · funext j
    simp only [neg_vecMul, vecMul_add, vecMul_smul, vecMul_vecMulVec, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
      smul_eq_mul, Pi.zero_apply, neg_dotProduct]
    linear_combination (D.a ᵥ* D.W⁻¹) j * e
  · simp [mulVec_smul, h.W.acyclic.mul_inv]
  · simp [mul_add, mul_vecMulVec, h.W.acyclic.mul_inv]

end PlainHub

namespace RichHub
variable (h : RichHub D)
include h

theorem flip : RichHub D.flip := ⟨h.toPlainHub.flip, (Rich.transpose ⟨h.W, h.grows⟩).grows, h.b_ne, h.a_ne⟩

theorem row (j : ι) : Grows ((D.a ᵥ* D.W⁻¹) j) :=
  grows_dot h.a_nonneg h.a_ne (fun i => h.W.inv_nonneg i j) fun i => h.grows i j

theorem col (i : ι) : Grows ((D.W⁻¹ *ᵥ D.b) i) := D.flip_row ▸ h.flip.row i

theorem firstReturns : Grows D.firstReturns :=
  D.firstReturns_eq ▸ (grows_dot h.a_nonneg h.a_ne h.col_nonneg h.col).mono (le_add_of_nonneg_left h.h.nonneg)

theorem rich : Rich D.mat := by
  have h1 := one_le_geomSeries h.firstReturns_nonneg
  refine ⟨h.plain, ?_⟩
  rw [h.inv, forall_bordered Grows]
  exact ⟨h.firstReturns.mono (le_geomSeries h.firstReturns_nonneg h.firstReturns_const),
    fun j => (h.row j).mono (le_mul_of_one_le_left (h.row_nonneg j) h1),
    fun j => (h.col j).mono (le_mul_of_one_le_left (h.col_nonneg j) h1), fun i j => (h.grows i j).mono
      (le_add_of_nonneg_right (mul_nonneg (geomSeries_nonneg h.firstReturns_nonneg)
        (mul_nonneg (h.col_nonneg i) (h.row_nonneg j))))⟩

end RichHub

/-! ## Pushing the edges out of the hub -/

/-- The hub's edges out, recoded up to time `K`. -/
def Hub.push (D : Hub ι) (K : ℕ) : Hub ι := D.hubMove (truncateVec K (D.a ᵥ* D.W⁻¹)) 0

theorem Hub.push_a (hW : Plain D.W) (K : ℕ) : (D.push K).a = front D.W K (D.a ᵥ* D.W⁻¹) := by
  simp [Hub.push, Hub.hubMove, front, sub_vecMul, hW.acyclic.inv_mul]

@[simp] theorem Hub.push_b (D : Hub ι) (K : ℕ) : (D.push K).b = D.b := by simp [Hub.push, Hub.hubMove]

/-- If all edges out of the hub are long, the short first returns are loops. -/
theorem Hub.dvd_firstReturns_sub {z : Series} (h : ∀ j, z ∣ D.a j) : z ∣ D.firstReturns - D.h := by
  rw [D.firstReturns_eq, add_sub_cancel_left]; exact dvd_dot h _

/-- A signed hub row becomes non-negative, if the paths before time `K` make up for its negative terms. -/
theorem plainHub_push {K : ℕ} (hD : D.IsPolynomial) (hW : Plain D.W) (hb : ∀ i, Edges (D.b i)) (hK : 1 ≤ K)
    (h0 : constantCoeff D.h = 0) (hξ : 0 ≤ truncateVec K (D.a ᵥ* D.W⁻¹)) (hf : ∀ k < K, 0 ≤ coeff k D.firstReturns)
    (ha : ∀ j k, K ≤ k → 0 ≤ coeff k (D.a j)) (hh : ∀ k, K ≤ k → 0 ≤ coeff k D.h) : PlainHub (D.push K) := by
  have hp : (D.push K).IsPolynomial := hD.hubMove (truncateVec_polys _ _) .zero
  have hd : ∀ j, X ^ K ∣ (D.push K).a j := by rw [Hub.push_a hW]; exact dvd_front _ _ _
  have he : (D.push K).h = D.h + truncateVec K (D.a ᵥ* D.W⁻¹) ⬝ᵥ D.b := by simp [Hub.push, Hub.hubMove]
  have hx : Edges (truncateVec K (D.a ᵥ* D.W⁻¹) ⬝ᵥ D.b) :=
    edges_sum fun i => (hb i).mul_left (truncate_mem_polys _ _) (hξ i)
  refine ⟨⟨hp.h, nonneg_iff_coeff.2 fun k => ?_, by rw [he, map_add, h0, hx.const, add_zero]⟩,
    fun j => ⟨hp.a j, ?_, const_of_dvd (hd j) hK⟩, by simpa using hb, hW⟩
  · by_cases hk : k < K
    · rw [← coeff_congr (Hub.dvd_firstReturns_sub hd) hk, Hub.push,
        Hub.firstReturns_hubMove hW.acyclic.unit]; exact hf k hk
    · rw [he, map_add]; exact add_nonneg (hh k (by omega)) (coeff_nonneg hx.nonneg k)
  · rw [Hub.push_a hW]
    exact front_nonneg hW.nonneg hξ (by simpa [hW.acyclic.inv_mul] using ha) j

theorem PlainHub.push (h : PlainHub D) {K : ℕ} (hK : 1 ≤ K) : PlainHub (D.push K) :=
  plainHub_push h.isPolynomial h.W h.b hK h.h.const (fun j => truncate_nonneg (h.row_nonneg j) K)
    (fun k _ => coeff_nonneg h.firstReturns_nonneg k)
    (fun j k _ => coeff_nonneg (h.a j).nonneg k) fun k _ => coeff_nonneg h.h.nonneg k

end
end ShiftConjugacy
