import PlantedClique.Security.Sizes
import Shared.LinearAlgebra.OperatorNormBounds

/-!
# What a reduction can compute from hidden sets

A partitioned instance (Definition 10.3) is a hypergraph with a hidden set in each of its parts. It gives a reduction
noise plus a small multiple of the indicator of the product of these sets. The reduction does not know the sets, but it
can apply any short linear map to that indicator (Lemma 13.7). We call the result a *readout*.

Readouts can be added and multiplied. A set that is not needed is summed over. Since it has nearly √n vertices, this
costs only a polylogarithmic factor, and the definition allows such a factor for every set.
-/

noncomputable section

namespace PlantedClique.Params

open Finset Function Matrix
open scoped Kronecker

variable (L : Params) {I I' : Type} [Fintype I] [Fintype I'] {j j' : ℕ} {Λ Λ' : ℝ}

/-- A supply of hidden sets, each with `s₀` out of `n` vertices. -/
abbrev HiddenSets : Type := ℕ → Subsets L.n L.s₀

instance : Nonempty (Subsets L.n L.s₀) :=
  ⟨Set.powersetCard.ofFinEmb _ _ (Fin.castLEEmb (Nat.le_of_dvd L.n_pos L.s₀_dvd_n))⟩

/-- The product of the first `j` hidden sets. -/
def box (j : ℕ) (S : L.HiddenSets) : Finset (Fin j → Fin L.n) := Fintype.piFinset fun l => (S l).1

/-- One matrix takes the indicator of this product to the vector `g S`, whatever the sets `S` are. Its norm is at most
`Λ`, apart from an allowance of a factor ν² for each set. -/
def Readout (j : ℕ) (Λ : ℝ) (g : L.HiddenSets → I → ℝ) : Prop :=
  ∃ A : Matrix I (Fin j → Fin L.n) ℝ, A.opNorm ≤ Λ * L.ν ^ (2 * j) ∧ ∀ S i, g S i = ∑ x ∈ L.box j S, A i x

theorem card_box (j : ℕ) (S : L.HiddenSets) : #(L.box j S) = L.s₀ ^ j := by simp [box]

/-- A sum over a product of sets can be done in two stages. -/
theorem sum_box_add (S : L.HiddenSets) (f : (Fin j → Fin L.n) × (Fin j' → Fin L.n) → ℝ) :
    ∑ x ∈ L.box (j + j') S, f ((Fin.appendEquiv j j').symm x)
      = ∑ x ∈ L.box j S, ∑ y ∈ L.box j' fun l => S (j + l), f (x, y) := by
  rw [← sum_product]
  exact sum_equiv (Fin.appendEquiv j j').symm (by simp [box, Fin.forall_fin_add]) fun _ _ => rfl

namespace Readout

variable {L} {g : L.HiddenSets → I → ℝ} {g' : L.HiddenSets → I' → ℝ}

theorem nonneg (h : L.Readout j Λ g) : 0 ≤ Λ :=
  let ⟨A, short, _⟩ := h
  nonneg_of_mul_nonneg_left (A.opNorm_nonneg.trans short) (by positivity)

/-- A constant needs no hidden set, and its norm is its length. -/
theorem const (c : I → ℝ) : L.Readout 0 (l2Norm c) fun _ => c :=
  ⟨vecMulVec c fun _ => 1, by simp [opNorm_vecMulVec, l2Norm_const], by simp [vecMulVec_apply, card_box]⟩

/-- A linear image of a readout. -/
theorem mulVec (h : L.Readout j Λ g) {B : Matrix I' I ℝ} {b : ℝ} (hB : B.opNorm ≤ b) :
    L.Readout j (b * Λ) fun S => B *ᵥ g S := by
  obtain ⟨A, short, reads⟩ := h
  refine ⟨B * A, (opNorm_mul_le_of_le hB short).trans_eq (mul_assoc _ _ _).symm, fun S i => ?_⟩
  simp only [Matrix.mulVec, dotProduct, reads, mul_sum, Matrix.mul_apply]
  exact sum_comm

/-- Some of the entries of a readout. -/
theorem select (h : L.Readout j Λ g) {pick : I' → I} (distinct : Injective pick) :
    L.Readout j Λ fun S i => g S (pick i) :=
  let ⟨A, short, reads⟩ := h
  ⟨A.submatrix pick id, (A.opNorm_submatrix_le distinct injective_id).trans short, fun S _ => reads S _⟩

/-- The sum of two readouts that use the same hidden sets. -/
theorem add {g' : L.HiddenSets → I → ℝ} (h : L.Readout j Λ g) (h' : L.Readout j Λ' g') :
    L.Readout j (Λ + Λ') fun S => g S + g' S := by
  obtain ⟨A, short, reads⟩ := h
  obtain ⟨A', short', reads'⟩ := h'
  exact ⟨A + A', by linarith [A.opNorm_add_le A'], by simp [reads, reads', sum_add_distrib]⟩

/-- The tensor product of two readouts that use different hidden sets. -/
theorem outer (h : L.Readout j Λ g) (h' : L.Readout j' Λ' g') :
    L.Readout (j + j') (Λ * Λ') fun S => outer (g S) (g' fun l => S (j + l)) := by
  have := h.nonneg
  obtain ⟨A, short, reads⟩ := h
  obtain ⟨A', short', reads'⟩ := h'
  refine ⟨(A ⊗ₖ A').submatrix id (Fin.appendEquiv j j').symm, ?_, fun S i => ?_⟩
  · grw [opNorm_submatrix_le _ injective_id (Equiv.injective _), opNorm_kronecker, short, short']
    exact le_of_eq (by ring)
  · simp only [PlantedClique.outer, reads, reads', sum_mul_sum]
    exact (L.sum_box_add S ((A ⊗ₖ A') i)).symm

/-- Spare hidden sets are summed over. That uses up less than their allowance. -/
theorem spare (h : L.Readout j Λ g) (j' : ℕ) (le : Λ ≤ Λ' * L.ν ^ j') : L.Readout (j + j') Λ' g := by
  -- The sum over the spare sets, divided by its number of terms, is the constant 1.
  have total : L.Readout j' (1 / L.ν ^ j') fun _ (_ : Unit) => 1 := by
    refine ⟨vecMulVec (fun _ => 1) fun _ => 1 / L.s₀ ^ j', ?_, by simp [vecMulVec_apply, card_box, L.s₀_pos.ne']⟩
    calc _ = √((L.n : ℝ) ^ j') / L.s₀ ^ j' := by simp [opNorm_vecMulVec, l2Norm_const, div_eq_mul_inv]
      _ ≤ (L.s₀ * L.ν) ^ j' / L.s₀ ^ j' := by grw [L.sqrt_n_pow_le]
      _ = _ := by rw [mul_pow, pow_mul']; field_simp
  -- Multiply by it.
  obtain ⟨A, short, reads⟩ := (h.outer total).select (pick := (·, ())) fun _ _ same => congrArg Prod.fst same
  refine ⟨A, ?_, fun S i => (mul_one _).symm.trans (reads S i)⟩
  grw [short, le, mul_one_div, mul_div_cancel_right₀ _ (by positivity)]

theorem mono (h : L.Readout j Λ g) (more : j ≤ j') (le : Λ ≤ Λ') : L.Readout j' Λ' g := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le more
  exact h.spare d (le.trans (le_mul_of_one_le_right (h.nonneg.trans le) (one_le_pow₀ L.one_le_ν)))

end Readout

end PlantedClique.Params
