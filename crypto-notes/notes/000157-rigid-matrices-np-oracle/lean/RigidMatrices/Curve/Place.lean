import RigidMatrices.Curve.Normalization
import RigidMatrices.Curve.Tower.Inert

/-!
# The residue field

The function `π(v)` has at most `n · deg π` zeros. If `π` stays prime in the tower, then a single zero already has that
degree. So it is the only one: `π(v)` generates a maximal ideal, whose residue field is the large field of the paper.
-/

noncomputable section

namespace RigidMatrices.Curve

open Laurent Module Polynomial
open scoped LaurentSeries

variable {K : Type} [Field K] {ℓ j : ℕ} {π : K[X]}

/-- A proper ideal of finite index is maximal, if none of the maximal ideals above it has a smaller index. -/
private theorem isMaximal_of_card_le {R : Type} [CommRing R] {I : Ideal R} [Finite (R ⧸ I)] (proper : I ≠ ⊤)
    (large : ∀ Q : Ideal R, Q.IsMaximal → I ≤ Q → Finite (R ⧸ Q) → Nat.card (R ⧸ I) ≤ Nat.card (R ⧸ Q)) :
    I.IsMaximal := by
  obtain ⟨Q, maximal, le⟩ := Ideal.exists_le_maximal I proper
  have onto := Ideal.Quotient.factor_surjective le
  have injective := (onto.bijective_of_nat_card_le (large Q maximal le (.of_surjective _ onto))).1
  refine le_antisymm (a := Q) (fun f mem => Ideal.Quotient.eq_zero_iff_mem.1 (injective ?_)) le ▸ maximal
  rwa [Ideal.Quotient.factor_mk, map_zero, Ideal.Quotient.eq_zero_iff_mem]

/-- A function with poles has zeros. -/
private theorem IsLattice.not_isUnit {n a c : ℕ} {R : Subalgebra K (Fin n → K)⸨X⸩} (hR : IsLattice R c)
    (points : 0 < n) {u : R} (monic : Leading a 1 u.val) (poles : 0 < a) : ¬IsUnit u := fun unit => by
  obtain ⟨w, inverse⟩ := unit.exists_right_inv
  have inverse : u.val * w.val = 1 := congrArg Subtype.val inverse
  have one : Leading 0 1 (u.val * w.val) := by simpa [inverse] using leading_v_pow (𝔸 := Fin n → K) 0
  rw [hR.discrete w w.2 (.of_mul monic (one.1.mono (by omega)))] at one
  simpa using congrFun one.2 ⟨0, points⟩

/-- **The place `Q`.** At every level, the function `u = π(v)` generates a maximal ideal. -/
theorem Tower.exists_place [Fintype K] (T : Tower K ℓ ((ℓ + 1) ^ j)) (monic : π.Monic) (positive : 0 < π.natDegree)
    (inert : StaysPrime ℓ π) : ∃ u : T.regular j, Leading π.natDegree 1 u.val ∧ (Ideal.span {u}).IsMaximal := by
  have lattice := T.isTame.toIsLattice
  choose! x coordinate using fun i (le : i ≤ j) =>
    (⟨⟨_, ring_le_regular (T.x_mem le)⟩, rfl⟩ : ∃ x : T.regular j, x.val = T.x i)
  have steps (i : ℕ) (hi : i < j) : FermatStep ℓ (x i) (x (i + 1)) := by
    have := T.step i
    rw [← coordinate i hi.le, ← coordinate (i + 1) hi] at this
    exact Subtype.ext this
  obtain ⟨u, eq⟩ : ∃ u, u = aeval (x 0) π := ⟨_, rfl⟩
  have leading : Leading π.natDegree 1 u.val := by
    have : u.val = aeval v π := by
      rw [← T.x_zero, ← coordinate 0 j.zero_le, eq]
      exact (aeval_algHom_apply (T.regular j).val _ _).symm
    simpa [this, monic.leadingCoeff] using leading_aeval (𝔸 := Fin ((ℓ + 1) ^ j) → K) π
  obtain ⟨_, few⟩ := lattice.card_quotient_le leading
  have proper := Ideal.span_singleton_ne_top (lattice.not_isUnit (Nat.pow_pos ℓ.succ_pos) leading positive)
  refine ⟨u, leading, isMaximal_of_card_le proper fun Q _ le _ => few.trans ?_⟩
  -- The residues of the coordinates are a point of the tower above the zero of `π`.
  let := Ideal.Quotient.field Q
  simpa [pow_mul'] using inert (T.regular j ⧸ Q) (fun i => Ideal.Quotient.mkₐ K Q (x i)) j
    (by rw [aeval_algHom_apply, ← eq]; exact Ideal.Quotient.eq_zero_iff_mem.2 (le (Ideal.mem_span_singleton_self u)))
    fun i hi => (steps i hi).map (Ideal.Quotient.mk Q)

end RigidMatrices.Curve
