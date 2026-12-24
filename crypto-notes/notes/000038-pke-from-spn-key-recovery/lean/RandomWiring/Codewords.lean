import RandomWiring.Definitions.Admissible
import RandomWiring.Words

/-!
# Codewords of an MDS matrix

The words at any half of the ports of a node can be chosen freely, and they determine the words at the other ports.
-/

namespace RandomWiring
open Complexity Finset

variable {F : Type} [Words F] {a : ℕ} {S : Equiv.Perm F} {M : Matrix (Fin a) (Fin a) F}

/-! ## Ports and wires -/

@[simp] theorem codeword_inl (z : Fin a → F) (j : Fin a) : codeword M z (.inl j) = z j := rfl

@[simp] theorem codeword_inr (z : Fin a → F) (i : Fin a) : codeword M z (.inr i) = M.mulVec z i := rfl

@[simp] theorem codeword_zero (q : Port a) : codeword M 0 q = 0 := by
  cases q <;> simp

theorem codeword_add (z z' : Fin a → F) (q : Port a) : codeword M (z + z') q = codeword M z q + codeword M z' q := by
  cases q <;> simp [Matrix.mulVec_add]

theorem codeword_smul (c : F) (z : Fin a → F) (q : Port a) : codeword M (c • z) q = c * codeword M z q := by
  cases q <;> simp [Matrix.mulVec_smul]

@[simp] theorem opposite_inl (j i : Fin a) : opposite (.inl j) i = .inr i := rfl

@[simp] theorem opposite_inr (j i : Fin a) : opposite (.inr j) i = .inl i := rfl

@[simp] theorem across_inl (κ x : F) (j : Fin a) : across S κ (.inl j) x = S.symm x + κ := rfl

@[simp] theorem across_inr (κ x : F) (i : Fin a) : across S κ (.inr i) x = S (x + κ) := rfl

/-! ## Minors -/

namespace IsMDS

theorem ne_zero (mds : IsMDS M) (i j : Fin a) : M i j ≠ 0 := by
  have minor := mds 1 (Function.Embedding.oneEmbeddingEquiv.symm i) (Function.Embedding.oneEmbeddingEquiv.symm j)
  rwa [Matrix.det_fin_one] at minor

theorem minor_two (mds : IsMDS M) {i i' j j' : Fin a} (rows : i ≠ i') (columns : j ≠ j') :
    M i j * M i' j' ≠ M i j' * M i' j := by
  have minor := mds 2 (.embFinTwo rows) (.embFinTwo columns)
  rwa [Matrix.det_fin_two, sub_ne_zero] at minor

theorem isUnit_det (mds : IsMDS M) : IsUnit M.det := (mds a (.refl _) (.refl _)).isUnit

theorem mulVec_injective (mds : IsMDS M) : Function.Injective M.mulVec :=
  Matrix.mulVec_injective_iff_isUnit.2 (M.isUnit_iff_isUnit_det.2 mds.isUnit_det)

/-! ## Prescribing half of the ports -/

/-- A codeword that vanishes at half of the ports is zero. -/
theorem eq_zero_of_vanishes (mds : IsMDS M) {s : Finset (Port a)} (large : a ≤ s.card) {z : Fin a → F}
    (vanishes : ∀ q ∈ s, codeword M z q = 0) : z = 0 := by
  -- The inputs outside `s` and as many outputs in `s` give a square submatrix that annihilates `z`.
  have enough : s.toLeftᶜ.card ≤ s.toRight.card := by
    have := card_toLeft_add_card_toRight (u := s)
    rw [card_compl, Fintype.card_fin]
    omega
  obtain ⟨rows, rows_subset, rows_card⟩ := exists_subset_card_eq enough
  let row := (equivFinOfCardEq rows_card).symm
  let column := s.toLeftᶜ.equivFin.symm
  have minor := mds _ (row.toEmbedding.trans (.subtype _)) (column.toEmbedding.trans (.subtype _))
  have outside : (fun k => z (column k)) = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero minor (funext fun k => ?_)
    calc ∑ l, M (row k) (column l) * z (column l)
        = ∑ j ∈ s.toLeftᶜ, M (row k) j * z j :=
          (Equiv.sum_comp column fun j => M (row k) j * z j).trans (sum_coe_sort _ fun j => M (row k) j * z j)
      _ = ∑ j, M (row k) j * z j := sum_subset (subset_univ _) fun j _ inside => by
          rw [show z j = 0 from vanishes (.inl j) (by simpa using inside), mul_zero]
      _ = 0 := vanishes (.inr (row k)) (mem_toRight.1 (rows_subset (row k).2))
  funext j
  by_cases inside : .inl j ∈ s
  · exact vanishes _ inside
  · simpa using congrFun outside (column.symm ⟨j, by simpa using inside⟩)

/-- Any words at up to half of the ports extend to a codeword. -/
theorem exists_codeword (mds : IsMDS M) {s : Finset (Port a)} (small : s.card ≤ a) (w : Port a → F) :
    ∃ z, ∀ q ∈ s, codeword M z q = w q := by
  obtain ⟨half, subset, card⟩ := exists_superset_card_eq small (by simp)
  have injective : Function.Injective fun z (q : half) => codeword M z q := by
    intro z z' same
    refine LinearBits.add_eq_zero.1 (mds.eq_zero_of_vanishes card.ge fun q mem => ?_)
    rw [codeword_add, LinearBits.add_eq_zero]
    exact congrFun same ⟨q, mem⟩
  obtain ⟨z, hz⟩ := ((Fintype.bijective_iff_injective_and_card _).2 ⟨injective, by simp [card]⟩).2 fun q => w q
  exact ⟨z, fun q mem => congrFun hz ⟨q, subset mem⟩⟩

/-- Some codeword is 1 at the port `p` and 0 at any `a - 1` other ports. -/
theorem exists_unit_codeword (mds : IsMDS M) (p : Port a) {I : Finset (Port a)} (small : I.card < a) (other : p ∉ I) :
    ∃ z, codeword M z p = 1 ∧ ∀ q ∈ I, codeword M z q = 0 := by
  obtain ⟨z, hz⟩ := mds.exists_codeword ((card_insert_le p I).trans small) (Pi.single p 1)
  refine ⟨z, by simpa using hz p (mem_insert_self _ _), fun q mem => ?_⟩
  rw [hz q (mem_insert_of_mem mem), Pi.single_eq_of_ne (ne_of_mem_of_not_mem mem other)]

/-- Column `i` of the inverse matrix is the input whose output is 1 at `i` and 0 elsewhere. -/
theorem mulVec_inv_column (mds : IsMDS M) (i k : Fin a) : M.mulVec (M⁻¹ · i) k = if k = i then 1 else 0 :=
  congrFun₂ (M.mul_nonsing_inv mds.isUnit_det) k i

theorem inv_ne_zero (mds : IsMDS M) (j i : Fin a) : M⁻¹ j i ≠ 0 := by
  intro zero
  have column : (M⁻¹ · i) = 0 := by
    refine mds.eq_zero_of_vanishes (s := disjSum {j} (univ.erase i)) (by simp; omega) ?_
    rintro (k | k) mem
    · obtain rfl : k = j := by simpa using mem
      exact zero
    · rw [codeword_inr, mds.mulVec_inv_column, ite_eq_right (by simpa using mem)]
  simpa [column] using mds.mulVec_inv_column i i

end IsMDS
end RandomWiring
