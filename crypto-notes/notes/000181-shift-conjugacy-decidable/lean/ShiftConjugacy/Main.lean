import ShiftConjugacy.Algorithm
import ShiftConjugacy.Algorithm.ForbiddenWords
import ShiftConjugacy.FinitelyManyClasses
import ShiftConjugacy.Examples
import ShiftConjugacy.Subshifts
import ShiftConjugacy.Periods.ProductFormula
import ShiftConjugacy.Completeness.ClosedWordResidues
/-!
# The theorems

Each statement of `Statements`, from the main results of the file named above it.
-/
namespace ShiftConjugacy

/-! ## Conjugacy is decidable (`Algorithm`) -/

theorem conjugacy_decidable : ConjugacyDecidable := Algorithm.computablePred_conjugate

theorem conjugacy_decidable_from_words : ConjugacyDecidableFromWords :=
  Algorithm.computablePred_conjugate.computable_of_manyOneReducible Algorithm.words_reduce_to_graphs

/-! ## When no period is missing (`Corollaries`) -/

theorem all_periods : AllPeriods := fun _ _ hA hB equivalent periods =>
  let ⟨_, e⟩ := shiftEquivalent_iff.1 equivalent
  conjugate_of_all_periods hA hB e.isEquivalence periods

theorem full_shift : FullShift := fun A d hd det =>
  conjugate_fullShift hd ((Periods.charpolyRev_eq_linear_iff _ d).1 (by rw [← det_presentation, det, map_natCast]))

theorem two_by_two_or_positive : TwoByTwoOrPositive := fun _ _ hA shape hB equivalent =>
  let ⟨_, e⟩ := shiftEquivalent_iff.1 equivalent
  conjugate_of_two_by_two_or_positive hA shape hB e

theorem baker_pairs : BakerPairs := fun _ => conjugate_baker

/-! ## When periods are missing (`Criterion`, `NamedClass`, `FinitelyManyClasses`) -/

theorem product_formula : ProductFormula := fun A _ _ => det_presentation_eq_prod A

theorem obstruction_group_finite : ObstructionGroupFinite := fun _ hA => ⟨hA.finite_missing, hA.finite_ob⟩

theorem orbit_counts_invariant : OrbitCountsInvariant := fun _ _ =>
  ⟨orbitCount_eq_iff_det_eq, fun ⟨φ⟩ => orbitCount_eq_of_iso φ⟩

theorem criterion : Criterion :=
  ⟨invariants, fun _ _ _ => hasInvariant_iff,
    { computable := exists_invariants_algorithm
      additive := fun φ ψ _ => congrArg (Ob.mk _) (invariants_trans φ ψ)
      complete := fun φ hA hB order => by rw [mk_invariants hA, neg_eq_zero, realizable_iff_ob_eq_zero hA hB order] }⟩

theorem finite_index : FiniteIndex := fun A hA =>
  have := hA.finite_ob
  have divides := relIndex_realizable_dvd hA
  ⟨realizableSubgroup A, orderSubgroup A, fun _ => .rfl, fun _ => .rfl, fun _ => Realizable.isOrderIso,
    ⟨ne_zero_of_dvd_ne_zero Nat.card_pos.ne' divides⟩, Nat.le_of_dvd Nat.card_pos divides⟩

theorem finitely_many_classes : FinitelyManyClasses := fun _ => exists_conjugacy_representatives

/-! ## Two shifts that miss the period 2 (`Examples`) -/

open Examples.KimRoush in
theorem kim_roush_bit : KimRoushBit := ⟨mixing_A, mixing_B, first_counts, card_ob, not_realizable⟩

open Examples.TwoFixedPoints in
theorem harmless_missing_period : HarmlessMissingPeriod := ⟨mixing, missing_iff, card_ob⟩

/-! ## The classical theorems (`Subshifts`, `Williams`, `DimensionModules`) -/

theorem curtis_hedlund_lyndon : CurtisHedlundLyndon := fun A B =>
  isConjugacy_iff_isHomeomorph (X := edgeSubshift A) (Y := edgeSubshift B) (isCompact_edgeShift A)

theorem williams : Williams := fun _ _ => conjugate_iff_steps.trans strongShiftEquivalent_iff.symm

theorem krieger : Krieger := fun _ _ => shiftEquivalent_iff.trans
  ⟨fun ⟨_, e⟩ => let ⟨φ, order, _⟩ := e.exists_orderIso 0; ⟨φ, order⟩,
    fun ⟨_, order⟩ => let ⟨R, _, _, e⟩ := order.exists_matrix; ⟨R, e⟩⟩

theorem conjugacy_induces_iso : ConjugacyInducesIso := fun _ _ _ conjugacy =>
  let ⟨_, _, φ, _, _, order, induces⟩ := conjugacy.decompose
  ⟨φ, order, fun _ => ⟨(·.unique induces), (· ▸ induces)⟩⟩

end ShiftConjugacy
