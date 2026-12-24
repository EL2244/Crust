import EarlyWarning.Statements.Sanity
import EarlyWarning.Background.Columns
import EarlyWarning.Limit.Boxes
import EarlyWarning.MergeTrees

/-! # The classes of decoders have members -/

noncomputable section
namespace EarlyWarning
open Matrix

/-- Prange's iteration as a tree: two leaves, each with the zero vector alone. -/
def prangeChoices {H : ParityCheck} {chosen : Row ↪ Position} (independent : IsUnit (H.submatrix id chosen)) : MergeChoices H where
  extra := 0
  appended := 0
  chosen := chosen.trans .inl
  independent := independent
  tree := .node (.leaf [0]) (.leaf [0]) 0 fun _ _ _ _ => true
  two_leaves := le_rfl

/-- The one sum of these two leaves is the solution on the chosen columns. -/
theorem MergeChoices.extend_zero_add {H : ParityCheck} (m : MergeChoices H) (y : Syndrome) :
    m.extend (y - 0) 0 + m.extend 0 0 = solveOn (fromCols H m.appended) m.chosen y := by
  simp only [extend, solveOn, mulVec_zero, sub_zero, zero_add, Function.extend_zero, add_zero]

theorem prange_isMergeTreeDecoder (coins) : IsMergeTreeDecoder coins prange 1 3 := fun X v _ => by
  classical
  generalize parityCheck X = H
  refine ⟨fun chosen => if h : IsUnit (H.submatrix id chosen) then [prangeChoices h] else [], fun chosen e found => ?_,
    fun chosen m hm => ?_, Law.ex_le_const _ fun chosen => Law.ex_le_const _ fun e => ?_⟩
  · obtain ⟨independent, solved⟩ := Option.ite_none_right_eq_some.1 found
    refine ⟨prangeChoices independent, by simp only [dite_eq_left independent, List.mem_singleton], List.mem_singleton.2 ?_⟩
    have outside : ∀ i ∉ Set.range (chosen.trans .inl), Sum.elim e (0 : Fin 0 → 𝔽) i = 0
      | .inl i, hi => Option.some.inj solved ▸ solveOn_eq_zero H _ fun ⟨r, hr⟩ => hi ⟨r, congrArg Sum.inl hr⟩
    have := solveOn_mulVec (H := fromCols H (0 : Matrix Row (Fin 0) 𝔽)) (chosen := chosen.trans .inl) independent outside
    rw [fromCols_mulVec_sumElim, zero_mulVec, add_zero] at this
    exact (((prangeChoices independent).extend_zero_add _).trans this).symm
  · dsimp only at hm
    split_ifs at hm
    exacts [List.mem_singleton.1 hm ▸ le_rfl, (List.not_mem_nil hm).elim]
  · dsimp only
    split_ifs with h
    · rw [List.map_singleton, List.sum_singleton, show (prangeChoices h).tree.totalLength _ _ = 3 from rfl, Nat.cast_ofNat]
    · norm_num

theorem IsMergeTreeDecoder.mono {Coins : Type} {coins : Law Coins} {A : Decoder Coins} {d d' : ℕ} {T T' : ℝ}
    (h : IsMergeTreeDecoder coins A d T) (deeper : d ≤ d') (larger : T ≤ T') : IsMergeTreeDecoder coins A d' T' :=
  fun X v hv => (h X v hv).imp fun _ ⟨found, depth, size⟩ => ⟨found, fun c m hm => (depth c m hm).trans deeper, size.trans larger⟩

theorem prange_merges_lists : PrangeMergesLists := fun coins =>
  ⟨prange_isMergeTreeDecoder coins, (warns_at_178 _ coins).1.2 prange
    ((merge_trees_are_within_baseline _ coins prange 40.5).1 ((prange_isMergeTreeDecoder coins).mono (by decide) (by numerical))).2⟩

theorem strong_monotone_decoders_exist : StrongMonotoneDecodersExist := fun _ _ =>
  ⟨Limit.finding fun _ => True, Limit.finding_monotone (V := .univ) (fun _ _ => trivial)
    (by rw [Finset.card_univ, card_position, t_eq]; numerical)⟩

theorem guessing_does_not_decode : GuessingDoesNotDecode := fun guess => by
  refine Law.ex_le_const _ fun H => (Law.ex_comm _ (guess H) _).trans_le (Law.ex_le_const _ fun x => ?_)
  have mass := Merging.mass_firstEntries_le t_eq.le fun i => x (.inl (i.castLE (Nat.sub_le k 24)))
  refine le_trans (Law.pr_mono (χ t) (E := (x = ·)) fun e h => by rw [h]) (mass.trans ?_)
  rw [t_eq]
  exact (mul_le_of_le_one_right (by numerical) (pow_le_one₀ (by numerical) (by numerical))).trans (by numerical)

end EarlyWarning
