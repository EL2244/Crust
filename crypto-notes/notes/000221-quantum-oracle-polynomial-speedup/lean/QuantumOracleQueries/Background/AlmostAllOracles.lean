import QuantumOracleQueries.Definitions.Classes
import Shared.Probability.PMF

/-!
# Properties of almost all oracles

Section 8 uses three facts about a random oracle of infinite length. Finitely many of its answers form a random table. Events whose
probabilities fall fast enough happen only finitely often. And an event that is not null becomes likely once finitely many answers
are fixed in the right way.

The answer of the oracle `O` to the string `w` is Mathlib's `O.boolIndicator w`.
-/

noncomputable section
namespace QuantumOracleQueries
open Function MeasureTheory Measure ProbabilityTheory
open Complexity (Lang)
open scoped symmDiff

/-! ## Infinitely many coins -/

/-- One fair coin for each element of `ι`. -/
abbrev fairCoins (ι : Type) : Measure (ι → Bool) := infinitePi fun _ => uniformOn Set.univ

section
variable {ι : Type} [DecidableEq ι] {event : Set (ι → Bool)} {p : ℝ}

/-- The coins in `fixed` can be tossed first, and the others afterwards. -/
theorem measurePreserving_piecewise (fixed : Finset ι) :
    MeasurePreserving (fun f : (ι → Bool) × (ι → Bool) => fixed.piecewise f.1 f.2) ((fairCoins ι).prod (fairCoins ι))
      (fairCoins ι) := by
  have measurable : Measurable fun f : (ι → Bool) × (ι → Bool) => fixed.piecewise f.1 f.2 :=
    Measurable.of_eval fun i => by unfold Finset.piecewise; split_ifs <;> fun_prop
  refine ⟨measurable, eq_infinitePi _ fun s B hB => ?_⟩
  have box : (fun f : (ι → Bool) × (ι → Bool) => fixed.piecewise f.1 f.2) ⁻¹' Set.pi s B =
      Set.pi (s ∩ fixed : Finset ι) B ×ˢ Set.pi (s \ fixed : Finset ι) B := by
    ext f
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Finset.piecewise]
    grind
  rw [map_apply measurable (.pi s.countable_toSet fun i _ => hB i), box, prod_prod, infinitePi_pi _ fun i _ => hB i,
    infinitePi_pi _ fun i _ => hB i, Finset.prod_inter_mul_prod_sdiff]

/-- If an event has probability at most `p` however the coins in `fixed` fall, then it fills at most a fraction `p` of any set
that these coins determine. -/
theorem fairCoins_cylinder_inter_le (measurable : MeasurableSet event) {fixed : Finset ι}
    (sparse : ∀ value, (fairCoins ι).real {f | fixed.piecewise value f ∈ event} ≤ p) (S : Set (fixed → Bool)) :
    (fairCoins ι).real (cylinder fixed S ∩ event) ≤ p * (fairCoins ι).real (cylinder fixed S) := by
  have hp : 0 ≤ p := measureReal_nonneg.trans (sparse default)
  have hS : MeasurableSet (cylinder fixed S : Set (ι → Bool)) := .cylinder fixed .of_discrete
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_mul hp, ofReal_measureReal, ← lintegral_indicator_const hS,
    ← (measurePreserving_piecewise fixed).measure_preimage (hS.inter measurable).nullMeasurableSet,
    Measure.prod_apply ((measurePreserving_piecewise fixed).measurable (hS.inter measurable))]
  refine lintegral_mono fun value => ?_
  have same (f : ι → Bool) : fixed.restrict (fixed.piecewise value f) = fixed.restrict value := by ext i; simp
  by_cases inside : fixed.restrict value ∈ S
  · simpa [Set.preimage, same, inside, measureReal_def, ENNReal.le_ofReal_iff_toReal_le _ hp] using sparse value
  · simp [Set.preimage, same, inside]

/-- **Lebesgue's density theorem.** An event is null if fixing finitely many coins never raises its probability above some `p < 1`.
For an event that is not null is nearly equal to a set that finitely many coins determine, and so it fills nearly all of it. -/
theorem lebesgue_density (measurable : MeasurableSet event) (hp1 : p < 1)
    (sparse : ∀ (fixed : Finset ι) value, (fairCoins ι).real {f | fixed.piecewise value f ∈ event} ≤ p) :
    fairCoins ι event = 0 := by
  by_contra notNull
  have hp : 0 ≤ p := measureReal_nonneg.trans (sparse ∅ default)
  have room : 0 < (1 - p) * (fairCoins ι).real event / 2 :=
    half_pos (mul_pos (sub_pos.2 hp1) (ENNReal.toReal_pos notNull (by finiteness)))
  obtain ⟨C, hC, near⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := fairCoins ι) isSetRing_measurableCylinders
    ⟨{.univ}, by simp, Set.singleton_subset_iff.2 (univ_mem_measurableCylinders _), by simp⟩
    generateFrom_measurableCylinders.symm measurable (ENNReal.ofReal_pos.2 room)
  replace near : (fairCoins ι).real (C ∆ event) < _ := ENNReal.toReal_lt_of_lt_ofReal near
  have most {s : Set (ι → Bool)} (hs : s ⊆ C ∪ event) :
      (fairCoins ι).real s ≤ (fairCoins ι).real (C ∩ event) + (fairCoins ι).real (C ∆ event) :=
    (measureReal_mono (hs.trans (inf_sup_symmDiff C event).ge)).trans (measureReal_union_le _ _)
  obtain ⟨fixed, S, -, rfl⟩ := (mem_measurableCylinders C).1 hC
  nlinarith [fairCoins_cylinder_inter_le measurable (sparse fixed) S, most Set.subset_union_right,
    (abs_le.1 (abs_measureReal_sub_le_measureReal_symmDiff (μ := fairCoins ι)
      (MeasurableSet.of_mem_measurableCylinders hC).nullMeasurableSet measurable.nullMeasurableSet)).2]

end

/-! ## A random oracle -/

open Classical in
/-- The shared library writes the answers of an oracle with `decide`. -/
theorem boolIndicator_eq_decide (O : Lang) : O.boolIndicator = fun w => decide (w ∈ O) := by
  ext w
  simp [Set.boolIndicator]

/-- The answers of a random oracle are independent fair coins. -/
theorem measurePreserving_boolIndicator : MeasurePreserving Set.boolIndicator randomLanguage (fairCoins (List Bool)) := by
  classical
  rw [funext boolIndicator_eq_decide]
  have measurable : Measurable fun (O : Lang) w => decide (w ∈ O) :=
    Measurable.of_eval fun w => (Measurable.of_discrete (f := fun p : Prop => decide p)).comp (measurable_set_mem w)
  refine ⟨measurable, ?_⟩
  rw [randomLanguage, setBernoulli_eq_map, map_map measurable (by fun_prop)]
  refine (infinitePi_map_pi _ (f := fun _ (p : Prop) => decide p) fun _ => .of_discrete).trans ?_
  refine congrArg infinitePi (funext fun w => ext_iff_measureReal_singleton.2 fun b => ?_)
  rw [map_measureReal_apply .of_discrete .of_discrete]
  cases b <;> norm_num [measureReal_def, uniformOn_univ, -Bool.univ_eq]

/-- **The answers to finitely many distinct strings form a random table.** -/
theorem randomLanguage_table {X : Type} [Finite X] {name : X → List Bool} (distinct : Injective name) (E : (X → Bool) → Prop) :
    randomLanguage.real {O | E fun i => O.boolIndicator (name i)} = (unif (X → Bool)).pr E := by
  classical
  have := Fintype.ofFinite X
  have table : MeasurePreserving (fun f i => f (name i)) (fairCoins (List Bool)) (unif (X → Bool)).toPMF.toMeasure :=
    ⟨by fun_prop, (map_infinitePi_infinitePi_of_inj distinct).trans <| ext_of_singleton fun t => by
      simp [uniformOn_univ, ENNReal.inv_pow, -Bool.univ_eq]⟩
  exact ((table.comp measurePreserving_boolIndicator).measureReal_preimage (s := {t | E t})
    MeasurableSet.of_discrete.nullMeasurableSet).trans (Law.toPMF_toMeasure_real _ _)

/-- **The Borel–Cantelli lemma, for inputs.** If each input of length `S` fails with probability at most `4⁻ˢ`, then some input of
that length fails with probability at most `2⁻ˢ`, and almost every oracle fails on no long input. -/
theorem almostSurely_long_inputs {fails : List Bool → Lang → Prop}
    (rare : ∀ x, randomLanguage.real {O | fails x O} ≤ 1 / 4 ^ x.length) :
    ∀ᵐ O ∂randomLanguage, ∃ N, ∀ x, N ≤ x.length → ¬fails x O := by
  let someInput (S : ℕ) := ⋃ x : Fin S → Bool, {O | fails (List.ofFn x) O}
  have union (S : ℕ) : randomLanguage.real (someInput S) ≤ (1 / 2) ^ S :=
    (measureReal_iUnion_fintype_le _).trans <| (Finset.sum_le_sum fun x _ => rare _).trans_eq <| by
      simp [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  have summable := summable_geometric_two.of_nonneg_of_le (fun _ => measureReal_nonneg) union
  filter_upwards [ae_eventually_notMem (μ := randomLanguage) (s := someInput) (by simpa using summable.tsum_ofReal_ne_top)]
    with O eventually
  obtain ⟨N, long⟩ := Filter.eventually_atTop.1 eventually
  exact ⟨N, fun x le failure => long x.length le (Set.mem_iUnion.2 ⟨x.get, by rwa [List.ofFn_get]⟩)⟩

/-- Lebesgue's density theorem, for the answers of a random oracle. -/
theorem almostSurely_not_of_sparse {event : (List Bool → Bool) → Prop} {p : ℝ} (measurable : Measurable event) (hp1 : p < 1)
    (sparse : ∀ (fixed : Finset (List Bool)) value, randomLanguage.real {O | event (fixed.piecewise value O.boolIndicator)} ≤ p) :
    ∀ᵐ O ∂randomLanguage, ¬event O.boolIndicator := by
  replace measurable := measurableSet_setOfPred.2 measurable
  refine measurePreserving_boolIndicator.quasiMeasurePreserving.ae <| measure_eq_zero_iff_ae_notMem.1 <|
    lebesgue_density measurable hp1 fun fixed value => (sparse fixed value).trans_eq' ?_
  exact measurePreserving_boolIndicator.measureReal_preimage
    (measurable_prodMk_left (x := value) ((measurePreserving_piecewise fixed).measurable measurable)).nullMeasurableSet

end QuantumOracleQueries
