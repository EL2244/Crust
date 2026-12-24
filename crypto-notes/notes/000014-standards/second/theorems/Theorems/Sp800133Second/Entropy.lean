import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.FinEnum
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.Basic
import Theorems.Sp800133Second

/-! # SP 800-133, second text: min-entropy and independence, in the statistical sense -/
namespace Standards.Sp800133Second
open MeasureTheory ProbabilityTheory Real
variable {Ω α β γ : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n m kLen : Nat}

/-- Every set of strings is an event. -/
scoped instance : MeasurableSpace (BitVec n) := ⊤
scoped instance : DiscreteMeasurableSpace (BitVec n) := ⟨fun _ => trivial⟩

/-- 2.1: `max pᵢ`. -/
noncomputable def maxProbability (X : Ω → α) : ENNReal := ⨆ x, μ (X ⁻¹' {x})

/-- 2.1: `−log₂ (max pᵢ)`. -/
noncomputable def minEntropy (X : Ω → α) : ℝ := -logb 2 (maxProbability μ X).toReal

theorem maxProbability_ne_top (X : Ω → α) : maxProbability μ X ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun _ => prob_le_one)

theorem one_le_card_mul [Fintype α] (X : Ω → α) : 1 ≤ Fintype.card α * maxProbability μ X := by
  calc 1 = μ (⋃ x, X ⁻¹' {x}) := by simp [← Set.preimage_iUnion, Set.iUnion_of_singleton]
    _ ≤ ∑ x, μ (X ⁻¹' {x}) := measure_iUnion_fintype_le ..
    _ ≤ ∑ _ : α, maxProbability μ X := Finset.sum_le_sum fun x _ => le_iSup (fun x => μ (X ⁻¹' {x})) x
    _ = _ := by simp

theorem maxProbability_pos [Finite α] (X : Ω → α) : 0 < (maxProbability μ X).toReal := by
  have := Fintype.ofFinite α
  refine ENNReal.toReal_pos (fun h => ?_) (maxProbability_ne_top μ X)
  simpa [h] using one_le_card_mul μ X

theorem minEntropy_le_of_le [Finite β] {X : Ω → α} {Y : Ω → β} (h : maxProbability μ Y ≤ maxProbability μ X) :
    minEntropy μ X ≤ minEntropy μ Y :=
  neg_le_neg (logb_le_logb_of_le one_lt_two (maxProbability_pos μ Y)
    (ENNReal.toReal_mono (maxProbability_ne_top μ X) h))

omit [IsProbabilityMeasure μ] in
theorem minEntropy_comp (X : Ω → α) {f : α → β} (inj : f.Injective) : minEntropy μ (f ∘ X) = minEntropy μ X := by
  suffices maxProbability μ (f ∘ X) = maxProbability μ X by simp [minEntropy, this]
  refine le_antisymm (iSup_le fun y => ?_) (iSup_le fun x => le_iSup_of_le (f x) (measure_mono fun _ => congrArg f))
  rcases (Set.subsingleton_singleton.preimage inj (s := {y})).eq_empty_or_singleton with e | ⟨x, e⟩ <;>
    rw [Set.preimage_comp, e]
  · simp
  · exact le_iSup (fun x => μ (X ⁻¹' {x})) x

/-- 2.1: the least information content of a possible observation. -/
theorem minEntropy_isLeast [Finite α] (X : Ω → α) :
    IsLeast {i | ∃ x, 0 < μ.real (X ⁻¹' {x}) ∧ i = -logb 2 (μ.real (X ⁻¹' {x}))} (minEntropy μ X) := by
  have : Nonempty α := (nonempty_of_isProbabilityMeasure μ).map X
  obtain ⟨x, hx⟩ := exists_eq_ciSup_of_finite (f := fun x => μ (X ⁻¹' {x}))
  have pos := maxProbability_pos μ X
  refine ⟨⟨x, by rwa [Measure.real, hx], by rw [Measure.real, hx]; rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact neg_le_neg (logb_le_logb_of_le one_lt_two hy
    (ENNReal.toReal_mono (maxProbability_ne_top μ X) (le_iSup (fun x => μ (X ⁻¹' {x})) y)))

/-- 2.1: a lower bound on the entropy. -/
theorem minEntropy_le_entropy [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α] {X : Ω → α}
    (hX : Measurable X) : minEntropy μ X ≤ ∑ x, μ.real (X ⁻¹' {x}) * -logb 2 (μ.real (X ⁻¹' {x})) := by
  have : ∑ x, μ.real (X ⁻¹' {x}) = 1 := by
    simpa using sum_measureReal_preimage_singleton (μ := μ) Finset.univ fun x _ => hX (measurableSet_singleton x)
  rw [← one_mul (minEntropy μ X), ← this, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rcases (measureReal_nonneg (μ := μ) (s := X ⁻¹' {x})).eq_or_lt with h | h
  · simp [← h]
  · exact mul_le_mul_of_nonneg_left ((minEntropy_isLeast μ X).2 ⟨x, h, rfl⟩) h.le

/-- 4: the entropy cannot exceed the length. -/
theorem minEntropy_le_length (U : Ω → BitVec n) : minEntropy μ U ≤ n := by
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (maxProbability_ne_top μ U)) (one_le_card_mul μ U)
  have := logb_nonneg one_lt_two this
  rw [ENNReal.toReal_mul, logb_mul (by simp) (maxProbability_pos μ U).ne'] at this
  simp [FinEnum.card_eq_fintypeCard.symm, logb_pow] at this
  unfold minEntropy; linarith

/-- A map that is injective in `X` for each value of an independent `Y` loses no min-entropy. -/
theorem minEntropy_le_of_indep [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace β] [Countable β] [Finite γ] {X : Ω → α} {Y : Ω → β} (hY : Measurable Y)
    (h : IndepFun X Y μ) {f : α → β → γ} (inj : ∀ y, Function.Injective (f · y)) :
    minEntropy μ X ≤ minEntropy μ fun ω => f (X ω) (Y ω) := by
  refine minEntropy_le_of_le μ (iSup_le fun c => ?_)
  calc _ = μ (⋃ y, X ⁻¹' {x | f x y = c} ∩ Y ⁻¹' {y}) := congrArg μ (by ext; simp)
    _ ≤ ∑' y, μ (X ⁻¹' {x | f x y = c} ∩ Y ⁻¹' {y}) := measure_iUnion_le _
    _ ≤ ∑' y, maxProbability μ X * μ (Y ⁻¹' {y}) := ENNReal.tsum_le_tsum fun y => by
      rw [h.measure_inter_preimage_eq_mul _ _ .of_discrete .of_discrete]
      gcongr
      rcases Set.subsingleton_singleton.preimage (inj y) (s := {c}) |>.eq_empty_or_singleton with e | ⟨x, e⟩
      · rw [show {x | f x y = c} = ∅ from e]; simp
      · rw [show {x | f x y = c} = {x} from e]; exact le_iSup (fun x => μ (X ⁻¹' {x})) x
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ← measure_iUnion (fun a b ne => by simp [Set.disjoint_left]; grind)
        fun y => hY .of_discrete]
      simp [← Set.preimage_iUnion, Set.iUnion_of_singleton]

theorem xor_injective (y : BitVec n) : Function.Injective (· ^^^ y) := fun _ _ => (BitVec.xor_left_inj y).1

/-- 4: `B` has at least the min-entropy of `U`, whatever the independent `V` provides. -/
theorem minEntropy_B {U V : Ω → BitVec n} (hV : Measurable V) (h : IndepFun U V μ) :
    minEntropy μ U ≤ minEntropy μ fun ω => B (some (U ω)) (V ω) :=
  minEntropy_le_of_indep μ hV h (f := fun u v => B (some u) v) fun v _ _ e => xor_injective v (by simpa [B_some] using e)

/-- 6.3: strings of fixed lengths. -/
def strings {ℓ : Fin n → Nat} (K : ∀ i, BitVec (ℓ i)) : Vector BitString n := .ofFn fun i => ⟨ℓ i, K i⟩

theorem ofLength_strings (K : Fin n → BitVec kLen) (h) : ofLength (strings K) h = .ofFn K := by
  ext1 i hi
  have (x : BitString) (e : x = ⟨kLen, K ⟨i, hi⟩⟩) (h) : x.value.cast h = K ⟨i, hi⟩ := by subst e; rfl
  simp only [ofLength, Vector.getElem_ofFn]; exact this _ (by simp [strings]) _

/-- 6.3, note 1c: the min-entropies of independent keys add up. -/
theorem minEntropy_concatenate {ℓ : Fin n → Nat} {K : ∀ i, Ω → BitVec (ℓ i)} (hK : iIndepFun K μ)
    {D : Vector BitString m} (h : ∀ ω, Method.concatenate.Permits (strings (K · ω)) D kLen)
    (A : Assessment ℝ n) (hA : ∀ i, A.minEntropy[i] = minEntropy μ (K i)) {s e}
    (suffices' : (Method.concatenate (m := m)).Suffices A s e) :
    e ≤ minEntropy μ fun ω => Method.concatenate.combine _ D kLen (h ω) := by
  have inj (ω ω') (e : Method.concatenate.combine _ D kLen (h ω) = Method.concatenate.combine _ D kLen (h ω')) (i) :
      K i ω = K i ω' := by
    have := congrArg (bitsMsb · |>.toList) e
    simp only [bits_concatenate] at this
    have := List.eq_iff_flatten_eq.2 ⟨this, by simp [strings, Vector.toList_ofFn, Function.comp_def, length_bits]⟩
    simp only [strings, Vector.toList_ofFn, List.map_ofFn, List.ofFn_inj] at this
    exact bitsMsb_inj (Vector.toList_inj.1 (congrFun this i))
  have le : maxProbability μ (fun ω => Method.concatenate.combine _ D kLen (h ω)) ≤ ∏ i, maxProbability μ (K i) := by
    refine iSup_le fun c => ?_
    rcases ((fun ω => Method.concatenate.combine _ D kLen (h ω)) ⁻¹' {c}).eq_empty_or_nonempty with e | ⟨ω, rfl⟩
    · simp [e]
    calc _ ≤ μ (⋂ i ∈ Finset.univ, K i ⁻¹' {K i ω}) := measure_mono fun ω' e => by simpa using inj _ _ e
      _ = ∏ i, μ (K i ⁻¹' {K i ω}) := hK.measure_inter_preimage_eq_mul _ fun _ _ => .of_discrete
      _ ≤ _ := Finset.prod_le_prod fun i _ => le_iSup (fun x => μ (K i ⁻¹' {x})) _
  have sum : A.minEntropy.sum = -logb 2 (∏ i, maxProbability μ (K i)).toReal := by
    rw [ENNReal.toReal_prod, logb_prod _ _ fun i _ => (maxProbability_pos μ (K i)).ne', ← Finset.sum_neg_distrib,
      ← Vector.sum_toList, ← Vector.ofFn_getElem (xs := A.minEntropy), Vector.toList_ofFn, List.sum_ofFn]
    exact Finset.sum_congr rfl fun i _ => hA i
  exact (sum ▸ suffices'.2).trans (neg_le_neg (logb_le_logb_of_le one_lt_two (maxProbability_pos μ _)
    (ENNReal.toReal_mono (ENNReal.prod_ne_top fun i _ => maxProbability_ne_top μ _) le)))

/-- 6.3, note 2b: the result has the min-entropy of each key. -/
theorem minEntropy_xor {K : Fin n → Ω → BitVec kLen} {D : Fin m → Ω → BitVec kLen} (mK : ∀ i, Measurable (K i))
    (mD : ∀ j, Measurable (D j)) (hK : iIndepFun K μ) (hD : IndepFun (fun ω i => K i ω) (fun ω j => D j ω) μ)
    (h : ∀ ω, Method.xor.Permits (strings (K · ω)) (strings (D · ω)) kLen)
    (A : Assessment ℝ n) (hA : ∀ i, A.minEntropy[i] = minEntropy μ (K i)) {s e}
    (suffices' : (Method.xor (m := m)).Suffices A s e) :
    e ≤ minEntropy μ fun ω => Method.xor.combine _ _ kLen (h ω) := by
  obtain ⟨i, hi⟩ := suffices'.2
  have mV (j) : Measurable (vector ∘ K j) := .comp .of_discrete (mK j)
  have rest := (hK.comp (fun _ => vector) fun _ => .of_discrete).indepFun_finsetSum_of_notMem mV
    (Finset.notMem_erase i .univ)
  let sum {k} (X : Fin k → BitVec kLen) := ∑ j, vector (X j)
  calc e ≤ minEntropy μ (vector ∘ K i) := by rwa [minEntropy_comp μ _ vector_injective, ← hA]
    _ ≤ _ := minEntropy_le_of_indep μ (by fun_prop) rest.symm add_left_injective
    _ = minEntropy μ fun ω => sum (K · ω) := by
      congr; ext1 ω; simp only [sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_apply]; rfl
    _ ≤ _ := minEntropy_le_of_indep μ (.comp .of_discrete (measurable_pi_iff.2 mD))
      (hD.comp (φ := sum) (ψ := sum) .of_discrete .of_discrete) add_left_injective
    _ = _ := by
      rw [← minEntropy_comp μ (fun ω => Method.xor.combine _ _ kLen (h ω)) vector_injective]
      congr; ext1 ω; simp only [Function.comp, vector_xor_method, ofLength_strings, Fin.getElem_fin, Vector.getElem_ofFn, sum]

end Standards.Sp800133Second
