import SparseSearchToDecision.Statistic.BlindParts
import SparseSearchToDecision.Statistic.Schur
import SparseSearchToDecision.Statistic.Setting

/-!
# A blind part is almost orthogonal to the components of lower degree (Lemma 7.5)

Let `U = S \ I`. Expanding the likelihood ratio of the samples in `I` writes the correlation of `ψ_S` with `H_U` as a
sum over the subsets `J` of `I`. In the term for `J`, every sample of `I` costs a factor of about `√q`, for one of two
reasons.

1. The term ignores a sample outside `J`, so it would vanish if it were not for the restriction to assignments without a
   cover. That restriction feels the sample only when the sample lies in a cover.
2. A sample in `J` contributes a factor `φ`. These factors are nearly orthogonal as functions of the key, so a fixed
   function of the key is hardly correlated with a random one of them.
-/

noncomputable section
namespace SparseSearchToDecision.Statistic
open Complexity Cryptography Finset Function

variable {ι : Type} {n m k t L : ℕ} {S U I J Y : Finset ι} {a : Tuple n k}

/-! ## Step 1: the samples outside `J` -/

section CoverDifference
variable [DecidableEq ι] {z : ι → Sample n k}

/-- The paper's `τ̃`: the mixed difference of `τ_S`, as the samples of `Y` are left out. -/
def coverDifference (t : ℕ) (S Y : Finset ι) (a : Tuple n k) (z : ι → Sample n k) : ℝ :=
  ∑ omitted ∈ Y.powerset, (-1) ^ #omitted * ind (CoverFree t (S \ omitted) a z)

/-- If a sample of `Y` lies in no cover, then leaving it out changes nothing, and the terms cancel in pairs. -/
theorem coverDifference_eq_zero (uncovered : ¬Covered t S Y a z) : coverDifference t S Y a z = 0 := by
  simp only [Covered, not_forall] at uncovered
  obtain ⟨i, hi, alone⟩ := uncovered
  have irrelevant (omitted : Finset ι) : CoverFree t (S \ insert i omitted) a z ↔ CoverFree t (S \ omitted) a z := by
    refine ⟨fun free Γ within cover => free Γ (fun j hj => ?_) cover,
      fun free => free.mono (sdiff_subset_sdiff subset_rfl (subset_insert _ _))⟩
    obtain _ | j := j
    · exact none_mem_insertNone
    · have other : j ≠ i := fun eq => alone ⟨Γ, within.trans (insertNone.monotone sdiff_subset), eq ▸ hj, cover⟩
      simpa [other] using within hj
  rw [coverDifference, ← insert_erase hi, sum_powerset_insert (notMem_erase i Y), ← sum_add_distrib]
  refine sum_eq_zero fun omitted sub => ?_
  rw [irrelevant, card_insert_of_notMem fun mem => notMem_erase i Y (mem_powerset.1 sub mem)]
  ring

theorem coverDifference_sq_le (t : ℕ) (S Y : Finset ι) (a : Tuple n k) (z : ι → Sample n k) :
    coverDifference t S Y a z ^ 2 ≤ 4 ^ #Y * (ind (Covered t S Y a z) * ind (CoverFree t (S \ Y) a z)) := by
  by_cases covered : Covered t S Y a z
  · have bounded : |coverDifference t S Y a z| ≤ 2 ^ #Y * ind (CoverFree t (S \ Y) a z) :=
      calc _ ≤ ∑ _omitted ∈ Y.powerset, ind (CoverFree t (S \ Y) a z) := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun omitted sub => ?_)
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_ind]
            exact ind_mono fun free => free.mono (sdiff_subset_sdiff subset_rfl (mem_powerset.1 sub))
        _ = _ := by simp
    calc _ = |coverDifference t S Y a z| ^ 2 := (sq_abs _).symm
      _ ≤ (2 ^ #Y * ind (CoverFree t (S \ Y) a z)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) bounded 2
      _ = _ := by rw [ind_pos covered, mul_pow, ind_sq, ← pow_mul, pow_mul']; norm_num
  · simp [coverDifference_eq_zero covered, covered]

end CoverDifference

variable [Fintype ι] [NeZero n] {model : Positions} {P : Predicate k} {h f : (ι → Sample n k) → ℝ}

section Ignored
variable [DecidableEq ι]

/-- For one key: away from covers, a component is almost orthogonal to a function `f` that ignores the samples in
`Y`. -/
theorem sq_ex_component_mul_le {μ : Law (Sample n k)} (tuples : μ.map Prod.fst = model.tuple n k)
    (large : 2 * k ^ 2 ≤ n) (L_pos : 0 < L) (small : #S ≤ L) (sub : Y ⊆ S) (ignores : DependsOn f ↑(S \ Y)) :
    ((μ.iid ι).ex fun z => component μ h S z * (ind (CoverFree t S a z) * f z)) ^ 2 ≤ weight μ h S *
      ((4 * closedBound k t n (2 * k * L)) ^ #Y * (μ.iid ι).ex fun z => ind (CoverFree t (S \ Y) a z) * f z ^ 2) := by
  have replace : ((μ.iid ι).ex fun z => component μ h S z * (coverDifference t S Y a z * f z)) =
      (μ.iid ι).ex fun z => component μ h S z * (ind (CoverFree t S a z) * f z) := by
    simp only [coverDifference, sum_mul, mul_sum, Law.ex_sum]
    refine (sum_eq_single_of_mem ∅ (empty_mem_powerset Y) fun omitted within nonempty => ?_).trans (by simp)
    rw [mem_powerset] at within
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 nonempty
    refine ex_component_mul_eq_zero μ h (U := S \ omitted) ?_ fun all => (mem_sdiff.1 (all (sub (within hi)))).2 hi
    exact dependsOn_mul (dependsOn_mul (fun _ _ _ => rfl) (dependsOn_coverFree t _ a))
      (ignores.mono (coe_subset.2 (sdiff_subset_sdiff subset_rfl within)))
  have rare := ex_covered_mul_le (t := t) (a := a) (g := fun z => ind (CoverFree t (S \ Y) a z) * f z ^ 2) tuples large
    L_pos small sub (fun _ => mul_nonneg (ind_nonneg _) (sq_nonneg _))
    (dependsOn_mul (dependsOn_coverFree t _ a) (dependsOn_comp (· ^ 2) ignores))
  rw [← replace]
  refine (Law.ex_mul_sq_le _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (EfronStein.weight_nonneg _ h S))
  calc _ ≤ (μ.iid ι).ex fun z => 4 ^ #Y * (ind (Covered t S Y a z) * (ind (CoverFree t (S \ Y) a z) * f z ^ 2)) :=
        Law.ex_mono _ fun z => by
          linarith [mul_le_mul_of_nonneg_right (coverDifference_sq_le t S Y a z) (sq_nonneg (f z))]
    _ ≤ _ := by
        rw [Law.ex_const_mul, mul_pow, mul_assoc ((4 : ℝ) ^ #Y)]
        exact mul_le_mul_of_nonneg_left rare (pow_nonneg (by norm_num) _)

/-- The weight `‖H_S‖²` of a component, on average over the keys. -/
def meanWeight (model : Positions) (P : Predicate k) (h : (ι → Sample n k) → ℝ) (S : Finset ι) : ℝ :=
  (unif (Str n)).ex fun x => weight (model.sample P x) h S

theorem meanWeight_nonneg (S : Finset ι) : 0 ≤ meanWeight model P h S :=
  Law.ex_nonneg _ _ fun _ => EfronStein.weight_nonneg _ _ _

/-- A blind part is almost orthogonal to a function `f` that ignores the samples in `Y`. -/
theorem sq_ex_mul_blindPart_le (setting : Setting P n m t L) (small : #S ≤ L) (sub : Y ⊆ S)
    (ignores : DependsOn f ↑(S \ Y)) :
    (((model.nullSample P n).iid ι).ex fun z => f z * blindPart model P t a h S z) ^ 2 ≤ meanWeight model P h S *
      ((4 * closedBound k t n (2 * k * L)) ^ #Y *
        ((model.nullSample P n).iid ι).ex fun z => ind (CoverFree t (S \ Y) a z) * f z ^ 2) := by
  have q_nonneg := closedBound_nonneg k t n (2 * k * L)
  rw [ex_mul_blindPart (ignores.mono (coe_subset.2 sdiff_subset)),
    ← plantedMean_coverFree setting.immune a (dependsOn_comp (· ^ 2) ignores), plantedMean, plantedMean,
    ← Law.ex_const_mul]
  refine sq_ex_le_ex_mul_ex _ (fun _ => EfronStein.weight_nonneg _ h S) (fun _ => ?_) fun x =>
    sq_ex_component_mul_le (model.sample_map_fst P x) setting.large setting.L_pos small sub ignores
  exact mul_nonneg (pow_nonneg (by linarith) _) (Law.ex_nonneg _ _ fun _ => mul_nonneg (ind_nonneg _) (sq_nonneg _))

end Ignored

/-! ## Step 2: the samples in `J` -/

/-- Let the key have a density that depends on few bits. Then `φ_J` at given samples is orthogonal to `φ_J` at random
samples, unless the random tuples form a closed family. -/
theorem ex_abs_kernel_le (immune : CorrelationImmune (t - 1) P) (large : 2 * k ^ 2 ≤ n) {ρ : Law (Str n)}
    {V : Finset (Fin n)} {B : ℕ} (density : DependsOn ρ.mass V) (few : #V + k * #J + k * #J ≤ B)
    (z : ι → Sample n k) :
    (((model.nullSample P n).iid ι).ex fun z' => |ρ.ex fun x => jointDeviation P J z x * jointDeviation P J z' x|) ≤
      (rarity P ^ 2 * closedBound k t n B) ^ #J := by
  let Closed (A : ι → Tuple n k) : Prop := ClosedOver t (V ∪ positions (Prod.fst ∘ z) J) A J
  have kernel (z' : ι → Sample n k) : |ρ.ex fun x => jointDeviation P J z x * jointDeviation P J z' x| ≤
      (rarity P ^ 2) ^ #J * ind (Closed fun i => (z' i).1) := by
    by_cases closed : Closed fun i => (z' i).1
    · refine ρ.abs_ex_le_const fun x => ?_
      rw [ind_pos closed, mul_one, sq, mul_pow, abs_mul]
      exact mul_le_mul (abs_jointDeviation_le P J z x) (abs_jointDeviation_le P J z' x) (abs_nonneg _)
        (pow_nonneg (rarity_nonneg P) _)
    · have few_bits := dependsOn_mul (S := ↑(V ∪ positions (Prod.fst ∘ z) J))
        (density.mono (by simp)) ((jointDeviation_few_bits P J z).mono (by simp))
      have uncorrelated := immune.ex_mul_prod_eq_zero few_bits closed
      obtain ⟨c, multiple⟩ := jointDeviation_eq_mul P J z'
      simp only [mul_assoc] at uncorrelated
      rw [ρ.ex_eq_sum_mass, sum_eq_card_mul_ex_unif, ind_neg closed]
      simp only [multiple, mul_left_comm _ c, Law.ex_const_mul, uncorrelated, mul_zero, abs_zero, le_rfl]
  have tuples : (model.tuple n k).iid ι = ((model.nullSample P n).iid ι).map fun z' i => (z' i).1 := by
    rw [← model.nullSample_map_fst P]
    exact Law.pi_map _ _
  have rare : ((model.tuple n k).iid ι).pr Closed ≤ closedBound k t n B ^ #J :=
    pr_closedOver_le model large t (by
      linarith [card_union_le V (positions (Prod.fst ∘ z) J), card_positions_le (Prod.fst ∘ z) J])
  rw [tuples, Law.pr_map] at rare
  refine (Law.ex_mono _ kernel).trans ?_
  rw [Law.ex_const_mul, ex_ind, mul_pow]
  exact mul_le_mul_of_nonneg_left rare (pow_nonneg (sq_nonneg _) _)

/-- The paper's `G_J`: the correlation of `g` with `φ_J` over the keys, given the samples in `U`. -/
def correlation (P : Predicate k) (U J : Finset ι) (g : Str n → (ι → Sample n k) → ℝ) : (ι → Sample n k) → ℝ :=
  posteriorMean P U fun x z => jointDeviation P J z x * g x z

variable [DecidableEq ι] {g : Str n → (ι → Sample n k) → ℝ}

/-- By Bessel's inequality, a function of the key and of the samples in `U` is hardly correlated with `φ_J` at other
samples. -/
theorem ex_correlation_sq_le (setting : Setting P n m t L) (disjoint : Disjoint U J) (small : #U + #J ≤ L)
    (few : ∀ x, DependsOn (g x) U) :
    (((model.nullSample P n).iid ι).ex fun z => ind (CoverFree t U a z) * correlation P U J g z ^ 2) ≤
      (rarity P ^ 2 * closedBound k t n (2 * k * L)) ^ #J * plantedMean model P fun x z => g x z ^ 2 := by
  rw [ex_resample _ J, plantedMean_eq fun x => dependsOn_comp (· ^ 2) (few x), ← Law.ex_const_mul]
  refine Law.ex_mono _ fun z => ?_
  -- The samples in `U` are those of `z`, and the samples in `J` are fresh.
  have old (fresh : ι → Sample n k) : ∀ i ∈ U, J.piecewise fresh z i = z i :=
    fun i hi => piecewise_eq_of_notMem _ _ _ (disjoint_left.1 disjoint hi)
  have new (fresh : ι → Sample n k) : ∀ i ∈ J, J.piecewise fresh z i = fresh i :=
    fun i hi => piecewise_eq_of_mem _ _ _ hi
  have same_cover (fresh : ι → Sample n k) : ind (CoverFree t U a (J.piecewise fresh z)) = ind (CoverFree t U a z) :=
    dependsOn_coverFree t U a (old fresh)
  have split (fresh : ι → Sample n k) : correlation P U J g (J.piecewise fresh z) =
      posteriorMean P U (fun x z => jointDeviation P J fresh x * g x z) z := by
    refine Law.ex_congr _ fun x => ?_
    simp only [dependsOn_likelihood P U x (old fresh), dependsOn_jointDeviation P J x (new fresh),
      few x (old fresh)]
  simp only [same_cover, split]
  by_cases free : CoverFree t U a z
  · simp only [ind_pos free, one_mul, posteriorMean_eq setting.immune free]
    refine bessel _ _ (ex_abs_kernel_le setting.immune setting.large (posterior_few_bits setting.immune free) ?_) _
    linarith [card_positions_le (Prod.fst ∘ z) U, Nat.mul_le_mul_left k small]
  · simp only [ind_neg free, zero_mul, Law.ex_const]
    exact mul_nonneg (pow_nonneg (mul_nonneg (sq_nonneg _) (closedBound_nonneg _ _ _ _)) _)
      (Law.ex_nonneg _ _ fun x => mul_nonneg (likelihood_nonneg P U z x) (sq_nonneg _))

/-! ## The two steps together -/

/-- Inequality (7.4), for the term that belongs to `J`. -/
theorem sq_term_le (setting : Setting P n m t L) (small : #S ≤ L) (sub : I ⊆ S) (sub' : J ⊆ I)
    (few : ∀ x, DependsOn (g x) ↑(S \ I)) :
    (((model.nullSample P n).iid ι).ex fun z => correlation P (S \ I) J g z * blindPart model P t a h S z) ^ 2 ≤
      meanWeight model P h S * ((4 * closedBound k t n (2 * k * L)) ^ #(I \ J) *
        ((rarity P ^ 2 * closedBound k t n (2 * k * L)) ^ #J * plantedMean model P fun x z => g x z ^ 2)) := by
  have keeps_U : S \ I ⊆ S \ (I \ J) := sdiff_subset_sdiff subset_rfl sdiff_subset
  have keeps_J : J ⊆ S \ (I \ J) := fun i hi => by simp [hi, sub (sub' hi)]
  have ignores : DependsOn (correlation P (S \ I) J g) ↑(S \ (I \ J)) :=
    dependsOn_posteriorMean keeps_U fun x =>
      dependsOn_mul ((dependsOn_jointDeviation P J x).mono keeps_J) ((few x).mono keeps_U)
  have step₁ := sq_ex_mul_blindPart_le (model := model) (a := a) (h := h) setting small (sdiff_subset.trans sub) ignores
  have step₂ := ex_correlation_sq_le (model := model) (a := a) setting (sdiff_disjoint.mono_right sub')
    (by linarith [card_sdiff_add_card_eq_card sub, card_le_card sub']) few
  have nonneg : 0 ≤ (4 * closedBound k t n (2 * k * L)) ^ #(I \ J) :=
    pow_nonneg (mul_nonneg (by norm_num) (closedBound_nonneg _ _ _ _)) _
  refine step₁.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ nonneg) (meanWeight_nonneg S))
  refine le_trans (Law.ex_mono _ fun z => ?_) step₂
  exact mul_le_mul_of_nonneg_right (ind_mono fun free => free.mono keeps_U) (sq_nonneg _)

omit [Fintype ι] in
/-- Taking square roots and summing over `J`, by the binomial theorem. -/
private theorem sq_sum_terms_le {T : Finset ι → ℝ} {c q w w' : ℝ} (c_nonneg : 0 ≤ c) (q_nonneg : 0 ≤ q)
    (w_nonneg : 0 ≤ w * w') (terms : ∀ J ⊆ I, T J ^ 2 ≤ w * ((4 * q) ^ #(I \ J) * ((c ^ 2 * q) ^ #J * w'))) :
    (∑ J ∈ I.powerset, T J) ^ 2 ≤ ((2 + c) ^ 2 * q) ^ #I * (w * w') := by
  have nonneg (i j : ℕ) : 0 ≤ c ^ j * 2 ^ (i - j) := by positivity
  calc _ ≤ (∑ J ∈ I.powerset, c ^ #J * 2 ^ (#I - #J)) *
          ∑ J ∈ I.powerset, c ^ #J * 2 ^ (#I - #J) * (q ^ #I * (w * w')) := by
        refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => nonneg _ _)
          (fun _ _ => mul_nonneg (nonneg _ _) (mul_nonneg (pow_nonneg q_nonneg _) w_nonneg))
          fun J hJ => (terms J (mem_powerset.1 hJ)).trans_eq ?_
        rw [← card_sdiff_add_card_eq_card (mem_powerset.1 hJ), Nat.add_sub_cancel, show (4 : ℝ) = 2 * 2 by norm_num]
        simp only [mul_pow]
        ring
    _ = _ := by
        rw [← sum_mul, sum_pow_mul_eq_add_pow, add_comm c, sq, mul_pow, mul_pow]
        ring

/-- **Lemma 7.5.** The correlation of `ψ_S` with `H_{S \ I}` falls by a factor `√(C₁ q)` for each sample in `I`. -/
theorem sq_cross_term_le (setting : Setting P n m t L) (small : #S ≤ L) (sub : I ⊆ S) :
    (plantedMean model P fun x z => component (model.sample P x) h (S \ I) z * blindPart model P t a h S z) ^ 2 ≤
      crossRate P n t L ^ #I * (meanWeight model P h S * meanWeight model P h (S \ I)) := by
  have lower (x : Str n) := dependsOn_component (model.sample P x) h (S \ I)
  have expand (g : Str n → (ι → Sample n k) → ℝ) (z : ι → Sample n k) :
      posteriorMean P S g z = ∑ J ∈ I.powerset, correlation P (S \ I) J g z := by
    have split (x : Str n) : likelihood P S z x = likelihood P (S \ I) z x * likelihood P I z x := (prod_sdiff sub).symm
    simp only [correlation, posteriorMean, split, likelihood_eq_sum P I, mul_sum, sum_mul, Law.ex_sum, mul_assoc]
  rw [plantedMean_mul (fun x => (lower x).mono (coe_subset.2 sdiff_subset)) dependsOn_blindPart]
  simp only [expand, sum_mul, Law.ex_sum]
  exact sq_sum_terms_le (rarity_nonneg P) (closedBound_nonneg _ _ _ _)
    (mul_nonneg (meanWeight_nonneg S) (meanWeight_nonneg (S \ I))) fun J sub' => sq_term_le setting small sub sub' lower

end SparseSearchToDecision.Statistic
