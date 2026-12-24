import ShamirLeakage.Affine
import ShamirLeakage.Inverse.Slopes
import ShamirLeakage.Relations.Count

/-!
# The top coefficients are affine, at almost no cost in density (Lemma 16.7, Steps 1 to 5)

Lemma 15.3 fits affine functions to the top coefficients on a much sparser set of directions, and that loss cannot be
afforded `d` times over. But the lemma applies to every dense subset, so fits cover almost all the directions, and list
recovery says that there are only a few fits. One of them covers a large part.
-/

noncomputable section

namespace ShamirLeakage.Inverse

open Finset Polynomial

variable {p : ℕ} [Fact p.Prime] {I : Finset (ZMod p)} {Z Q h : (ZMod p)[X]} {d k s m E E' ℓ : ℕ}
  {G : (ZMod p)[X] → Prop} {top : ZMod p → ZMod p → ZMod p}

/-- For the directions in `G`, the numbers `top z (h(z))` are top coefficients of phases with which derivatives
correlate, and they form a linear relation. The bounds `s` and `m` are those of the fits that we look for. -/
structure TopCoefficients (I : Finset (ZMod p)) (Z Q : (ZMod p)[X]) (d k s m E : ℕ) (G : (ZMod p)[X] → Prop)
    (top : ZMod p → ZMod p → ZMod p) : Prop where
  ne_zero : Q ≠ 0
  bounds : Q.natDegree + 4 * spare d k ≤ m ∧ m ≤ k / 200 ∧ k - k / 200 ≤ s
  correlate : ∀ z ∈ I, Q.eval z ≠ 0 → IsTopCoefficient d (2⁻¹ ^ E) {y | ∃ h, G h ∧ h.eval z = y} (top z)
  orthogonal : ∀ h, G h → Orthogonal I (fun z => top z (h.eval z)) Q (s + 2 * spare d k)

/-- An affine function for each party, whose slopes and intercepts can be coefficients of a pair. This is the paper's
suitable triple. -/
structure Fit (I : Finset (ZMod p)) (Z Q : (ZMod p)[X]) (k s m : ℕ) where
  slope : ZMod p → ZMod p
  intercept : ZMod p → ZMod p
  modulus : (ZMod p)[X]
  dvd : Q ∣ modulus
  modulus_ne_zero : modulus ≠ 0
  modulus_le : modulus.natDegree ≤ m
  orthogonal_slope : Orthogonal I slope (Z * modulus) (k + s)
  orthogonal_intercept : Orthogonal I intercept modulus s

/-- The fit gives the top coefficients in the direction `h`. -/
def Fit.Covers (A : Fit I Z Q k s m) (top : ZMod p → ZMod p → ZMod p) (h : (ZMod p)[X]) : Prop :=
  ∀ z ∈ I, A.modulus.eval z ≠ 0 → top z (h.eval z) = A.slope z * h.eval z + A.intercept z

def Fit.IsListed (𝓛 : ZMod p → Finset (ZMod p × ZMod p)) (A : Fit I Z Q k s m) : Prop :=
  #{z ∈ I | (A.slope z, A.intercept z) ∉ 𝓛 z} ≤ k / 4

def Fit.Equivalent (A B : Fit I Z Q k s m) : Prop :=
  ∀ z ∈ I, A.modulus.eval z ≠ 0 → B.modulus.eval z ≠ 0 → A.slope z = B.slope z ∧ A.intercept z = B.intercept z

namespace TopCoefficients

variable (data : TopCoefficients I Z Q d k s m E G top) (setting : Setting I Z d k)
include data setting

/-- **Steps 1 to 3.** Every dense subset of `G` has a member that is covered by a fit made of popular lines. -/
theorem exists_fit (affine : AffineHolds d E E' k) (large : (p : ℝ)⁻¹ ^ spare d k < 2⁻¹ ^ (E' * k))
    {G' : (ZMod p)[X] → Prop} (sub : ∀ h, G' h → G h) (dense : 2⁻¹ ^ (E * k) ≤ (directions Z k).pr G') :
    ∃ A : Fit I Z Q k s m, A.IsListed (fun z => popularLines (1000 * (d + 1) * (E' + 1)) (top z)) ∧
      ∃ h ∈ (directions Z k).support, G' h ∧ A.Covers top h := by
  have := data.bounds
  have := setting.large
  -- Lemma 15.3 gives affine functions at all parties outside `T`.
  obtain ⟨T, c, c', few, dense⟩ := affine p I setting.toIsConfiguration Z Q (k - k / 8) setting.eval_ne (by omega)
    data.ne_zero (by omega) G' top dense
    (fun z hz hq => let ⟨D, u, v, pos, le, hu, hv, all⟩ := data.correlate z hz hq
      ⟨D, u, v, pos, le, hu, hv, fun y ⟨h, hh, hy⟩ => all y ⟨h, sub h hh, hy⟩⟩)
    fun h hh => (data.orthogonal h (sub h hh)).mono dvd_rfl (by omega)
  have few : #T ≤ 3 * spare d k := few
  have ne := mul_ne_zero data.ne_zero (vanishing_ne_zero T)
  have deg : (Q * vanishing T).natDegree ≤ Q.natDegree + #T := natDegree_vanishing T ▸ natDegree_mul_le
  -- Their slopes and intercepts are orthogonal, with a slightly larger modulus.
  obtain ⟨g, hg, low, slopes, intercepts⟩ := setting.orthogonal_slopes (c := c) (c' := c') (s := s) ne (by omega) <|
    (large.trans_le dense).trans_le <| Law.pr_mono _ fun h ⟨hh, agree⟩ =>
      ((data.orthogonal h (sub h hh)).mono (dvd_mul_right _ _) le_rfl).congr fun z hz hq => by
        rw [eval_mul, mul_ne_zero_iff] at hq
        exact (agree z hz hq.1 (by simpa using hq.2)).symm
  let A : Fit I Z Q k s m := ⟨c, c', Q * vanishing T * g, (dvd_mul_right _ _).mul_right _, mul_ne_zero ne hg,
    natDegree_mul_le.trans (by omega), slopes, intercepts⟩
  have covered : 2⁻¹ ^ (E' * k) ≤ (directions Z k).pr fun h => G' h ∧ A.Covers top h :=
    dense.trans <| Law.pr_mono _ fun h ⟨hh, agree⟩ => ⟨hh, fun z hz hq => by
      simp only [A, eval_mul, mul_ne_zero_iff] at hq
      exact agree z hz hq.1.1 (by simpa using hq.1.2)⟩
  refine ⟨A, ?_, Law.pr_pos_iff.1 (lt_of_lt_of_le (by positivity) covered)⟩
  -- The fit covers many directions, so at almost every party its line is popular.
  have roots := (card_filter_eval_eq_zero_le A.modulus_ne_zero I).trans A.modulus_le
  refine card_le_of_imp_or roots (setting.card_thin_le covered) fun z hz rare => or_iff_not_imp_left.2 fun root => ?_
  simp only [popularLines, mem_filter, mem_univ, true_and, not_le] at rare
  exact lt_of_le_of_lt (Law.pr_mono _ fun y ⟨h, hh, hy⟩ => hy ▸ hh.2 z hz root) rare

/-- **Step 4.** The fits with entries from short lists fall into few classes. -/
theorem few_fits (count : ListsGiveFew I k ℓ) (two : 2 ≤ ℓ) {𝓛 : ZMod p → Finset (ZMod p × ZMod p)}
    (short : ∀ z, #(𝓛 z) ≤ ℓ) :
    ∃ 𝓕 : Finset (Fit I Z Q k s m), IsTransversal Fit.Equivalent (Fit.IsListed 𝓛) 𝓕 ∧ #𝓕 ≤ few k := by
  have := data.bounds
  let entry (b : Bool) (z : ZMod p) (l : ZMod p × ZMod p) := bif b then l.1 * Z.eval z else l.2
  have dual (A : Fit I Z Q k s m) (b) : NearlyDual I k (fun z => entry b z (A.slope z, A.intercept z)) A.modulus := by
    refine ⟨A.modulus_ne_zero, A.modulus_le.trans (by omega), ?_⟩
    cases b
    · exact A.orthogonal_intercept.mono dvd_rfl (by omega)
    · exact A.orthogonal_slope.mul_eval dvd_rfl (by rw [setting.natDegree_eq]; omega)
  refine exists_transversal (fun _ _ _ _ _ => ⟨rfl, rfl⟩) (fun _ _ h z hz hq hq' => (h z hz hq' hq).imp .symm .symm)
    fun 𝓕 listed distinct => count _ _ 𝓕 univ (fun A b z => entry b z (A.slope z, A.intercept z))
      (fun b z => (𝓛 z).image (entry b z)) two (fun _ _ z => card_image_le.trans (short z))
      (fun A hA b _ => ⟨⟨_, dual A b⟩, ?_⟩) fun A hA B hB near => distinct A hA B hB fun z hz hq hq' => ?_
  · exact card_le_of_imp (listed A hA) fun z _ => mt (mem_image_of_mem _)
  have same (b) := (dual A b).eq_of_not_far (dual B b)
    ((Nat.add_le_add_right (near b (mem_univ b)) _).trans (by omega)) hz hq hq'
  exact ⟨mul_right_cancel₀ (setting.eval_ne z hz) (same true), same false⟩

/-- Equivalent fits cover the same directions, because the discrepancy is a linear relation of small weight. -/
theorem covers_of_equivalent {A B : Fit I Z Q k s m} (same : A.Equivalent B) (hh : h ∈ (directions Z k).support)
    (mem : G h) (covers : A.Covers top h) : B.Covers top h := by
  have := data.bounds
  have := (card_filter_eval_eq_zero_le A.modulus_ne_zero I).trans A.modulus_le
  have := B.modulus_le
  have discrepancy := ((data.orthogonal h mem).mono B.dvd (s.le_add_right _)).sub
    ((setting.orthogonal_mul B.orthogonal_slope hh).add B.orthogonal_intercept)
  refine fun z hz hq => sub_eq_zero.1 <| discrepancy.eq_zero_of_light (T := {z ∈ I | A.modulus.eval z = 0})
    (fun y hy hB ne => mem_filter.2 ⟨hy, by_contra fun hA => ne ?_⟩) (by omega) hz hq
  simp only [covers y hy hA, same y hy hA hB, sub_self]

end TopCoefficients

/-- One fit covers a `2 ^ (-k)` fraction of any set of directions of density more than `2 ^ (-E k)`. -/
def HasDenseFits (I : Finset (ZMod p)) (Z : (ZMod p)[X]) (d k E : ℕ) : Prop :=
  ∀ Q s m G top, TopCoefficients I Z Q d k s m E G top → ∀ E₀ < E, 2⁻¹ ^ (E₀ * k) ≤ (directions Z k).pr G →
    ∃ A : Fit I Z Q k s m, 2⁻¹ ^ ((E₀ + 1) * k) ≤ (directions Z k).pr fun h => G h ∧ A.Covers top h

theorem inv_pow_spare_lt (setting : Setting I Z d k) (large : 2 ^ (1000 * (d + 1) * (E + 1) * 2) ≤ k) :
    (p : ℝ)⁻¹ ^ spare d k < 2⁻¹ ^ (E * k) := by
  have pos : 0 < spare d k := Nat.div_pos setting.large (by positivity)
  have := inv_le_half_pow (large.trans setting.lt_prime.le)
  refine (pow_le_pow_left₀ (by positivity) this _).trans_lt (lt_of_not_ge fun le => ?_)
  rw [← pow_mul, half_pow_le_iff, mul_assoc] at le
  have := le_spare le
  omega

/-- **Step 5.** The few fits cover all but a sparse set of the directions, so one of them covers many. -/
theorem has_dense_fits : ForLargeK fun d E k =>
    ∀ (p : ℕ) [Fact p.Prime] (I : Finset (ZMod p)) (Z : (ZMod p)[X]), Setting I Z d k → HasDenseFits I Z d k E := by
  obtain ⟨E', hE', affine⟩ := coefficients_are_affine
  for_large_k [affine, lists_give_few fun d E => 2 * 2 ^ (1000 * (d + 1) * (E' d E + 1)),
    .le fun d E => (2 * 2 ^ (1000 * (d + 1) * (E' d E + 1))) ^ 2,
    .le fun d E => 2 ^ (1000 * (d + 1) * (E' d E + 1) * 2)]
  intro d E k ⟨affine, count, large₁, large₂⟩ p _ I Z setting Q s m G top data E₀ hE dense
  obtain ⟨𝓕, all, card⟩ := data.few_fits setting (count p I setting.toIsConfiguration)
    (Nat.le_mul_of_pos_right 2 (by positivity)) fun z => card_popularLines_le (large₁.trans_lt setting.lt_prime) (top z)
  have uncovered : (directions Z k).pr (fun h => G h ∧ ¬∃ A ∈ 𝓕, A.Covers top h) < 2⁻¹ ^ ((E₀ + 1) * k) := by
    refine lt_of_not_ge fun dense => ?_
    obtain ⟨A, listed, h, hh, ⟨mem, none⟩, covers⟩ := data.exists_fit setting affine (inv_pow_spare_lt setting large₂)
      (fun _ => And.left) ((half_pow_le_iff.2 (Nat.mul_le_mul_right k hE)).trans dense)
    obtain ⟨B, hB, same⟩ := all.complete A listed
    exact none ⟨B, hB, data.covers_of_equivalent setting same hh mem covers⟩
  have room : (#𝓕 + 1) * (2⁻¹ : ℝ) ^ ((E₀ + 1) * k) ≤ 2⁻¹ ^ (E₀ * k) := by
    refine le_trans ?_ (two_pow_mul_half_pow_le (a := k) (b := (E₀ + 1) * k) (by linarith))
    gcongr
    linarith [few_add_lt (k := k) (by have := setting.large; omega)]
  have covered : #𝓕 * (2⁻¹ : ℝ) ^ ((E₀ + 1) * k) < (directions Z k).pr fun h => G h ∧ ∃ A ∈ 𝓕, A.Covers top h := by
    linarith [(directions Z k).pr_and_add_pr_and_not G fun h => ∃ A ∈ 𝓕, A.Covers top h]
  obtain ⟨A, -, likely⟩ := exists_likely_of_cover (F := fun (A : Fit I Z Q k s m) h => G h ∧ A.Covers top h)
    (by exact fun h _ ⟨mem, A, hA, covers⟩ => ⟨A, hA, mem, covers⟩) (lt_of_le_of_lt (by positivity) covered) covered.le
  exact ⟨A, likely⟩

end ShamirLeakage.Inverse
