import WorstCaseEquivalence.Sensitivity.NotInvariant
import WorstCaseEquivalence.Sensitivity.Probe
import WorstCaseEquivalence.Sensitivity.Rounding
import Shared.Probability.Concentration.Hoeffding

/-!
# The attacker as a measuring instrument (Sections 8.4 and 9.3)

We estimate the three forms `H(D, D)`, `H(D', D)` and `H(D, D')`, and round the estimates to two features.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Cryptography Equiv Filter PermGroups

/-- The number of samples for one entry of a form, if the bias of the test is `1 / u`. -/
def sampleCount (n u : ℕ) : ℕ := u ^ 2 * n ^ 72

/-- The error that we allow in the sum of these samples. For their mean, it is `1 / (u n³⁵)`. -/
def tolerance (n u : ℕ) : ℕ := u * n ^ 37

/-- The runs of the test in one measurement: one for each of the three forms, each entry and each sample. -/
abbrev Trial (n u : ℕ) : Type := Fin 3 × Position n × Position n × Fin (sampleCount n u)

/-- The weighted answers of the test, added up for each entry of each form. -/
def tally {n u : ℕ} (probes : Trial n u → KeyMatrix n × ℤ) (answers : Trial n u → F2) (form : Fin 3) : Table n :=
  fun entry => ∑ i, if answers (form, entry.1, entry.2, i) = 1 then (probes (form, entry.1, entry.2, i)).2 else 0

/-- The two features that three estimates give. The first comes from `H(D, D)` alone. -/
def featuresOf {n : ℕ} (δ : ℕ) (x : Fin 3 → Table n) : Feature n × Feature n :=
  (roundedFeature (x 0) δ (x 0) (x 0), roundedFeature (x 0) δ (x 1) (x 2))

namespace Stripes
variable {n : ℕ} {Sub : Type} [MulAction (Perm (Fin n)) Sub] (S : Stripes n Sub) (T : Test n) (G : Subgroup (Perm (Fin n)))
  (D D' : Sub) (u : ℕ)

/-- Independent probes for all the runs. -/
def probes : Law (Trial n u → KeyMatrix n × ℤ) :=
  Law.pi fun t : Trial n u => S.probe G (![D, D', D] t.1) (![D, D, D'] t.1) t.2.1 t.2.2.1

/-- The estimates of the three forms, multiplied by the number of samples. -/
def estimates : Law (Fin 3 → Table n) := (S.probes G D D' u).bind fun p => (Law.pi fun t => T (p t).1).map (tally p)

/-- Every estimate is within the tolerance. -/
def Accurate (x : Fin 3 → Table n) : Prop := ∀ form c p,
  |x form (c, p) - sampleCount n u * S.sensitivity T G (![D, D', D] form) (![D, D, D'] form) c p| ≤ tolerance n u

variable {u}

/-- **Lemma 8.6.** The estimates are accurate, by Hoeffding's inequality. -/
theorem pr_not_accurate_le (hn : 0 < n) (hu : 0 < u) :
    ((S.estimates T G D D' u).pr fun x => ¬S.Accurate T G D D' u x) ≤ 6 * n ^ 4 * Real.exp (-(n ^ 2 / 8)) := by
  let run (t : Trial n u) : Law ℤ :=
    (S.probe G (![D, D', D] t.1) (![D, D, D'] t.1) t.2.1 t.2.2.1).bind fun x => (T x.1).map fun b => if b = 1 then x.2 else 0
  have independent : S.estimates T G D D' u = (Law.pi run).map fun x form entry => ∑ i, x (form, entry.1, entry.2, i) := by
    simp only [run, Law.pi_bind, Law.pi_map]
    rfl
  have mean (t) : (run t).ex (↑) = S.sensitivity T G (![D, D', D] t.1) (![D, D, D'] t.1) t.2.1 t.2.2.1 := by
    rw [← ex_probe]
    simp only [run, Law.ex_bind, Law.ex_map, apply_ite (Int.cast : ℤ → ℝ), Law.ex_ite, Int.cast_zero, mul_zero, add_zero]
    exact Law.ex_congr _ fun _ => mul_comm _ _
  have bounded (t) (x) (h : x ∈ (run t).support) : (-2 : ℝ) ≤ x ∧ (x : ℝ) ≤ 2 := by
    obtain ⟨y, hy, h⟩ := Law.mem_support_bind.1 h
    obtain ⟨b, -, h⟩ := Law.mem_support_map.1 h
    have := abs_le.1 (abs_weight_le hy)
    exact_mod_cast (by omega : -2 ≤ x ∧ x ≤ 2)
  have entry (q : Fin 3 × Position n × Position n) :
      ((Law.pi run).pr fun x => tolerance n u ≤ |∑ i, (x (q.1, q.2.1, q.2.2, i) : ℝ) -
        sampleCount n u * S.sensitivity T G (![D, D', D] q.1) (![D, D, D'] q.1) q.2.1 q.2.2|) ≤ 2 * Real.exp (-(n ^ 2 / 8)) := by
    have := Law.hoeffding_abs (fun i => run (q.1, q.2.1, q.2.2, i)) Finset.univ (fun _ => (↑)) (fun _ _ => bounded _)
      (Nat.cast_nonneg (tolerance n u))
    rw [← Law.pi_map_comp run (e := fun i => (q.1, q.2.1, q.2.2, i)) fun _ _ h => congrArg (·.2.2.2) h, Law.pr_map] at this
    simp only [mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    refine this.trans_eq (congrArg (fun x => 2 * Real.exp (-x)) ?_)
    rw [sampleCount, tolerance]
    push_cast
    field_simp
    ring
  rw [independent, Law.pr_map]
  refine (Law.pr_mono _ fun x h => ?_).trans (((Law.pi run).pr_exists_le_card_mul_const entry).trans_eq (by simp; ring))
  simp only [Accurate, not_forall, not_le, Int.cast_sum] at h
  obtain ⟨form, c, p, h⟩ := h
  exact ⟨(form, c, p), h.le⟩

variable {S T G D D'} {x : Fin 3 → Table n}

/-- Every equivalence maps the first feature to the second, since the sensitivity is permuted along with the subspaces. -/
theorem Accurate.smul_eq (h : S.Accurate T G D D' u x) {g : Perm (Fin n)} (hg : g ∈ G) (solution : g • D = D') :
    g • (featuresOf (tolerance n u) x).1 = (featuresOf (tolerance n u) x).2 := by
  subst solution
  have near {form c p c' p'}
      (same : S.sensitivity T G (![D, g • D, D] form) (![D, D, g • D] form) c' p' = S.sensitivity T G D D c p) :
      gapsOver (x 0) (tolerance n u) (x form (c', p')) = gapsOver (x 0) (tolerance n u) (x 0 (c, p)) := by
    have := h form c' p'
    rw [same] at this
    have : |(x form (c', p') : ℝ) - x 0 (c, p)| ≤ 2 * tolerance n u :=
      two_mul (tolerance n u : ℝ) ▸ (abs_sub_le _ _ _).trans (add_le_add this ((abs_sub_comm _ _).trans_le (h 0 c p)))
    exact gapsOver_eq (by exact_mod_cast this)
  refine smul_roundedFeature_eq_iff.2 fun c p => ⟨near ?_, near ?_⟩
  · have := S.sensitivity_smul T D D hg G.one_mem c p
    rwa [one_smul] at this
  · have := S.sensitivity_smul T D D G.one_mem hg c p
    rwa [one_smul] at this

/-- If `G` fixes the first feature, then the sensitivity is nearly invariant. -/
theorem Accurate.nearlyInvariant (h : S.Accurate T G D D' u x) (hu : 0 < u) (large : 4 * n ^ 4 + 2 ≤ (n ^ 5 : ℝ)) (hn : 0 < n)
    (fixes : Fixes G (featuresOf (tolerance n u) x).1) : NearlyInvariant G (S.sensitivity T G D D) (1 / u / n ^ 30) := by
  have near {c p c' p'} (same : gapsOver (x 0) (tolerance n u) (x 0 (c, p)) = gapsOver (x 0) (tolerance n u) (x 0 (c', p'))) :
      S.sensitivity T G D D c' p' - S.sensitivity T G D D c p ≤ 1 / u / n ^ 30 := by
    have accurate (c p) : |x 0 (c, p) - sampleCount n u * S.sensitivity T G D D c p| ≤ tolerance n u := h 0 c p
    have close := sub_le_of_gapsOver_eq same
    rw [show Fintype.card (Position n × Position n) = n ^ 4 by simp; ring] at close
    have close : (x 0 (c', p') : ℝ) - x 0 (c, p) ≤ 4 * tolerance n u * n ^ 4 := by exact_mod_cast close
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < sampleCount n u by rw [sampleCount]; positivity)
    rw [show sampleCount n u * (1 / u / n ^ 30 : ℝ) = tolerance n u * n ^ 5 by rw [sampleCount, tolerance]; push_cast; field_simp]
    linarith [(abs_le.1 (accurate c p)).2, (abs_le.1 (accurate c' p')).1,
      mul_le_mul_of_nonneg_left large (Nat.cast_nonneg (tolerance n u))]
  intro g hg c p
  obtain ⟨first, second⟩ := smul_roundedFeature_eq_iff.1 (fixes g hg) c p
  exact ⟨abs_sub_le_iff.2 ⟨near first.symm, near first⟩, abs_sub_le_iff.2 ⟨near second.symm, near second⟩⟩

end Stripes

variable {α : Type} {e : α → Tree} {n u : α → ℕ} {Sub : α → Type} [∀ a, Coded (Sub a)] [∀ a, MulAction (Perm (Fin (n a))) (Sub a)]
  {G : ∀ a, Subgroup (Perm (Fin (n a)))} {S : ∀ a, Stripes (n a) (Sub a)} {D D' : ∀ a, Sub a}

@[ptime] theorem ptime_sampleCount (hn : PTime e n) (hu : PTime e u) : PTime e fun a => sampleCount (n a) (u a) := by
  unfold sampleCount
  polytime

private theorem ptime_featuresOf_tally {probes : ∀ a, Trial (n a) (u a) → KeyMatrix (n a) × ℤ}
    {answers : ∀ a, Trial (n a) (u a) → F2} (hn : PTime e n) (hu : PTime e u) (hp : PTime e probes) (ha : PTime e answers) :
    PTime e fun a => featuresOf (tolerance (n a) (u a)) (tally (probes a) (answers a)) := by
  have hδ : PTime e fun a => tolerance (n a) (u a) := by polytime
  have h (form : Fin 3) : PTime e fun a => tally (probes a) (answers a) form := by
    unfold tally
    polytime
  exact (ptime_roundedFeature hn (h 0) hδ (h 0) (h 0)).pair (ptime_roundedFeature hn (h 0) hδ (h 1) (h 2))

private theorem papprox_probes (hn : PTime e n) (hu : PTime e u) (hG : PTime e G) (act : PAct e (fun a => Fin (n a)) Sub)
    (hS : PStripes e S) (hD : PTime e D) (hD' : PTime e D') : PApprox e fun a => (S a).probes (G a) (D a) (D' a) (u a) := by
  unfold Stripes.probes
  ptime [papprox_probe]

/-- Apart from the runs of the test, the measurement takes polynomial time. -/
theorem pqueries_measurement (hn : PTime e n) (hu : PTime e u) (hG : PTime e G) (act : PAct e (fun a => Fin (n a)) Sub)
    (hS : PStripes e S) (hD : PTime e D) (hD' : PTime e D') : PQueries e (fun a => Trial (n a) (u a)) fun a T =>
      ((S a).estimates T (G a) (D a) (D' a) (u a)).map (featuresOf (tolerance (n a) (u a))) := by
  refine ⟨fun a => Trial (n a) (u a) → KeyMatrix (n a) × ℤ, inferInstance, fun a => (S a).probes (G a) (D a) (D' a) (u a),
    fun a p t => (p t).1, fun a p answers => featuresOf (tolerance (n a) (u a)) (tally p answers),
    papprox_probes hn hu hG act hS hD hD', by ptime,
    ptime_featuresOf_tally hn.weaken.weaken hu.weaken.weaken PTime.var.weaken .var, fun _ _ => ?_⟩
  simp only [Stripes.estimates, Law.bind_map, Law.map_map]

/-- **The attacker as a measuring instrument.** With the test, one finds features of `D` and of `D'` that every equivalence
matches. If the stripes suit `D`, then `G` does not fix the feature of `D`. -/
theorem exists_measurement (hn : PTime e n) (hu : PTime e u) (hG : PTime e G) (act : PAct e (fun a => Fin (n a)) Sub)
    (hS : PStripes e S) (hD : PTime e D) (hD' : PTime e D') :
    ∃ (measure : ∀ a, Test (n a) → Law (Feature (n a) × Feature (n a))) (n₀ : ℕ),
      PQueries e (fun a => Trial (n a) (u a)) measure ∧
      ∀ a T, n₀ ≤ n a → 0 < u a → u a ≤ 2 ^ n a → Separates T (1 / u a) →
        ((measure a T).pr fun x => ¬((∀ g ∈ G a, g • D a = D' a → g • x.1 = x.2) ∧
          ((S a).Suit (G a) (D a) → ¬Fixes (G a) x.1))) ≤ 1 / 2 ^ (3 * n a) := by
  have unlikely : ∀ᶠ n : ℕ in atTop, 6 * n ^ 4 * Real.exp (-(n ^ 2 / 8)) ≤ 1 / 2 ^ (3 * n) := by
    filter_upwards [show ∀ᶠ n : ℕ in atTop, 6 * n ^ 4 * Real.exp (-(n ^ 2 / 8)) * 2 ^ (3 * n) ≤ 1 by growth] with n h
    exact (le_div_iff₀ (by positivity)).2 h
  have large : ∀ᶠ n : ℕ in atTop, 4 * n ^ 4 + 2 ≤ (n ^ 5 : ℝ) := by growth
  obtain ⟨n₀, h⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and (unlikely.and (large.and sensitivity_not_invariant)))
  refine ⟨_, n₀, pqueries_measurement hn hu hG act hS hD hD', fun a T ha pos le hT => ?_⟩
  obtain ⟨hn, unlikely, large, notInvariant⟩ := h _ ha
  rw [Law.pr_map]
  refine (Law.pr_mono _ fun x => mt fun accurate => ?_).trans
    (((S a).pr_not_accurate_le T (G a) (D a) (D' a) hn pos).trans unlikely)
  exact ⟨fun g => accurate.smul_eq, fun suit fixes => notInvariant suit
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le)) hT (accurate.nearlyInvariant pos large hn fixes)⟩

end WorstCaseEquivalence
