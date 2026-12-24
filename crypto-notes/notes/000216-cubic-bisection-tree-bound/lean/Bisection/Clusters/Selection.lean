import Bisection.Background.Balls
import Bisection.Background.LocalRules
import Bisection.Clusters.Free
import Shared.Probability.Gaussian.Basic

/-! # Selecting free clusters at random

A free cluster is selected if the further variables at all of its vertices lie below a threshold, which depends on its
color and size. This lowers the probability of each kind of cluster to any value that we like. (The paper takes a sum of
uniform variables modulo 1, to the same effect.) -/

noncomputable section

open MeasureTheory

namespace Bisection

variable {R : ℕ} {col : Rule} {K : Set Vertex} {v : Vertex}

/-- The probability that a rule makes `K` a free cluster of the color `b`. -/
def freeProbability (col : Rule) (b : Bool) (K : Set Vertex) : ℝ := (gaussians Site).real {Z | col Z ∈ freeOfColor b K}

/-- The free clusters whose further variables are all at most the threshold `t` for their color and size. -/
def Thinned (col : Rule) (t : Bool → ℕ → ℝ) (Z : Site ⊕ Vertex → ℝ) (K : Set Vertex) : Prop :=
  IsFree (col (Z ∘ .inl)) K ∧ ∀ v ∈ K, Z (.inr v) ≤ t (col (Z ∘ .inl) v) K.ncard

/-- Being free is a property of finitely many colors. -/
theorem measurable_isFree (K : Set Vertex) : Measurable (IsFree · K) := by
  rcases K.eq_empty_or_nonempty with empty | ⟨v, hv⟩
  · have never (c) : ¬IsFree c K := by
      rintro ⟨_ | _, -⟩ <;> exact Set.eq_empty_iff_forall_notMem.1 empty _ (.inl rfl)
    simp only [never, measurable_const]
  · obtain ⟨P, factors⟩ :=
      dependsOn_iff_exists_comp.1 ((dependsOn_isFree hv).mono (t := v.ball 6) fun _ => Vertex.mem_ball.2)
    rw [factors]
    exact (measurable_of_finite P).comp (measurable_comp_right Subtype.val)

theorem measurableSet_freeOfColor (b : Bool) (K : Set Vertex) : MeasurableSet (freeOfColor b K) :=
  ((measurable_isFree K).and (.forall fun v => measurable_const.imp
    ((measurable_pi_apply v).eq measurable_const))).setOf

/-- Thinning is a selection whose radius is 6 more than that of the rule. -/
theorem IsLocalRule.isSelection_thinned (h : IsLocalRule R col) (t : Bool → ℕ → ℝ) {R' : ℕ} (wide : R + 6 ≤ R') :
    IsSelection R' col (Thinned col t) where
  isCluster _ _ selected := selected.1.1
  measurable K := by
    have colors : Measurable fun Z : Site ⊕ Vertex → ℝ => col (Z ∘ .inl) := h.measurable.comp (measurable_comp_right _)
    refine (((measurable_isFree K).comp colors).and (.forall fun v => measurable_const.imp ?_)).setOf
    exact (measurable_pi_apply _).le' ((Measurable.of_discrete (f := (t · K.ncard))).comp colors.eval)
  commutes γ Z K := by
    have colors : col ((Z ∘ Sum.map (Site.map γ) γ) ∘ .inl) = col (Z ∘ .inl) ∘ γ := funext (h.commutes γ (Z ∘ .inl))
    rw [Thinned, Thinned, colors, isFree_comp_iff, Set.ncard_image_of_injective _ γ.injective, Set.forall_mem_image]
    rfl
  dependsOn K v hv := by
    suffices key : ∀ Z Z' : Site ⊕ Vertex → ℝ, (∀ s, tree.dist v (s.elim Site.owner id) ≤ R' → Z s = Z' s) →
        Thinned col t Z K → Thinned col t Z' K from
      fun Z Z' same => propext ⟨key Z Z' same, key Z' Z fun s hs => (same s hs).symm⟩
    rintro Z Z' same ⟨free, low⟩
    have colors (w) (hw : tree.dist v w ≤ 6) : col (Z ∘ .inl) w = col (Z' ∘ .inl) w :=
      h.dependsOn w fun s (hs : _ ≤ R) => same (.inl s) ((v.dist_triangle w s.owner).trans (by omega))
    refine ⟨(dependsOn_isFree hv colors).mp free, fun w hw => ?_⟩
    have near := free.1.dist_le hv hw
    rw [← colors w (by omega), ← same (.inr w) (near.trans (by omega))]
    exact low w hw

/-- The further variables are independent of each other and of the colors. -/
theorem IsLocalRule.probability_thinned (h : IsLocalRule R col) (t : Bool → ℕ → ℝ) (b : Bool) {n : ℕ}
    (size : K.ncard = n + 1) (hv : v ∈ K) :
    (gaussians (Site ⊕ Vertex)).real {Z | Thinned col t Z K ∧ col (Z ∘ .inl) v = b} =
      freeProbability col b K * normalCDF (t b (n + 1)) ^ (n + 1) := by
  obtain ⟨s, rfl⟩ := (Set.finite_of_ncard_pos (s := K) (by omega)).exists_finset_coe
  let free := {Z | col Z ∈ freeOfColor b s}
  let low : Set (Vertex → ℝ) := Set.pi s fun _ => Set.Iic (t b (n + 1))
  have hfree : MeasurableSet free := h.measurable (measurableSet_freeOfColor b s)
  have hlow : MeasurableSet low := .pi s.countable_toSet fun _ _ => measurableSet_Iic
  have split : {Z | Thinned col t Z s ∧ col (Z ∘ .inl) v = b} =
      (fun Z : Site ⊕ Vertex → ℝ => (Z ∘ .inl, Z ∘ .inr)) ⁻¹' free ×ˢ low := by
    ext Z
    constructor
    · rintro ⟨⟨isFree, below⟩, rfl⟩
      exact ⟨⟨isFree, fun w hw => isFree.1.same_color hw hv⟩,
        fun w hw => size ▸ isFree.1.same_color hw hv ▸ below w hw⟩
    · rintro ⟨⟨isFree, color⟩, below⟩
      refine ⟨⟨isFree, fun w hw => ?_⟩, color v hv⟩
      rw [size, show col (Z ∘ .inl) w = b from color w hw]
      exact below w hw
  rw [split, ← map_measureReal_apply ((measurable_comp_right _).prodMk (measurable_comp_right _)) (hfree.prod hlow),
    gaussians_map_comp_prod Sum.inl_injective Sum.inr_injective fun _ _ => Sum.inl_ne_inr, measureReal_prod_prod,
    measureReal_def _ low, gaussians.eq_def Vertex, Measure.infinitePi_pi _ fun _ _ => measurableSet_Iic,
    Finset.prod_const, ENNReal.toReal_pow, ← Set.ncard_coe_finset, size]
  rfl

theorem IsLocalRule.freeProbability_image (h : IsLocalRule R col) (γ : tree ≃g tree) (b : Bool) (K : Set Vertex) :
    freeProbability col b (γ '' K) = freeProbability col b K := by
  rw [freeProbability, freeProbability, ← h.invariant γ (measurableSet_freeOfColor b K)]
  simp only [freeOfColor, Set.mem_ofPred_eq, isFree_comp_iff, Set.forall_mem_image, Function.comp_apply]

/-- Some threshold lowers the probability `p` to exactly `q`. -/
theorem exists_threshold {p q : ℝ} (positive : 0 < q) (less : q < p) (n : ℕ) : ∃ t, p * normalCDF t ^ (n + 1) = q := by
  obtain ⟨a, ha⟩ := (((tendsto_normalCDF_atBot.pow (n + 1)).const_mul p).eventually
    (gt_mem_nhds (show _ < q by simpa))).exists
  obtain ⟨b, hb⟩ := (((tendsto_normalCDF_atTop.pow (n + 1)).const_mul p).eventually
    (lt_mem_nhds (show q < _ by simpa))).exists
  exact intermediate_value_univ a b (continuous_const.mul (continuous_normalCDF.pow _)) ⟨ha.le, hb.le⟩

/-- If a local rule has enough free stars and pairs of each color, then some of them can be selected so that their
probabilities are exactly `star b` and `pair`. -/
theorem IsLocalRule.exists_selection (h : IsLocalRule R col) {R' : ℕ} (wide : R + 6 ≤ R') {star : Bool → ℝ} {pair : ℝ}
    (stars : ∀ b, 0 < star b ∧ star b < freeProbability col b (starAt root))
    (pairs : ∀ b, 0 < pair ∧ pair < freeProbability col b {root, root'}) :
    ∃ Selected, IsSelection R' col Selected ∧
      (∀ v b, (gaussians (Site ⊕ Vertex)).real {Z | Selected Z (starAt v) ∧ col (Z ∘ .inl) v = b} = star b) ∧
      (∀ u v b, tree.Adj u v →
        (gaussians (Site ⊕ Vertex)).real {Z | Selected Z {u, v} ∧ col (Z ∘ .inl) v = b} = pair) ∧
      ∀ Z K K', Selected Z K → Selected Z K' → ∀ u ∈ K, ∀ v ∈ K', tree.Adj u v →
        col (Z ∘ .inl) u = col (Z ∘ .inl) v := by
  choose forStars hstars using fun b => exists_threshold (stars b).1 (stars b).2 3
  choose forPairs hpairs using fun b => exists_threshold (pairs b).1 (pairs b).2 1
  refine ⟨Thinned col fun b n => if n = 4 then forStars b else forPairs b, h.isSelection_thinned _ wide,
    fun v b => ?_, fun u v b adj => ?_, fun Z K K' hK hK' u hu v hv => hK.1.same_color hK'.1 hu hv⟩
  · obtain ⟨γ, rfl, -⟩ := exists_automorphism root v 1
    rw [h.probability_thinned _ b (ncard_starAt _) (self_mem_starAt _), ← image_starAt, h.freeProbability_image]
    exact hstars b
  · obtain ⟨γ, rfl, rfl⟩ := exists_automorphism_of_adj (root'_eq ▸ root.adj_step 0) adj
    rw [h.probability_thinned _ b (Set.ncard_pair adj.ne) (.inr rfl), ← Set.image_pair, h.freeProbability_image]
    exact hpairs b

end Bisection
