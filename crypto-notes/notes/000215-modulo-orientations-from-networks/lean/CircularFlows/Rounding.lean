import CircularFlows.Rounding.Lemmas
import CircularFlows.TreePacking

/-! # Rounding to flows and orientations (Section 4)

By Theorem 3.1, currents with values in any interval of length 1/τ attain every boundary modulo 1. The interval
[1/r, 1 - 1/r] gives a circular `r`-flow. An interval centered at 1/(2m), multiplied by `m` and rounded, tells us which edges to
reverse to obtain prescribed out-degrees modulo `m`. -/

namespace CircularFlows
open CircularFlows Finset

variable {V E : Type} [Fintype V] [Fintype E]

/-- Currents with values in any interval of length 1/τ attain every boundary modulo 1. -/
theorem Multigraph.exists_boundary [Nonempty V] (G : Multigraph V E) (pos : 0 < G.strength) (a : ℝ) (y : V → ℝ)
    (sum : ∑ v, y v = 0) :
    ∃ h : E → ℝ, (∀ e, a ≤ h e ∧ h e ≤ a + 1 / G.strength) ∧ ∀ v, G.boundary h v ≡ y v [PMOD 1] :=
  (G.partitionInequalities_inv_strength pos).exists_boundary (fun _ => by positivity) (fun _ => a) y sum

/-! ## Circular flows -/

section Bound
variable {t : ℝ}

theorem two_le_flowBound (one : 1 < t) : 2 ≤ 2 * t / (t - 1) := by rw [le_div_iff₀ (by linarith)]; linarith

/-- For r = 2t / (t - 1), the interval [1/r, 1 - 1/r] has length 1/t. -/
theorem flowBound_interval (one : 1 < t) : 1 - 1 / (2 * t / (t - 1)) = 1 / (2 * t / (t - 1)) + 1 / t := by
  have : t ≠ 0 := by positivity
  rw [one_div_div]
  field_simp
  ring

theorem flowBound_lt {l : ℝ} (two : 2 < l) (large : l / 2 < t) : 2 * t / (t - 1) < 2 + 4 / (l - 2) := by
  rw [add_div' _ _ _ (by linarith : 0 < l - 2).ne', div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

end Bound

theorem Multigraph.hasCircularFlow_of_strength [Nonempty V] (G : Multigraph V E) (one : 1 < G.strength) :
    G.HasCircularFlow (2 * G.strength / (G.strength - 1)) := by
  rw [G.hasCircularFlow_iff (two_le_flowBound one), flowBound_interval one]
  exact G.exists_boundary (by linarith) _ (fun _ => 0) sum_const_zero

/-- **Theorem 1.3.** -/
theorem flows_from_strength : FlowsFromStrength := by
  intro V E _ _ _ G
  refine ⟨fun connected bridgeless => ?_, G.hasCircularFlow_of_strength⟩
  have two : G.IsEdgeConnected 2 := fun S u hu v hv => by
    have := card_pos.2 (G.preconnected_iff_cut_nonempty.1 connected.preconnected S u hu v hv)
    have := bridgeless S
    omega
  simpa using (strength_from_connectivity V E G 2 one_le_two two).2

theorem flows_from_packing : FlowsFromPacking := by
  intro V E _ _ G t one packs
  obtain _ | _ := subsingleton_or_nontrivial V
  · exact G.hasCircularFlow_of_loops (fun _ => Subsingleton.elim _ _) (two_le_flowBound one)
  · have strong : t ≤ G.strength := (fractional_tree_packing V E G).2 packs
    refine (G.hasCircularFlow_of_strength (one.trans_le strong)).mono ?_
    rw [div_le_div_iff₀] <;> linarith

theorem flows_from_connectivity : FlowsFromConnectivity := by
  intro V E _ _ G l three connected
  have two : (2 : ℝ) < l := by exact_mod_cast three
  obtain _ | _ := subsingleton_or_nontrivial V
  · exact ⟨2, lt_add_of_pos_right _ (div_pos four_pos (by linarith)),
      G.hasCircularFlow_of_loops (fun _ => Subsingleton.elim _ _) le_rfl⟩
  · have strong := (strength_from_connectivity V E G l (by omega) connected).2
    exact ⟨_, flowBound_lt two strong, G.hasCircularFlow_of_strength (by linarith)⟩

/-! ## Orientations -/

namespace Multigraph
variable (G : Multigraph V E) {m : ℕ}

theorem cut_nonempty_of_strength_pos (pos : 0 < G.strength) {S : Finset V} {u v : V} (hu : u ∈ S) (hv : v ∉ S) :
    (G.cut S).Nonempty := by
  classical
  have bound := G.strength_mul_le le_rfl (P := fun w => if w ∈ S then 0 else 1)
    (Fin.forall_fin_two.2 ⟨⟨u, ite_eq_left hu⟩, v, ite_eq_right hv⟩)
  obtain ⟨e, he⟩ := card_pos.1 (Nat.cast_pos.1 ((mul_pos pos (by norm_num)).trans_le bound))
  exact ⟨e, by rw [mem_crossing] at he; rw [G.mem_cut]; clear * - he; grind⟩

/-- Round a current with values strictly between 0 and 1, and reverse the edges that are rounded up. In a connected graph, the
result is strongly connected: otherwise all the rounding errors on some cut would point the same way. -/
theorem isStronglyConnected_reverse (pos : 0 < G.strength) {h : E → ℝ} {h' : E → ℤ} (strict : ∀ e, 0 < h e ∧ h e < 1)
    (values : ∀ e, h' e = 0 ∨ h' e = 1) (same : ∀ v, (G.boundary h' v : ℤ) = G.boundary h v) :
    (G.reverse (h' · = 1)).IsStronglyConnected := by
  classical
  refine isStronglyConnected_of_edge_leaves _ fun S u hu v hv => ?_
  by_contra! closed
  let error (e : E) : ℝ := (if G.tail e ∈ S then h' e - h e else 0) - if G.head e ∈ S then h' e - h e else 0
  have total : ∑ e, error e = 0 := by
    rw [← G.sum_boundary]
    exact sum_eq_zero fun v _ => by rw [boundary_sub, boundary_intCast, same, sub_self]
  have across (e) (he : e ∈ G.cut S) : 0 < error e := by
    have := closed e
    obtain ⟨above, below⟩ := strict e
    rw [G.mem_cut] at he
    by_cases hh : G.head e ∈ S <;> obtain value | value := values e <;>
      simp [error, reverse, he, hh, value, above, below] at this ⊢
  have nonneg (e) : 0 ≤ error e := by
    by_cases he : e ∈ G.cut S
    · exact (across e he).le
    · simp [error, show G.tail e ∈ S ↔ G.head e ∈ S by rw [G.mem_cut] at he; clear * - he; tauto]
  obtain ⟨e, he⟩ := G.cut_nonempty_of_strength_pos pos hu hv
  exact (sum_pos' (fun e _ => nonneg e) ⟨e, mem_univ e, across e he⟩).ne' total

/-- **Theorem 1.1**, in terms of the strength. -/
theorem exists_orientation [Nonempty V] (one : 1 ≤ m) (strong : m ≤ G.strength) (α : V → ℤ)
    (sum : ∑ v, α v ≡ Fintype.card E [ZMOD m]) :
    ∃ D : Multigraph V E, D.IsOrientationOf G ∧ D.HasOutDegreesModulo m α ∧ (m < G.strength → D.IsStronglyConnected) := by
  classical
  have m_pos : (0 : ℝ) < m := by exact_mod_cast one
  have pos := m_pos.trans_le strong
  -- The out-degrees must be lowered by a vector `β` of sum zero.
  obtain ⟨β, zero, lowers⟩ : ∃ β : V → ℤ, ∑ v, β v = 0 ∧ ∀ v, G.outDegree v - β v ≡ α v [ZMOD m] := by
    obtain ⟨j, hj⟩ := sum.dvd
    obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨fun v => G.outDegree v - α v - m * if v = v₀ then j else 0, ?_, fun v => ?_⟩
    · simp [sum_sub_distrib, G.sum_outDegree_univ, hj]
    · exact Int.modEq_iff_dvd.2 ⟨-if v = v₀ then j else 0, by ring⟩
  -- A current within m / (2τ) ≤ 1/2 of 1/2 has the boundary `β` modulo `m`.
  obtain ⟨h, near, z, congruent⟩ : ∃ h : E → ℝ, (∀ e, |h e - 1 / 2| ≤ m / G.strength / 2) ∧
      ∃ z : V → ℤ, ∀ v, G.boundary h v = (β v + m * z v : ℤ) := by
    obtain ⟨g, within, congruent⟩ := G.exists_boundary pos ((1 / m - 1 / G.strength) / 2) (fun v => β v / m)
      (by rw [← sum_div, ← Int.cast_sum, zero]; simp)
    choose z hz using fun v => modEq_one_iff.1 (congruent v)
    refine ⟨fun e => m * g e, fun e => ?_, z, fun v => by rw [boundary_const_mul, hz]; push_cast; field_simp⟩
    have lower := mul_le_mul_of_nonneg_left (within e).1 m_pos.le
    have upper := mul_le_mul_of_nonneg_left (within e).2 m_pos.le
    have cancel := mul_one_div_cancel m_pos.ne'
    rw [abs_le, ← mul_one_div (m : ℝ)]
    constructor <;> linarith
  simp only [abs_le] at near
  -- Round it, and reverse the edges that get the value 1.
  have short : m / G.strength ≤ 1 := (div_le_one pos).2 strong
  obtain ⟨h', values, same⟩ := G.exists_two_valued (h := h) 0
    (fun e => by push_cast; constructor <;> linarith [(near e).1, (near e).2]) fun v => modEq_zero_iff.2 ⟨_, congruent v⟩
  refine ⟨G.reverse (h' · = 1), G.reverse_isOrientationOf _, fun v => ?_, fun stronger => ?_⟩
  · have indicator : (fun e => if h' e = 1 then 1 else 0) = h' := funext fun e => by have := values e; omega
    rw [outDegree_reverse, indicator, Int.cast_injective ((same v).trans (congruent v))]
    exact .trans (Int.modEq_iff_dvd.2 ⟨z v, by ring⟩) (lowers v)
  · have shorter : m / G.strength < 1 := (div_lt_one pos).2 stronger
    exact G.isStronglyConnected_reverse pos (fun e => by constructor <;> linarith [(near e).1, (near e).2]) values same

/-- **Theorem 1.1, last sentence.** -/
theorem exists_stronglyConnected [Nonempty V] (one : 1 ≤ m) (strong : m < G.strength) (α : V → ℤ)
    (sum : ∑ v, α v ≡ Fintype.card E [ZMOD m]) :
    ∃ D : Multigraph V E, D.IsOrientationOf G ∧ D.HasOutDegreesModulo m α ∧ D.IsStronglyConnected :=
  let ⟨D, orients, degrees, connected⟩ := G.exists_orientation one strong.le α sum
  ⟨D, orients, degrees, connected strong⟩

end Multigraph

/-- **Theorem 1.1.** -/
theorem prescribed_out_degrees : PrescribedOutDegrees := by
  intro V E _ _ _ G m one trees α sum
  obtain ⟨D, orients, degrees, -⟩ := G.exists_orientation one ((tree_packing V E G m).1 trees) α sum
  exact ⟨D, orients, degrees⟩

/-- **Corollary 1.2.** Since 2 (k + 1) ≡ 1, we prescribe `k + 1` times the degree as the out-degree. -/
theorem modulo_orientations : ModuloOrientations := by
  classical
  intro V E _ _ G k connected
  obtain _ | _ := subsingleton_or_nontrivial V
  · refine ⟨G, fun _ => rfl, fun v => ?_, fun u v => Subsingleton.elim u v ▸ .refl⟩
    simp [Multigraph.outDegree, Multigraph.inDegree, eq_iff_true_of_subsingleton]
  have strong : (2 * k + 1 : ℕ) < G.strength := by
    have := (strength_from_connectivity V E G _ (by omega) connected).2
    push_cast at this ⊢
    linarith
  have sum : ∑ v, (k + 1 : ℤ) * G.degree v ≡ Fintype.card E [ZMOD (2 * k + 1 : ℕ)] := by
    rw [← mul_sum, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
    exact Int.modEq_iff_dvd.2 ⟨-Fintype.card E, by push_cast; ring⟩
  obtain ⟨D, orients, degrees, connected⟩ := G.exists_stronglyConnected (by omega) strong _ sum
  refine ⟨D, orients, fun v => ?_, connected⟩
  obtain ⟨j, hj⟩ := (degrees v).dvd
  simp only [← orients.outDegree_add_inDegree] at hj
  refine Int.modEq_iff_dvd.2 ⟨2 * j - D.outDegree v - D.inDegree v, ?_⟩
  push_cast at hj ⊢
  linear_combination 2 * hj

end CircularFlows
