import CircularFlows.Statements
import CircularFlows.Graphs.Boundary

/-! # Partitions and strength

In the proofs the parts of a partition are numbered, so that a partition into `k` parts is a surjection `P : V → Fin k`. -/

namespace CircularFlows
open CircularFlows Finset

variable {V E ι : Type} [Fintype V] [Fintype E]

/-- The nonempty fibers of any map can be numbered. -/
theorem exists_numbering [DecidableEq ι] (P : V → ι) :
    ∃ Q : V → Fin #(univ.image P), Q.Surjective ∧ ∀ u v, Q u = Q v ↔ P u = P v := by
  refine ⟨fun v => (univ.image P).equivFin ⟨P v, by simp⟩, fun i => ?_, by simp⟩
  obtain ⟨v, -, hv⟩ := mem_image.1 ((univ.image P).equivFin.symm i).2
  exact ⟨v, by simp [hv]⟩

namespace Multigraph
variable (G : Multigraph V E) {k : ℕ}

omit [Fintype V] in
@[simp] theorem mem_crossing {P : V → ι} {e : E} : e ∈ G.crossing P ↔ P (G.tail e) ≠ P (G.head e) := by
  simp [crossing]

omit [Fintype V] in
theorem crossing_eq [DecidableEq ι] (P : V → ι) : G.crossing P = ({e | P (G.tail e) ≠ P (G.head e)} : Finset E) := by
  ext; simp

/-- An edge between two parts lies in the cuts of both. -/
theorem sum_cut_parts [Fintype ι] [DecidableEq ι] (P : V → ι) (s : E → ℝ) :
    ∑ i, ∑ e ∈ G.cut {v | P v = i}, s e = 2 * ∑ e ∈ G.crossing P, s e := by
  have part (i) : ∑ e ∈ G.cut {v | P v = i}, s e =
      ∑ e ∈ G.crossing P, ((if P (G.tail e) = i then s e else 0) + if P (G.head e) = i then s e else 0) := by
    simp only [Multigraph.cut, crossing_eq, sum_filter, mem_filter, mem_univ, true_and]
    exact sum_congr rfl fun e _ => by grind
  simp only [part]
  rw [sum_comm]
  simp [sum_add_distrib, two_mul]

/-- A claim about |P| and δ(P) may be checked on the partitions with numbered parts. -/
theorem forall_finpartition_iff [DecidableEq V] (p : ℕ → Finset E → Prop) :
    (∀ P : Finpartition (univ : Finset V), p #P.parts (G.crossing P.part)) ↔
      ∀ k (P : V → Fin k), P.Surjective → p k (G.crossing P) := by
  have parts (P : Finpartition (univ : Finset V)) : univ.image P.part = P.parts :=
    (image_subset_iff.2 (by simp)).antisymm fun S hS => by simpa using P.part_surjOn hS
  refine ⟨fun h k P onto => ?_, fun h P => ?_⟩
  · obtain ⟨Q, same⟩ : ∃ Q : Finpartition (univ : Finset V), ∀ u v, Q.part u = Q.part v ↔ P u = P v := by
      have : DecidableRel (Setoid.ker P).r := Classical.decRel _
      refine ⟨.ofSetoid (Setoid.ker P), fun u v => ?_⟩
      rw [← Finpartition.mem_part_iff_part_eq_part _ (mem_univ u) (mem_univ v), Finpartition.mem_part_ofSetoid_iff_rel]
      exact eq_comm
    choose rep hrep using onto
    have card : #(univ : Finset (Fin k)) = #Q.parts :=
      card_bij (fun i _ => Q.part (rep i)) (by simp) (by simp [same, hrep]) (by simp [← parts, same, hrep])
    simpa only [← card, card_fin, crossing_eq, ne_eq, same] using h Q
  · obtain ⟨Q, onto, same⟩ := exists_numbering P.part
    simpa only [crossing_eq, ne_eq, same, parts] using h _ Q onto

theorem partitionInequalities_iff {s : E → ℝ} :
    G.PartitionInequalities s ↔ ∀ k (P : V → Fin k), P.Surjective → (k - 1 : ℝ) ≤ ∑ e ∈ G.crossing P, s e := by
  classical
  exact G.forall_finpartition_iff fun k F => (k - 1 : ℝ) ≤ ∑ e ∈ F, s e

variable {G} in
/-- The partition inequalities apply to the fibers of any map. -/
theorem PartitionInequalities.image [DecidableEq ι] {s : E → ℝ} (h : G.PartitionInequalities s) (P : V → ι) :
    (#(univ.image P) - 1 : ℝ) ≤ ∑ e ∈ G.crossing P, s e := by
  obtain ⟨Q, onto, same⟩ := exists_numbering P
  simpa only [crossing_eq, ne_eq, same] using G.partitionInequalities_iff.1 h _ Q onto

/-- There are finitely many partitions. -/
private theorem finite_ratios [DecidableEq V] :
    {x | ∃ P : Finpartition (univ : Finset V), 2 ≤ #P.parts ∧ x = #(G.crossing P.part) / (#P.parts - 1 : ℝ)}.Finite :=
  (Set.finite_range fun P : Finpartition (univ : Finset V) => #(G.crossing P.part) / (#P.parts - 1 : ℝ)).subset
    fun _ ⟨P, _, eq⟩ => ⟨P, eq.symm⟩

theorem strength_mul_le (two : 2 ≤ k) {P : V → Fin k} (onto : P.Surjective) :
    G.strength * (k - 1) ≤ #(G.crossing P) := by
  classical
  refine (G.forall_finpartition_iff fun k F => 2 ≤ k → G.strength * (k - 1) ≤ #F).1 (fun Q two => ?_) k P onto two
  exact (le_div_iff₀ (sub_pos.2 (Nat.one_lt_cast.2 two))).1 (csInf_le (finite_ratios G).bddBelow ⟨Q, two, rfl⟩)

/-- Intervals of length 1/τ satisfy the partition inequalities. -/
theorem partitionInequalities_inv_strength (pos : 0 < G.strength) : G.PartitionInequalities fun _ => 1 / G.strength := by
  refine G.partitionInequalities_iff.2 fun k P onto => ?_
  rw [sum_const, nsmul_eq_mul, mul_one_div, le_div_iff₀' pos]
  obtain two | one := le_or_gt 2 k
  · exact G.strength_mul_le two onto
  · have : (k : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ one
    exact (mul_nonpos_of_nonneg_of_nonpos pos.le (by linarith)).trans (Nat.cast_nonneg _)

variable [Nontrivial V] {t : ℝ}

/-- Some partition attains the strength. -/
theorem exists_strength_mul_eq : ∃ k ≥ 2, ∃ P : V → Fin k, P.Surjective ∧ G.strength * (k - 1) = #(G.crossing P) := by
  classical
  obtain ⟨Q, two, eq⟩ := Set.Nonempty.csInf_mem
    (by exact ⟨_, ⊥, by rw [Finpartition.card_bot]; exact Fintype.one_lt_card, rfl⟩) (finite_ratios G)
  by_contra! none
  exact (G.forall_finpartition_iff fun k F => 2 ≤ k → G.strength * (k - 1) ≠ #F).2 (fun k P onto two => none k two P onto) Q two
    ((eq_div_iff (sub_pos.2 (Nat.one_lt_cast.2 two)).ne').1 eq)

theorem le_strength (h : ∀ k ≥ 2, ∀ P : V → Fin k, P.Surjective → t * (k - 1) ≤ #(G.crossing P)) : t ≤ G.strength := by
  obtain ⟨k, two, P, onto, eq⟩ := G.exists_strength_mul_eq
  have : (2 : ℝ) ≤ k := by exact_mod_cast two
  exact le_of_mul_le_mul_right (eq ▸ h k two P onto) (by linarith)

theorem lt_strength (h : ∀ k ≥ 2, ∀ P : V → Fin k, P.Surjective → t * (k - 1) < #(G.crossing P)) : t < G.strength := by
  obtain ⟨k, two, P, onto, eq⟩ := G.exists_strength_mul_eq
  have : (2 : ℝ) ≤ k := by exact_mod_cast two
  exact lt_of_mul_lt_mul_right (eq ▸ h k two P onto) (by linarith)

omit [Nontrivial V] in
variable {G} in
/-- In a λ-edge-connected graph, at least λ k / 2 edges run between `k` parts. -/
theorem IsEdgeConnected.le_card_crossing {l : ℕ} (h : G.IsEdgeConnected l) (two : 2 ≤ k) {P : V → Fin k}
    (onto : P.Surjective) : (k * l : ℝ) ≤ 2 * #(G.crossing P) := by
  have part (i : Fin k) : (l : ℝ) ≤ ∑ _ ∈ G.cut {v | P v = i}, (1 : ℝ) := by
    obtain ⟨j, ne⟩ := Fintype.exists_ne_of_one_lt_card (by rwa [Fintype.card_fin]) i
    obtain ⟨u, rfl⟩ := onto i
    obtain ⟨v, rfl⟩ := onto j
    simpa using h {w | P w = P u} u (by simp) v (by simpa)
  simpa using (sum_le_sum fun i _ => part i).trans_eq (G.sum_cut_parts P _)

end Multigraph

/-- Inequality (1.1). -/
theorem strength_from_connectivity : StrengthFromConnectivity := by
  intro V E _ _ _ G l one connected
  have two : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.one_lt_card
  have one : (1 : ℝ) ≤ l := by exact_mod_cast one
  have bound : (l * Fintype.card V / (2 * (Fintype.card V - 1)) : ℝ) ≤ G.strength := by
    refine G.le_strength fun k hk P onto => ?_
    have few : (k : ℝ) ≤ Fintype.card V := by simpa using Fintype.card_le_of_surjective P onto
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith only [connected.le_card_crossing hk onto, few, one, two]
  refine ⟨bound, lt_of_lt_of_le ?_ bound⟩
  rw [lt_div_iff₀ (by linarith)]
  linarith

end CircularFlows
