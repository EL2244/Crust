import MatchingSDP.Formulations.Linear

/-!
# Linear formulations from dynamic programs

The formulation has a variable for each transition of the program, and describes the flows of one unit from the initial
state to the final one.
-/

namespace MatchingSDP

open Finset Classical

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {A Q : Type} [Fintype A] {r : ℕ}

/-- A dynamic program with states `Q` and transitions `A`. A transition reduces the state `source a` to the state
`target a`, of smaller rank, and contributes the vector `gain a`. The last three fields are the recurrence, which says
that the solutions for a state are the total gains of the paths from it to the final state. -/
structure DynamicProgram (Q A : Type) (E : Type*) [AddCommGroup E] where
  solutions : Q → Set E
  final : Q
  (source target : A → Q)
  gain : A → E
  rank : Q → ℕ
  rank_final : rank final = 0
  rank_lt : ∀ a, rank (target a) < rank (source a)
  zero_mem : 0 ∈ solutions final
  add_mem : ∀ a, ∀ x ∈ solutions (target a), gain a + x ∈ solutions (source a)
  split : ∀ q, ∀ x ∈ solutions q, (q = final ∧ x = 0) ∨ ∃ a, source a = q ∧ ∃ y ∈ solutions (target a), gain a + y = x

namespace DynamicProgram

variable (D : DynamicProgram Q A E)

/-- What flows out of a state. -/
noncomputable def outflow (y : A → ℝ) (q : Q) : ℝ := ∑ a with D.source a = q, y a

/-- What flows into a state. -/
noncomputable def inflow (y : A → ℝ) (q : Q) : ℝ := ∑ a with D.target a = q, y a

/-- The flows of one unit from `start` to the final state. -/
def flows (start : Q) : Set (A → ℝ) :=
  {y | ∀ a, 0 ≤ y a} ∩ {y | D.outflow y - D.inflow y = incidence {start} - incidence {D.final}}

/-- Every solution is the total gain of a flow along one path. -/
theorem exists_flow (q : Q) {x : E} (hx : x ∈ D.solutions q) : ∃ y ∈ D.flows q, ∑ a, y a • D.gain a = x := by
  induction q using (measure D.rank).wf.induction generalizing x with | _ q ih
  obtain ⟨rfl, rfl⟩ | ⟨a, rfl, rest, mem, rfl⟩ := D.split q x hx
  · exact ⟨0, ⟨fun _ => le_rfl, funext fun q => by simp [outflow, inflow]⟩, by simp⟩
  obtain ⟨y, ⟨nonneg, conserved⟩, rfl⟩ := ih _ (D.rank_lt a) mem
  refine ⟨fun b => (if b = a then 1 else 0) + y b, ⟨fun b => add_nonneg (by positivity) (nonneg b), funext fun q => ?_⟩,
    by simp [add_smul, sum_add_distrib]⟩
  have := congrFun conserved q
  simp only [outflow, inflow, sum_add_distrib, sum_ite_eq', mem_filter, mem_univ, true_and, Pi.sub_apply,
    incidence_apply, Set.mem_singleton_iff] at this ⊢
  grind

/-- The expected total gain of the random walk from `q` that follows each transition with a probability proportional to
its flow. -/
noncomputable def walk (y : A → ℝ) (q : Q) : E :=
  ∑ a : {a // D.source a = q}, (y a / D.outflow y q) • (D.gain a + walk y (D.target a))
termination_by D.rank q
decreasing_by exact (D.rank_lt a).trans_eq (congrArg _ a.2)

theorem walk_eq (y : A → ℝ) (q : Q) :
    D.walk y q = ∑ a with D.source a = q, (y a / D.outflow y q) • (D.gain a + D.walk y (D.target a)) := by
  rw [walk, sum_subtype {a | D.source a = q} (p := (D.source · = q)) (by simp)]

theorem walk_final (y : A → ℝ) : D.walk y D.final = 0 := by
  rw [walk_eq, filter_false_of_mem fun a _ h => by simpa [h, D.rank_final] using D.rank_lt a, sum_empty]

variable {D} {y : A → ℝ} {start : Q}

/-- The walk does not get stuck: a state that receives some flow is final or passes it on. -/
theorem final_or_outflow_pos (hy : y ∈ D.flows start) {q : Q} (receives : q = start ∨ 0 < D.inflow y q) :
    q = D.final ∨ 0 < D.outflow y q := by
  have conserved := congrFun hy.2 q
  have : 0 ≤ D.inflow y q := sum_nonneg fun a _ => hy.1 a
  simp only [Pi.sub_apply, incidence_apply, Set.mem_singleton_iff] at conserved
  grind

/-- Hence its expected gain is an average of solutions. -/
theorem walk_mem (hy : y ∈ D.flows start) (q : Q) (alive : q = D.final ∨ 0 < D.outflow y q) :
    D.walk y q ∈ convexHull ℝ (D.solutions q) := by
  induction q using (measure D.rank).wf.induction with | _ q ih
  obtain rfl | pos := alive
  · exact (D.walk_final y).symm ▸ subset_convexHull ℝ _ D.zero_mem
  rw [walk_eq, ← sum_filter_of_ne (p := (y · ≠ 0)) fun a _ ne eq => ne (by simp [eq])]
  refine (convex_convexHull ℝ _).sum_mem (fun a _ => div_nonneg (hy.1 a) pos.le) ?_ fun a ha => ?_
  · rw [← sum_div, sum_filter_ne_zero]
    exact div_self pos.ne'
  obtain ⟨rfl, used⟩ : D.source a = q ∧ y a ≠ 0 := by simpa using ha
  have receives : 0 < D.inflow y (D.target a) := sum_pos' (fun b _ => hy.1 b) ⟨a, by simp, (hy.1 a).lt_of_ne' used⟩
  refine convexHull_mono (Set.image_subset_iff.2 (D.add_mem a)) ?_
  exact (convexHull_vadd (D.gain a) _).superset ⟨_, ih _ (D.rank_lt a) (final_or_outflow_pos hy (.inr receives)), rfl⟩

/-- Its expected gain from the start is the total gain of the flow. -/
theorem walk_start [Fintype Q] (hy : y ∈ D.flows start) : D.walk y start = ∑ a, y a • D.gain a := by
  have leaving (q) :
      D.outflow y q • D.walk y q = ∑ a with D.source a = q, y a • (D.gain a + D.walk y (D.target a)) := by
    rw [walk_eq, smul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [smul_smul, outflow, mul_div_cancel_of_imp' fun h => (sum_eq_zero_iff_of_nonneg fun b _ => hy.1 b).1 h a ha]
  have entering (q) : D.inflow y q • D.walk y q = ∑ a with D.target a = q, y a • D.walk y (D.target a) := by
    rw [inflow, sum_smul]
    exact sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2]
  calc D.walk y start = ∑ q, (D.outflow y - D.inflow y) q • D.walk y q := by
        rw [show D.outflow y - D.inflow y = _ from hy.2]
        simp [incidence_apply, sub_smul, walk_final]
    _ = ∑ a, y a • D.gain a := by
        simp only [Pi.sub_apply, sub_smul, leaving, entering, sum_sub_distrib]
        rw [sum_fiberwise univ D.source, sum_fiberwise univ D.target]
        simp [sum_add_distrib]

variable (D) in
/-- **A dynamic program is a formulation**, whose size is the number of transitions. -/
theorem hasLinearFormulation [Fintype Q] (start : Q) (size : Fintype.card A ≤ r) :
    HasLinearFormulation (convexHull ℝ (D.solutions start)) r := by
  let net := LinearMap.pi fun q => total {a | D.source a = q} - total {a | D.target a = q}
  have net_eq (y) : net y = D.outflow y - D.inflow y := funext fun q => by simp [net, outflow, inflow]
  have flows : HasLinearFormulation (D.flows start) r := by
    simpa only [flows, net_eq] using (hasLinearFormulation_nonneg size).slice net _
  have gains := flows.image (Fintype.linearCombination ℝ D.gain)
  convert gains
  refine (convexHull_min (fun x hx => D.exists_flow start hx) gains.convex).antisymm ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [← walk_start hy]
  exact walk_mem hy start (final_or_outflow_pos hy (.inl rfl))

end DynamicProgram

end MatchingSDP
