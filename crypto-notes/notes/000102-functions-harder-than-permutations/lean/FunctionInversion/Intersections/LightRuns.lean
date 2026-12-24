import FunctionInversion.Intersections.Configurations

/-!
# A light run rarely meets anything

A run that is stopped before its first heavy point has little chance of meeting a small set, as long as its challenge is
uniform and independent of that set. This is Equation (7.1). It stays true if the set is read adaptively, and if the
challenge is the value at an unread point.
-/

noncomputable section
namespace FunctionInversion
open Finset

variable [Parameters] [Setting] (ρ : Assignment U Y)

/-- The paper's `r_y(g)`: the run of `y`, stopped just before its first heavy point. -/
def lightRun (y : Y) : (U → Y) → Finset U := (lightTree ρ y).first L

theorem lightRun_adaptive (y : Y) : Adaptive (lightRun ρ y) := Tree.adaptive _ L
theorem card_lightRun (y : Y) (g : U → Y) : #(lightRun ρ y g) ≤ L := Tree.card_first _ L g

theorem pr_mem_lightRun (z : U) : 𝐄 y : Y, Pr[g : U → Y | z ∈ lightRun ρ y g] ≤ 1 / (L : ℝ) ^ 5 := by
  by_cases hz : z ∈ heavy ρ
  · have never (y : Y) (g : U → Y) : z ∉ lightRun ρ y g := fun h =>
      Tree.not_bad_stopBefore (bad := (Meets · (heavy ρ))) _ (by simp) L g (not_disjoint_iff.2 ⟨z, h, hz⟩)
    simp only [never, Law.pr_false, Law.ex_const]
    positivity
  · exact (Law.ex_mono _ fun y => Law.pr_mono _ fun g h => lightTree_subset ρ y L g h).trans
      (not_lt.1 (mt (mem_heavy ρ).2 hz))

/-- **Equation (7.1).** Whatever the values on `V` are, the light run of a uniform challenge rarely meets `V`. -/
theorem pr_lightRun_meets (V : Finset U) (f : U → Y) {c : ℕ} (small : #V ≤ c) :
    𝐄 g : U → Y, Pr[y : Y | Meets (lightRun ρ y (V.piecewise f g)) V] ≤ c / (L : ℝ) ^ 5 :=
  calc 𝐄 g : U → Y, Pr[y : Y | Meets (lightRun ρ y (V.piecewise f g)) V]
      = 𝐄 y : Y, Pr[g : U → Y | Meets (lightRun ρ y (V.piecewise f g)) V] := by simp only [← ex_ind]; rw [Law.ex_comm]
    _ = 𝐄 y : Y, Pr[g : U → Y | ∃ z ∈ V, z ∈ lightRun ρ y g] := Law.ex_congr _ fun y => Law.pr_congr _ fun g =>
      ((lightRun_adaptive ρ y).meets_iff fun _ => piecewise_eq_of_notMem _ _ _).trans
        (meets_comm.trans not_disjoint_iff)
    _ ≤ ∑ z ∈ V, 𝐄 y : Y, Pr[g : U → Y | z ∈ lightRun ρ y g] := by
      rw [← Law.ex_sum]; exact Law.ex_mono _ fun y => Law.pr_exists_mem_le _ _ _
    _ ≤ c * (1 / (L : ℝ) ^ 5) :=
      sum_le_mul (Nat.cast_le.2 small) (by positivity) fun z _ => pr_mem_lightRun ρ z
    _ = c / (L : ℝ) ^ 5 := mul_one_div _ _

variable {S : (U → Y) → Finset U} {c : ℕ}

/-- The set may be read adaptively from the same function. -/
theorem pr_lightRun_meets_adaptive (hS : Adaptive S) (small : ∀ g, #(S g) ≤ c) :
    𝐄 g : U → Y, Pr[y : Y | Meets (lightRun ρ y g) (S g)] ≤ c / (L : ℝ) ^ 5 := by
  rw [← hS.ex_piecewise]
  simp only [hS.on_piecewise (Subset.refl _)]
  exact Law.ex_le_const _ fun f => pr_lightRun_meets ρ (S f) f (small f)

/-- The challenge may be the value at a point `x` outside the set: whether a run meets the set or `x` does not depend on
the value at `x`. -/
theorem pr_lightRun_of_value_meets {V : Finset U} {x : U} (fresh : x ∉ V) (f : U → Y) (small : #V < c) :
    Pr[g : U → Y | Meets (lightRun ρ (V.piecewise f g x) (V.piecewise f g)) V] ≤ c / (L : ℝ) ^ 5 := by
  refine le_trans ?_ (pr_lightRun_meets ρ (insert x V) f ((card_insert_le x V).trans small))
  rw [← ex_ind, ← ex_update x]
  refine Law.ex_mono _ fun g => Law.pr_mono _ fun y meets => ?_
  rw [piecewise_eq_of_notMem _ _ _ fresh, Function.update_self] at meets
  refine ((lightRun_adaptive ρ y).meets_iff fun z hz => ?_).1 (meets.mono (Subset.refl _) (subset_insert x V))
  rw [piecewise_eq_of_notMem _ _ _ hz, piecewise_eq_of_notMem _ _ _ (mt mem_insert_of_mem hz),
    Function.update_of_ne fun same => hz (mem_insert.2 (.inl same))]

/-- **The run for an unread point rarely meets the points that have been read**, even if the point is chosen in the
light of their values. -/
theorem pr_lightRun_of_unread_meets (hS : Adaptive S) (small : ∀ g, #(S g) < c) {next : (U → Y) → Option U}
    (chosen : DeterminedBy S next) :
    Pr[g : U → Y | ∃ x, next g = some x ∧ x ∉ S g ∧ Meets (lightRun ρ (g x) g) (S g)] ≤ c / (L : ℝ) ^ 5 := by
  rw [← ex_ind, ← hS.ex_piecewise]
  simp only [hS.on_piecewise (Subset.refl _), chosen.on_piecewise (Subset.refl _), ex_ind]
  refine Law.ex_le_const _ fun f => ?_
  by_cases unread : ∃ x, next f = some x ∧ x ∉ S f
  · obtain ⟨x, hx, fresh⟩ := unread
    simpa only [hx, Option.some.injEq, exists_eq_left', fresh, not_false_eq_true, true_and] using
      pr_lightRun_of_value_meets ρ fresh f (small f)
  · rw [Law.pr_eq_zero _ fun g ⟨x, hx, fresh, _⟩ => unread ⟨x, hx, fresh⟩]
    positivity

end FunctionInversion
