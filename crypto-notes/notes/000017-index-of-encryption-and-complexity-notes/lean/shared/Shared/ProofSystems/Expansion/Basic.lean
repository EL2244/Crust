import Shared.ProofSystems.Expansion
/-!
# Variables, boundary variables and the two kinds of expansion

A variable that is not on the boundary occurs in two clauses. So a `k`-CNF whose sets of `s` clauses contain `c s` variables
has `(2c - k) s` boundary variables in each of these sets.
-/
namespace ProofSystems
open Finset
variable {V : Type} [DecidableEq V] {Φ R : CNF V} {v : V} {k : ℕ} {r r' c c' : ℝ}

theorem Clause.mem_vars {C : Clause V} : v ∈ C.vars ↔ ∃ b, (v, b) ∈ C := by
  simp only [Clause.vars, List.mem_toFinset, List.mem_map]
  exact ⟨fun ⟨l, hl, e⟩ => ⟨l.2, e ▸ hl⟩, fun ⟨b, h⟩ => ⟨_, h, rfl⟩⟩

theorem Clause.card_vars_le (C : Clause V) : C.vars.card ≤ C.length :=
  (List.toFinset_card_le _).trans (by simp)

theorem CNF.mem_vars : v ∈ Φ.vars ↔ ∃ C ∈ Φ, v ∈ C.vars := by simp [CNF.vars]

theorem CNF.mem_boundary : v ∈ Φ.boundary ↔ Φ.countP (fun C => v ∈ C.vars) = 1 := by
  rw [CNF.boundary, mem_filter, and_iff_right_iff_imp, CNF.mem_vars]
  intro h
  obtain ⟨C, hC, hv⟩ := List.countP_pos_iff.1 (Nat.one_pos.trans_eq h.symm)
  exact ⟨C, hC, of_decide_eq_true hv⟩

theorem CNF.boundary_subset_vars (Φ : CNF V) : Φ.boundary ⊆ Φ.vars := filter_subset _ _

theorem CNF.Expands.mono (h : Φ.Expands r c) (hr : r' ≤ r) (hc : c' ≤ c) : Φ.Expands r' c' := fun R hR hs =>
  (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans (h R hR (hs.trans hr))

theorem CNF.BoundaryExpands.mono (h : Φ.BoundaryExpands r c) (hr : r' ≤ r) (hc : c' ≤ c) : Φ.BoundaryExpands r' c' :=
  fun R hR hs => (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans (h R hR (hs.trans hr))

theorem CNF.BoundaryExpands.expands (h : Φ.BoundaryExpands r c) : Φ.Expands r c := fun R hR hs =>
  (h R hR hs).trans (Nat.cast_le.2 (card_le_card R.boundary_subset_vars))

/-- Each clause accounts for at most `k` occurrences of variables. -/
theorem CNF.sum_occurrences_le (hk : Φ.WidthAtMost k) (T : Finset V) :
    ∑ v ∈ T, Φ.countP (fun C => v ∈ C.vars) ≤ k * Φ.length := by
  induction Φ with
  | nil => simp
  | cons C Φ ih =>
    have rest := ih fun D hD => hk D (List.mem_cons_of_mem _ hD)
    have first : (T.filter (· ∈ C.vars)).card ≤ k :=
      (card_le_card fun v hv => (mem_filter.1 hv).2).trans (C.card_vars_le.trans (hk C List.mem_cons_self))
    rw [card_filter] at first
    simp only [List.countP_cons, sum_add_distrib, decide_eq_true_eq, List.length_cons, Nat.mul_succ]
    exact Nat.add_le_add rest first

theorem CNF.two_mul_card_vars_le (hk : Φ.WidthAtMost k) : 2 * Φ.vars.card ≤ Φ.boundary.card + k * Φ.length := by
  refine le_trans ?_ (Nat.add_le_add_left (CNF.sum_occurrences_le hk Φ.vars) _)
  rw [CNF.boundary, card_filter, ← sum_add_distrib, Nat.mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun v hv => ?_
  have : 0 < Φ.countP (fun C => v ∈ C.vars) := List.countP_pos_iff.2 (by simpa using CNF.mem_vars.1 hv)
  split <;> omega

/-- Expansion by more than half the width gives boundary expansion. -/
theorem CNF.Expands.boundaryExpands (h : Φ.Expands r c) (hk : Φ.WidthAtMost k) : Φ.BoundaryExpands r (2 * c - k) := by
  intro R hR hs
  have count : 2 * (R.vars.card : ℝ) ≤ R.boundary.card + k * R.length := by
    exact_mod_cast CNF.two_mul_card_vars_le (Φ := R) fun C hC => hk C (hR.subset hC)
  linarith [h R hR hs]

end ProofSystems
