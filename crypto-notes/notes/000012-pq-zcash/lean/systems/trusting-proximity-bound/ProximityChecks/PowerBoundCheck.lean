import ProximityChecks.MathlibPowerBound
import PowerBound
open Polynomial Finset
open scoped Classical
theorem mathlib_power_bound : PowerBoundStatement := by
  intro B K _ _ _ _ Dom k r w A hw hA hA' Xb li hX U₀ U
  have : Fintype K := Fintype.ofFinite K
  have h := TowerLevels.plain_power_bound Dom hw hA hA' Xb li (fun j => natDegree_le_of_degree_le (hX j)) U₀ U
  have hQ : (0 : ℚ) < Nat.card K := by exact_mod_cast Nat.card_pos
  have hc : (0 : ℚ) < (A - r - 1).choose (k + r) := by exact_mod_cast Nat.choose_pos (by omega)
  rw [div_le_div_iff₀ (by positivity) hc]
  have e : ((w : ℚ) / Nat.card K) ^ (r + 1) * (Dom.card.choose (k + 2 * r + 1) : ℚ) * ((Nat.card K : ℚ) ^ 2) ^ (r + 1)
      = ((w * Fintype.card K) ^ (r + 1) * (#Dom).choose (k + 2 * r + 1) : ℕ) := by
    push_cast
    rw [mul_right_comm, ← mul_pow, ← Nat.card_eq_fintype_card]
    congr 2
    field_simp
  rw [e, Nat.sub_sub]
  norm_cast
  refine le_trans (Nat.mul_le_mul_right _ ?_) h
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun χ hχ => ?_) (Set.toFinite _)
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hχ ⊢
  by_contra hn
  refine hχ fun g hg S hS hc he => ?_
  have : ∃ D : B[X], D ≠ 0 ∧ D.natDegree ≤ r ∧ ∀ i, ∃ P : B[X], P.degree < (k + r : ℕ) ∧
      ∀ x ∈ S, D.eval x * U i x = P.eval x := by
    by_contra q
    exact hn ⟨g, hg, S, hS, hc, fun x hx => by simpa [eval_finsetSum] using he x hx, q⟩
  obtain ⟨D, d0, d1, d2⟩ := this
  choose P p1 p2 using d2
  refine ⟨D, P, ⟨d0, degree_le_of_natDegree_le d1, fun i => ⟨p1 i, p2 i⟩⟩, fun D' P' ⟨_, e1, e2⟩ i => ?_⟩
  refine eq_of_degree_sub_lt_of_eval_finset_eq S ?_ fun x hx => ?_
  · refine PolyMultLevels.deg_lt_mono (PolyMultLevels.deg_sub_lt (PolyMultLevels.deg_mul_lt (n := k + r) d1 (e2 i).1 le_rfl)
      (PolyMultLevels.deg_mul_lt (n := k + r) (natDegree_le_of_degree_le e1) (p1 i) le_rfl)) (by omega)
  · rw [eval_mul, eval_mul, ← p2 i x hx, ← (e2 i).2 x hx]; ring
#print axioms mathlib_power_bound
