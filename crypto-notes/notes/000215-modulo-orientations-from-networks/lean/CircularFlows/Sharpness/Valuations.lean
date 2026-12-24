import CircularFlows.Graphs.Boundary

/-! # A lower bound on the circular flow number

Direct every edge along a circular `r`-flow. The edges that leave a set then outnumber those that enter it by a factor of at
most `r - 1`. -/

namespace CircularFlows
open CircularFlows Finset

variable {V E : Type}

/-- Of `2 s` nonzero multiples of `m`, some `s` have the same sign, and so add up to at least `s m` in absolute value. -/
theorem exists_half_large [Fintype V] {s : ℕ} (card : Fintype.card V = 2 * s) {m : ℤ} {y : V → ℤ}
    (nonzero : ∀ v, y v ≠ 0) (dvd : ∀ v, m ∣ y v) : ∃ S : Finset V, #S = s ∧ s * m ≤ |∑ v ∈ S, y v| := by
  wlog many : s ≤ #{v | 0 < y v} generalizing y with positive
  · have split : _ = 2 * s := (card_filter_add_card_filter_not (s := univ) (0 < y ·)).trans card
    have : #{v | ¬0 < y v} = #{v | 0 < -y v} := congrArg _ (filter_congr fun v _ => by have := nonzero v; omega)
    simpa using positive (y := fun v => -y v) (by simpa) (by simpa) (by omega)
  obtain ⟨S, sub, rfl⟩ := exists_subset_card_eq many
  refine ⟨S, rfl, le_trans ?_ (le_abs_self _)⟩
  simpa using sum_le_sum fun v hv => Int.le_of_dvd (mem_filter.1 (sub hv)).2 (dvd v)

namespace Multigraph
variable [Fintype E] {G : Multigraph V E} {r : ℝ}

variable (G) in
/-- Out-degree minus in-degree has the parity of the degree. -/
theorem boundary_parity {σ : E → ℤ} (unit : ∀ e, σ e = 1 ∨ σ e = -1) (v : V) : 2 ∣ G.boundary σ v - #(G.cut {v}) := by
  classical
  rw [G.boundary_eq, G.card_cut, Nat.cast_sum, ← sum_sub_distrib]
  exact dvd_sum fun e _ => by have := unit e; grind

/-- If all degrees are odd, a circular `r`-flow gives odd numbers β, the out-degrees minus the in-degrees, with
r |β(S)| ≤ (r - 2) d(S) for every set `S`. -/
theorem HasCircularFlow.exists_valuation (h : G.HasCircularFlow r) (odd : ∀ v, Odd #(G.cut {v})) :
    ∃ β : V → ℤ, (∀ v, Odd (β v)) ∧ ∀ S : Finset V, r * |∑ v ∈ S, (β v : ℝ)| ≤ #(G.cut S) * (r - 2) := by
  obtain ⟨two, f, flow, bounds⟩ := h
  -- Each value of the flow is within (r - 2) / 2 of ± r / 2.
  have sign (e) : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ |r * σ - 2 * f e| ≤ r - 2 := by
    obtain ⟨lower, upper⟩ := bounds e
    obtain eq | eq := abs_choice (f e)
    · exact ⟨1, .inl rfl, abs_le.2 (by constructor <;> push_cast <;> linarith)⟩
    · exact ⟨-1, .inr rfl, abs_le.2 (by constructor <;> push_cast <;> linarith)⟩
  choose σ unit near using sign
  refine ⟨G.boundary σ, fun v => ?_, fun S => ?_⟩
  · exact (Int.even_sub'.1 (even_iff_two_dvd.2 (G.boundary_parity unit v))).2 (odd v).natCast
  have outward := G.sum_boundary_le near S
  have inward := G.sum_boundary_le (fun e => (abs_sub_comm _ _).trans_le (near e)) S
  simp only [boundary_sub, boundary_const_mul, boundary_intCast, flow _, mul_zero, sub_zero, zero_sub, sum_neg_distrib,
    ← mul_sum, sum_const, nsmul_eq_mul] at outward inward
  obtain eq | eq := abs_choice (∑ v ∈ S, ((G.boundary σ v : ℤ) : ℝ)) <;> rw [eq] <;> linarith

end Multigraph
end CircularFlows
