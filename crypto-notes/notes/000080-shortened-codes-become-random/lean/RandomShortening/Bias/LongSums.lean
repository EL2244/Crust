import RandomShortening.Bias.Relations

/-!
# Spanning and long sums (Lemmas 5.2 and 5.4)

Beyond flatness, the proof uses two consequences of small bias. Slightly more rows than the dimension span everything.
And a long sum of the rows of a run almost never hits a given vector, even one of very many, which is what lets a run act
as a hash function and its kernel remember its rows.
-/

noncomputable section

namespace RandomShortening

open Bias Module Submodule

variable {F V ι : Type} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V] [Fintype ι]
variable {p : Params F} {ν : Law V}

/-- Slightly more rows than the codimension of `U` span everything modulo `U`. -/
theorem SmallBias.pr_not_span_le (h : SmallBias F p.β ν) (U : Submodule F V)
    (enough : codim U + 3 * p.g ≤ Fintype.card ι) (few : Fintype.card ι ≤ 2 * 2 ^ p.κ) :
    (ν.iid ι).pr (fun u => U ⊔ rowSpan F u ≠ ⊤) ≤ 2 * p.β := by
  have := Fintype.ofFinite F
  obtain ⟨ψ, onto, ker⟩ := exists_coordinates_mod U
  refine le_trans ?_ (pr_common_zero_le (h.map onto) enough few)
  rw [Law.iid, Law.iid, Law.pi_map _ fun _ => ψ, Law.pr_map]
  refine Law.pr_mono _ fun u proper => ?_
  obtain ⟨x, hx⟩ : ∃ x, x ∉ U ⊔ rowSpan F u := by simpa [eq_top_iff'] using proper
  have missed : ψ x ∉ (rowSpan F u).map ψ := by
    rintro ⟨y, hy, same⟩
    exact hx (mem_sup.2 ⟨x - y, (ker _).1 (by rw [map_sub, same, sub_self]), y, hy, sub_add_cancel x y⟩)
  obtain ⟨c, perp, one⟩ := exists_mem_perp_dotProduct_eq_one missed
  exact ⟨c, by rintro rfl; simp at one, fun i => mem_perp'.1 perp _ (mem_map_of_mem (subset_span ⟨i, rfl⟩))⟩

/-- **Lemma 5.4.** A combination of `w` or more of the rows falls into a given small subspace hardly more often than it
would for uniform vectors. -/
theorem SmallBias.pr_long_sum_le [DecidableEq F] (h : SmallBias F p.β ν) {K w : ℕ} (dim : finrank F V = K)
    (large : 100 * p.g ≤ K) (small : K ≤ 2 ^ p.κ) (few : Fintype.card ι ≤ K)
    (Y : Submodule F V) (hY : 100 * finrank F Y ≤ K) :
    (ν.iid ι).pr (fun u => ∃ s : ι → F, w ≤ hammingNorm s ∧ ∑ i, s i • u i ∈ Y) ≤
      (Nat.card F : ℝ) ^ (Fintype.card ι + finrank F Y) / (Nat.card F : ℝ) ^ K + (Nat.card F : ℝ)⁻¹ ^ (K / 4) +
        2⁻¹ ^ (p.g / 4 * w) := by
  have := Fintype.ofFinite F
  have q_pos : (0 : ℝ) < Nat.card F := two_pos.trans_le (two_le_card F)
  rcases w.eq_zero_or_pos with rfl | hw
  · rw [mul_zero, pow_zero]
    generalize (Nat.card F : ℝ) = q at q_pos
    exact (Law.pr_le_one ..).trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨ψ, onto, ker⟩ := exists_coordinates_mod Y
  have total := (finrank_add_codim Y).trans dim
  have main : (Nat.card F : ℝ) ^ (Fintype.card ι + finrank F Y) / (Nat.card F : ℝ) ^ K =
      (Nat.card F : ℝ) ^ Fintype.card ι / (Nat.card F : ℝ) ^ codim Y := by
    rw [← total, add_comm, pow_add, pow_add, mul_div_mul_left _ _ (pow_pos q_pos _).ne']
  rw [main]
  refine le_trans ?_ (pr_long_relation_le (h.map onto) large small few (by omega) hw)
  rw [Law.iid, Law.iid, Law.pi_map _ fun _ => ψ, Law.pr_map]
  exact Law.pr_mono _ fun u ⟨s, long, mem⟩ => ⟨s, long, by simpa only [map_sum, map_smul] using (ker _).2 mem⟩

end RandomShortening
