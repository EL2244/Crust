import Tanner.Distance.Volume

/-!
# The distance of an expander code

This is the argument of Sipser and Spielman. The support of a codeword contains a fraction `δ` of the edges at each
vertex that it touches. So these vertices induce a dense subgraph, and in an expander there must be many of them.
-/

namespace Tanner.Hypergraph
open Finset LinearCode

variable {F Ω : Type} [Field F] [Fintype F] [Fintype Ω] {H : Hypergraph F 2 Ω} {d : ℕ}

/-- Each vertex that the support touches has at least `q - d` steps that lead into the support. -/
theorem volume_touched_le [DecidableEq F] (hH : H.IsAdditive) {f : Ω → F} (hf : f ∈ H.code fun _ => d) :
    (H.volume {v | ∃ ω ∈ v.2, f ω ≠ 0} * (Fintype.card F - d) : ℝ) ≤ Fintype.card F * (2 * hammingNorm f) := by
  classical
  have weight : (2 * hammingNorm f : ℝ) = ∑ _ : Fin 2, ∑ ω, if f ω ≠ 0 then 1 else 0 := by
    rw [Fin.sum_univ_two, sum_boole, hammingNorm, two_mul]
  rw [← sum_ite_vertex_mem, weight, ← hH.sum_lines]
  refine sum_le_sum fun i _ => sum_le_sum fun ω _ => ?_
  rw [sum_boole]
  split_ifs with touched
  · obtain ⟨_, ⟨t, rfl⟩, ne⟩ := touched
    have := distanceAtLeast_reedSolomon Function.injective_id (d + 1) _ (mem_code.1 hf i ω) fun h => ne (congrFun h t)
    rw [hammingNorm, Nat.cast_succ] at this
    linarith
  · exact Nat.cast_nonneg _

/-- Local distance `δ = 1 - d / q` gives distance `δ (δ - μ / q)`. -/
theorem ExpandsByVolume.distance {μ : ℝ} (expands : H.ExpandsByVolume μ) (hH : H.IsAdditive)
    (hd : d ≤ Fintype.card F) :
    RelDistanceAtLeast (H.code fun _ => d)
      ((1 - d / Fintype.card F) * (1 - d / Fintype.card F - μ / Fintype.card F)) := fun f hf ne => by
  classical
  obtain ⟨ω₀, ne⟩ := Function.ne_iff.1 ne
  have dense := volume_touched_le hH hf
  set S : Set (Fin 2 × Set Ω) := {v | ∃ ω ∈ v.2, f ω ≠ 0}
  set δ : ℝ := 1 - d / Fintype.card F with hδ
  have touches (ω : Ω) (h : f ω ≠ 0) : ω ∈ H.edgesWithin S := fun i => ⟨ω, ⟨0, hH.zero i ω⟩, h⟩
  have q0 : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
  have Ω0 : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨ω₀⟩)
  have S0 : (0 : ℝ) < H.volume S := Nat.cast_pos.2 (volume_pos (touches ω₀ ne 0))
  have δ0 : 0 ≤ δ := sub_nonneg.2 ((div_le_one q0).2 (Nat.cast_le.2 hd))
  have lower : H.volume S * δ ≤ 2 * hammingNorm f :=
    le_of_mul_le_mul_left (le_trans (le_of_eq (by rw [hδ]; field_simp)) dense) q0
  have upper : (hammingNorm f : ℝ) ≤ (H.edgesWithin S).ncard := by
    rw [hammingNorm, ← ncard_setOf]
    exact Nat.cast_le.2 (Set.ncard_le_ncard touches (Set.toFinite _))
  have sparse := expands S
  rw [Nat.card_eq_fintype_card] at sparse
  have large : δ - μ / Fintype.card F ≤ H.volume S / (2 * Fintype.card Ω) :=
    sub_le_iff_le_add.2 (le_of_mul_le_mul_left (by linarith) S0)
  have := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).1 large) δ0
  linarith

end Tanner.Hypergraph
