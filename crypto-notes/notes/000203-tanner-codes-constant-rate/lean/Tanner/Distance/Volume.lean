import Tanner.Hypergraph

/-!
# Counting vertices by their edges

The *volume* of a set of vertices is the sum of their degrees. In a regular graph it is `q` times the size of the set.
Stated in terms of volumes, expansion also makes sense for the graphs that are not regular, such as the projective line.
-/

noncomputable section

namespace Tanner.Hypergraph
open Finset

variable {F Ω : Type} {s : ℕ}

/-- The sum of the degrees of the vertices in `S`. -/
def volume (H : Hypergraph F s Ω) (S : Set (Fin s × Set Ω)) : ℕ := ∑ i, {ω | H.vertex i ω ∈ S}.ncard

/-- The inequality of `Expands`, with volumes in place of sizes. The total volume is `2 |Ω|`. -/
def ExpandsByVolume [Fintype F] (H : Hypergraph F 2 Ω) (μ : ℝ) : Prop :=
  ∀ S, (2 * (H.edgesWithin S).ncard : ℝ) ≤ H.volume S * (H.volume S / (2 * Nat.card Ω) + μ / Fintype.card F)

variable {H : Hypergraph F s Ω} {S : Set (Fin s × Set Ω)}

theorem vertex_mem_vertices (i : Fin s) (ω : Ω) : H.vertex i ω ∈ H.vertices := ⟨i, ω, rfl⟩

theorem finite_vertices [Finite Ω] (H : Hypergraph F s Ω) : H.vertices.Finite :=
  (Set.finite_range fun x : Fin s × Ω => H.vertex x.1 x.2).subset fun _ ⟨i, ω, h⟩ => ⟨(i, ω), h⟩

variable [Fintype Ω]

theorem ncard_setOf (p : Ω → Prop) [DecidablePred p] : {ω | p ω}.ncard = #{ω | p ω} := by
  rw [← Set.ncard_coe_finset]
  exact congrArg _ (by simp)

theorem volume_vertices : H.volume H.vertices = s * Fintype.card Ω := by simp [volume, vertex_mem_vertices]

theorem volume_pos {i : Fin s} {ω : Ω} (h : H.vertex i ω ∈ S) : 0 < H.volume S :=
  sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, mem_univ i, (Set.ncard_pos (Set.toFinite _)).2 ⟨ω, h⟩⟩

theorem sum_ite_vertex_mem [DecidablePred (· ∈ S)] (c : ℝ) :
    ∑ i, ∑ ω, (if H.vertex i ω ∈ S then c else 0) = H.volume S * c := by
  simp only [← sum_filter, sum_const, nsmul_eq_mul, volume, ncard_setOf, Nat.cast_sum, sum_mul]

variable [Field F] [Fintype F]

/-- Summing over the line through every edge counts each edge `q` times. -/
theorem IsAdditive.sum_lines (hH : H.IsAdditive) (f : Fin s → Ω → ℝ) :
    ∑ i, ∑ ω, ∑ t, f i (H.line i ω t) = Fintype.card F * ∑ i, ∑ ω, f i ω := by
  have permutes (i : Fin s) (t : F) : ∑ ω, f i (H.line i ω t) = ∑ ω, f i ω :=
    Equiv.sum_comp ⟨(H.line i · t), (H.line i · (-t)), (hH.line_neg i · t),
      fun ω => by simpa using hH.line_neg i ω (-t)⟩ (f i)
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by rw [sum_comm]; simp [permutes]

theorem volume_eq (hH : H.IsAdditive) (regular : H.IsRegular) (hS : S ⊆ H.vertices) :
    H.volume S = Fintype.card F * S.ncard := by
  classical
  obtain ⟨T, rfl⟩ := (H.finite_vertices.subset hS).exists_finset_coe
  have degree : ∀ v ∈ T, #{x : Fin s × Ω | H.vertex x.1 x.2 = v} = Fintype.card F := fun v hv => by
    obtain ⟨i, ω, rfl⟩ := hS hv
    refine (card_bij (fun t _ => (i, H.line i ω t)) (fun t _ => by simp [hH.vertex_line])
      (fun _ _ _ _ h => regular i ω (congrArg Prod.snd h)) fun ⟨j, ω'⟩ h => ?_).symm
    obtain ⟨rfl, t, rfl⟩ : i = j ∧ ∃ t, H.line i ω t = ω' := hH.vertex_eq_iff.1 (mem_filter.1 h).2.symm
    exact ⟨t, mem_univ t, rfl⟩
  calc H.volume T = #{x : Fin s × Ω | H.vertex x.1 x.2 ∈ T} := by
        simp only [volume, mem_coe, ncard_setOf, card_filter, Fintype.sum_prod_type]
    _ = _ := by rw [← sum_card_fiberwise_eq_card_filter, sum_congr rfl degree]; simp [mul_comm]

/-- For a regular graph the two forms of expansion agree. -/
theorem expands_iff {H : Hypergraph F 2 Ω} (hH : H.IsAdditive) (regular : H.IsRegular) {μ : ℝ} :
    H.Expands μ ↔ H.ExpandsByVolume μ := by
  have q0 : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have total : (2 * Nat.card Ω : ℝ) = Fintype.card F * H.vertices.ncard := by
    rw [← Nat.cast_mul, ← volume_eq hH regular Set.Subset.rfl, volume_vertices]
    simp
  have same {S} (hS : S ⊆ H.vertices) (ne : S.Nonempty) (x : ℝ) :
      x / S.ncard ≤ S.ncard / H.vertices.ncard * Fintype.card F + μ ↔
        x ≤ H.volume S * (H.volume S / (2 * Nat.card Ω) + μ / Fintype.card F) := by
    rw [div_le_iff₀ (Nat.cast_pos.2 ((Set.ncard_pos (H.finite_vertices.subset hS)).2 ne)), volume_eq hH regular hS,
      total, Nat.cast_mul, mul_div_mul_left _ _ q0]
    generalize (S.ncard / H.vertices.ncard : ℝ) = γ
    exact Eq.to_iff (congrArg _ (by field_simp))
  refine ⟨fun h S => ?_, fun h S hS ne => (same hS ne _).2 (h S)⟩
  rcases (S ∩ H.vertices).eq_empty_or_nonempty with empty | ne
  · have outside (i ω) : H.vertex i ω ∉ S := fun mem => Set.eq_empty_iff_forall_notMem.1 empty _ ⟨mem, i, ω, rfl⟩
    simp [volume, edgesWithin, outside]
  · simpa only [volume, edgesWithin, Set.mem_inter_iff, vertex_mem_vertices, and_true] using
      (same Set.inter_subset_right ne _).1 (h _ Set.inter_subset_right ne)

end Tanner.Hypergraph
