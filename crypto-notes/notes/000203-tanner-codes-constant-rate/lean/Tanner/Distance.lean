import Tanner.Statements
import Tanner.Series
import Tanner.Distance.AllOrders
import Tanner.Distance.ExpanderCodes

/-!
# Expansion and distance (Section 4)

The proof is modelled on Stepanov's method. A component of the cover with `n` edges over each point has about `n D²`
Taylor expansions of excess `D` (`ManyExpansions.lean`). If `k` vertices induce a subgraph whose average degree exceeds
the slope by `ν`, then about `k D² / 2 ν` linear conditions force an expansion to be zero (`OneMoreOrder.lean` and
`AllOrders.lean`). So `ν ≤ k / 2 n`, which is `q` times the fraction of the vertices that lie in the set.
-/

namespace Tanner
open Hypergraph

variable {F Ω : Type} [Field F]

theorem le_of_forall_mul_sq_le {A B c : ℝ} (hB : 0 ≤ B) (h : ∀ D : ℕ, A * D ^ 2 ≤ B * (D + c) ^ 2) : A ≤ B := by
  by_contra! lt
  obtain ⟨D, large⟩ := exists_nat_gt (max 1 (B * (2 * c + c ^ 2) / (A - B)))
  rw [max_lt_iff, div_lt_iff₀ (sub_pos.2 lt)] at large
  nlinarith [h D, mul_lt_mul_of_pos_right large.2 (one_pos.trans large.1),
    mul_le_mul_of_nonneg_left large.1.le (mul_nonneg hB (sq_nonneg c))]

theorem Hypergraph.connected_grid : (grid F 2).Connected := fun a a' =>
  .tail (.single ⟨0, a' 0 - a 0, rfl⟩) ⟨1, a' 1 - a 1, funext fun i => by fin_cases i <;> simp [grid]⟩

/-- The counters tell the edges of a vertex apart. -/
theorem Hypergraph.RespectsSteps.isRegular {s : ℕ} {H : Hypergraph F s Ω} {a : Ω → Fin s → F}
    (ha : RespectsSteps H (grid F s) a) : H.IsRegular := fun i ω t t' h => by
  simpa [ha i ω, grid] using congrArg (a · i) h

variable [Fintype F]

/-- **Taylor expansions force expansion.** A connected graph with counters, on which every function has a Taylor
expansion with both slopes equal to `μ`, expands with the same `μ`. -/
theorem expands_of_hasTaylor [Fintype Ω] {H : Hypergraph F 2 Ω} (hH : H.IsAdditive) (connected : H.Connected)
    {a : Ω → Fin 2 → F} (ha : RespectsSteps H (grid F 2) a) {b : Fin 2 → Fin 2 → ℕ} {μ : ℕ} (hb : ∀ i, b i i.rev = μ)
    (taylor : ∀ φ, HasTaylor H b φ) : H.Expands μ := fun S hS ne => by
  have q0 : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
  have S0 : (0 : ℝ) < S.ncard := Nat.cast_pos.2 ((Set.ncard_pos (H.finite_vertices.subset hS)).2 ne)
  have V0 : (0 : ℝ) < H.vertices.ncard := Nat.cast_pos.2 ((Set.ncard_pos H.finite_vertices).2 (ne.mono hS))
  obtain ⟨ν, degree⟩ : ∃ ν : ℝ, 2 * (H.edgesWithin S).ncard / S.ncard = μ + ν := ⟨_, (add_sub_cancel ..).symm⟩
  rw [degree, add_comm, add_le_add_iff_right]
  rcases le_or_gt ν 0 with sparse | hν
  · exact sparse.trans (by positivity)
  obtain ⟨D₀, many⟩ := exists_many_expansions ha taylor
  have edges : Fintype.card Ω = {ω | a ω = 0}.ncard * Fintype.card F ^ 2 := by
    simpa using ha.ncard_preimage hH connected_grid 0 Set.univ
  generalize {ω | a ω = 0}.ncard = n at many edges
  -- There are q² n edges, and so 2 q n vertices.
  have vertices : H.vertices.ncard = 2 * n * Fintype.card F := by
    refine Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := F)) ?_
    rw [← volume_eq hH ha.isRegular Set.Subset.rfl, volume_vertices, edges]
    ring
  -- Compare the number of expansions with the number of conditions, and let D grow.
  have count : 2 * ν * n ≤ S.ncard := le_of_forall_mul_sq_le (c := D₀ + 1 + Fintype.card F + ν) S0.le fun D => by
    obtain ⟨V, hV, _, dimension⟩ := many D
    have := Stepanov.finrank_le_of_dense hH ha.isRegular connected hb hS ne hν ((le_div_iff₀ S0).1 degree.ge) hV
    rw [dimension] at this
    push_cast at this
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ V0, vertices]
  push_cast
  nlinarith

variable {G : Type} [Group G] [MulAction Gᵐᵒᵖ Ω] [Finite Ω] {U : Fin 2 → F → G} {h : ℕ}

/-- The twist makes both slopes `2 h`. -/
theorem slope_two_parts (h : ℕ) (i : Fin 2) : slope (fun _ => h) i i.rev = 2 * h := by
  fin_cases i <;> simp [slope, Finset.prod_filter, Fin.rev, -Finset.prod_const]

/-- **Theorem 4.1.** Every component of the cover expands. -/
theorem IsSquareZero.cover_expands (hU : IsSquareZero U) (hq : Fintype.card F = h ^ 2) (e : Ω × (Fin 2 → F)) :
    ((ofAction (twisted (fun _ => h) U) Ω).cover.component e).Expands (2 * h) := by
  have factors : ∏ _ : Fin 2, h = Fintype.card F := by simp [hq]
  have additive := (hU.isAdditive factors Ω).cover
  have := Fintype.ofFinite {e' // (ofAction (twisted (fun _ => h) U) Ω).cover.Reachable e e'}
  exact_mod_cast expands_of_hasTaylor (additive.component e) (additive.connected_component e) (a := (·.1.2))
    (fun _ _ _ => rfl) (slope_two_parts h) (hasTaylor_component (hU.hasTaylor factors) e)

/-- A connected graph lies below each component of its cover, so it expands too, whether or not it is regular. -/
theorem IsSquareZero.expandsByVolume (hU : IsSquareZero U) (hq : Fintype.card F = h ^ 2)
    (connected : (ofAction (twisted (fun _ => h) U) Ω).Connected) :
    (ofAction (twisted (fun _ => h) U) Ω).ExpandsByVolume (2 * h) := by
  rcases isEmpty_or_nonempty Ω with _ | ⟨⟨ω⟩⟩
  · simp [ExpandsByVolume, volume, Set.eq_empty_of_isEmpty (α := Ω)]
  have additive := (hU.isAdditive (h := fun _ => h) (by simp [hq]) Ω).cover.component (ω, 0)
  let Component := {e // (ofAction (twisted (fun _ => h) U) Ω).cover.Reachable (ω, 0) e}
  have := Fintype.ofFinite Component
  have : Nonempty Component := ⟨⟨_, .refl⟩⟩
  have above := (expands_iff additive (RespectsSteps.isRegular (a := (·.1.2)) fun _ _ _ => rfl)).1
    (hU.cover_expands hq (ω, 0))
  exact above.descend (π := (·.1.1)) (fun _ _ _ => rfl) additive connected

theorem graphs_expand : GraphsExpand := fun F G Ω _ _ _ _ _ U h hU hq =>
  have := Fintype.ofFinite Ω
  ⟨hU.cover_expands hq, fun connected regular =>
    (expands_iff (hU.isAdditive (by simp [hq]) Ω) regular).2 (hU.expandsByVolume hq connected)⟩

/-- **Corollary 4.2.** -/
theorem distance_bound : DistanceBound := fun F G Ω _ _ _ _ _ U h hU hq connected d hd => by
  have h0 : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.2 fun zero => by simp [zero] at hq
  have ratio : (2 * h / Fintype.card F : ℝ) = 2 / h := by rw [hq]; push_cast; field_simp
  exact ratio ▸ (hU.expandsByVolume hq connected).distance (hU.isAdditive (by simp [hq]) Ω) hd.le

end Tanner
