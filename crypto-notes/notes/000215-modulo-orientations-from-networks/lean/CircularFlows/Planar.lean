import CircularFlows.OddCuts
import CircularFlows.Planar.Examples
import CircularFlows.Planar.GridMinor
import CircularFlows.Planar.OddCycles

/-! # Planar graphs of large odd girth map to odd cycles

The proof of Corollary 1.5 is the paper's:

1. A planar graph has a dual, whose flows are the potential differences of the graph.
2. An odd cut of the dual contains an odd cycle, so Theorem 1.4 gives the dual a circular (2 + 1/k)-flow.
3. The potential of this flow, scaled and rounded, is a homomorphism to the cycle.

The paper takes the first step for granted. Here it is derived from a drawing with continuous arcs, and without the Jordan
curve theorem: the drawing exhibits the graph as a minor of a fine grid (`GridMinor`), the grid has an explicit dual
(`Grid`), and duals pass to minors (`Duality`). -/

namespace CircularFlows
open CircularFlows

variable {V : Type} {G : SimpleGraph V}

/-- **Planar duality.** With its edges suitably directed, a planar graph has a dual. -/
theorem planar_duality [Fintype V] (planar : G.IsPlanar) :
    ∃ (E : Type) (_ : Fintype E) (H : Multigraph V E), H.IsSimple ∧ H.toSimpleGraph = G ∧ H.HasDual := by
  classical
  have : Fintype G.edgeSet := .ofFinite _
  obtain ⟨N, H, ends, ⟨minor⟩⟩ := exists_grid_minor planar
  have loopless : H.IsLoopless := fun e => (G.mem_edgeSet.1 (show H.ends e ∈ _ from ends e ▸ e.2)).ne
  refine ⟨_, this, H, ⟨loopless, fun e e' same => Subtype.ext (by rw [← ends, same, ends])⟩, ?_,
    (grid_hasDual N).minor minor loopless⟩
  ext u v
  exact ⟨fun ⟨⟨e, eq⟩, _⟩ => G.mem_edgeSet.1 (eq ▸ ends e ▸ e.2), fun adj => ⟨⟨⟨_, G.mem_edgeSet.2 adj⟩, ends _⟩, adj.ne⟩⟩

open Fin.CommRing in
/-- **A potential whose differences lie between 1 and 1 + 1/k gives a homomorphism to the cycle of length 2k + 1.** The
integers ⌊k x⌋ differ by k or k + 1 along an edge, and modulo 2k + 1 their doubles differ by ±1. -/
theorem homomorphism_of_potential {k : ℕ} (pos : 1 ≤ k) (x : V → ℝ)
    (differences : ∀ u v, G.Adj u v → 1 ≤ |x u - x v| ∧ |x u - x v| ≤ 1 + 1 / k) :
    Nonempty (G →g SimpleGraph.cycleGraph (2 * k + 1)) := by
  refine ⟨⟨fun v => 2 * (⌊k * x v⌋ : ℤ), fun {u v} adj => ?_⟩⟩
  wlog le : x v ≤ x u generalizing u v
  · exact (this adj.symm (le_of_not_ge le)).symm
  have k_pos : (0 : ℝ) < k := by exact_mod_cast pos
  obtain ⟨lower, upper⟩ := differences u v adj
  rw [abs_of_nonneg (sub_nonneg.2 le)] at lower upper
  have lower : ⌊k * x v + k⌋ ≤ ⌊k * x u⌋ := Int.floor_le_floor (by linarith [mul_le_mul_of_nonneg_left lower k_pos.le])
  have upper : ⌊k * x u⌋ ≤ ⌊k * x v + (k + 1 : ℕ)⌋ := Int.floor_le_floor (by
    push_cast
    linarith [mul_le_mul_of_nonneg_left upper k_pos.le, mul_one_div_cancel k_pos.ne'])
  rw [Int.floor_add_natCast] at lower upper
  have next {i j : Fin (2 * k + 1)} (h : j = i + 1) : (SimpleGraph.cycleGraph _).Adj i j :=
    SimpleGraph.cycleGraph_adj'.2 (.inr (by rw [h, add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt (by omega)]))
  have modulus : (2 * k + 1 : Fin (2 * k + 1)) = 0 := by exact_mod_cast Fin.natCast_self (2 * k + 1)
  obtain eq | eq : ⌊k * x u⌋ = ⌊k * x v⌋ + k ∨ ⌊k * x u⌋ = ⌊k * x v⌋ + k + 1 := by omega
  · exact next (by rw [eq]; push_cast; linear_combination -modulus)
  · exact (next (by rw [eq]; push_cast; linear_combination modulus)).symm

/-- **Corollary 1.5.** -/
theorem planar_homomorphisms : PlanarHomomorphisms := by
  intro V _ G k pos planar girth
  obtain ⟨E, _, H, ⟨loopless, -⟩, rfl, F, _, D, dual⟩ := planar_duality planar
  -- The dual is odd-(4k + 3)-edge-connected, and 4 / (4k + 1) < 1 / k.
  have below := flows_from_odd_cuts F E D (4 * k + 3) (by omega) ⟨2 * k + 1, by ring⟩
    (dual.isOddEdgeConnected loopless girth)
  obtain ⟨-, f, flow, bounds⟩ : D.HasCircularFlow (2 + 1 / k) := below.hasCircularFlow (by
    have : (0 : ℝ) < k := by exact_mod_cast pos
    push_cast
    rw [add_le_add_iff_left, div_le_div_iff₀ (by linarith) this]
    linarith)
  -- The flow of the dual consists of the differences of a potential.
  obtain ⟨x, hx⟩ := (dual f).1 flow
  refine homomorphism_of_potential pos x fun u v ⟨⟨e, ends⟩, _⟩ => ?_
  have same : |x u - x v| = |f e| := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := H.ends_eq_iff.1 ends
    · rw [hx]
    · rw [hx, abs_sub_comm]
  exact same ▸ ⟨(bounds e).1, by linarith [(bounds e).2]⟩

end CircularFlows
