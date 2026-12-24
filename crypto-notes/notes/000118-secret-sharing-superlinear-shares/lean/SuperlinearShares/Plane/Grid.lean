import Shared.Complexity.PolyTime.Calculus.Matrix
import SuperlinearShares.Plane.Sweeps

/-!
# The grid

Corollary 12.2. A grid that is `Δ` points wide and `2Δ²` high has `Δ³` lines with `Δ` points on each.
Coordinates and slopes start at `0` here and at `1` in the paper, so the graph differs slightly from the paper's. It has
the same numbers of vertices and edges.
-/

noncomputable section

namespace SuperlinearShares

open Finset AccessStructure

/-- The points `(x, y)`. -/
abbrev GridPoint (Δ : ℕ) := Fin Δ × Fin (2 * (Δ * Δ))

/-- The lines `y = a x + b`, as pairs `(a, b)`. -/
abbrev GridLine (Δ : ℕ) := Fin Δ × Fin (Δ * Δ)

def incidences (Δ : ℕ) : Finset (GridPoint Δ × GridLine Δ) := {e | e.1.2.val = e.2.1.val * e.1.1.val + e.2.2.val}

def gridDrawing (Δ : ℕ) : Drawing (incidences Δ) where
  x p := p.1.val
  y p := p.2.val
  slope ℓ := ℓ.1.val
  intercept ℓ := ℓ.2.val
  points_distinct _ _ hx hy := Prod.ext (Fin.ext (Nat.cast_injective hx)) (Fin.ext (Nat.cast_injective hy))
  lines_distinct _ _ ha hb := Prod.ext (Fin.ext (Nat.cast_injective ha)) (Fin.ext (Nat.cast_injective hb))
  incident _ _ h := by exact_mod_cast (mem_filter.1 h).2

/-- Each line meets each column in a point of the grid. -/
theorem card_incidences (Δ : ℕ) : #(incidences Δ) = Δ ^ 4 := by
  have : #(incidences Δ) = #(univ : Finset (Fin Δ × GridLine Δ)) := by
    refine card_bij (fun e _ => (e.1.1, e.2)) (fun _ _ => mem_univ _) ?_ fun (x, a, b) _ =>
      ⟨((x, ⟨a * x + b, by linarith [Nat.mul_le_mul a.isLt.le x.isLt.le, b.isLt]⟩), a, b), by simp [incidences], rfl⟩
    rintro ⟨⟨x, y⟩, ℓ⟩ h ⟨⟨x', y'⟩, ℓ'⟩ h' ⟨⟩
    rw [show y = y' from Fin.ext ((mem_filter.1 h).2.trans (mem_filter.1 h').2.symm)]
  simp only [this, card_univ, Fintype.card_prod, Fintype.card_fin]
  ring

/-! ## The grid on `n` vertices -/

/-- The width of the largest grid that has at most `n` points and lines. -/
def gridWidth (n : ℕ) : ℕ := Nat.nthRoot 3 (n / 3)

theorem le_gridWidth_iff {n k : ℕ} : k ≤ gridWidth n ↔ 3 * k ^ 3 ≤ n := by
  rw [gridWidth, Nat.le_nthRoot_iff three_ne_zero]
  omega

theorem gridWidth_eq (n : ℕ) : gridWidth n = ⌊((n : ℝ) / 3) ^ (1 / 3 : ℝ)⌋₊ := eq_of_forall_le_iff fun k => by
  rw [le_gridWidth_iff, Nat.le_floor_iff (by positivity), one_div,
    Real.le_rpow_inv_iff_of_pos k.cast_nonneg (by positivity) three_pos, le_div_iff₀' three_pos]
  exact_mod_cast Iff.rfl

/-- The points and then the lines are numbered in order. -/
def vertex (n : ℕ) : GridPoint (gridWidth n) ⊕ GridLine (gridWidth n) ↪ Fin n :=
  ((finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv).toEmbedding.trans <|
    Fin.castLEEmb (by linarith [le_gridWidth_iff.1 (le_refl (gridWidth n))])

/-- The incidence graph of the grid, with isolated vertices added. -/
def gridGraph (n : ℕ) : SimpleGraph (Fin n) := (bipartiteGraph (incidences (gridWidth n))).map (vertex n)

theorem bipartiteGraph_isBipartite {P L : Type} (E : Finset (P × L)) : (bipartiteGraph E).IsBipartite :=
  (SimpleGraph.Coloring.mk Sum.isLeft (by simp [bipartiteGraph])).colorable

open Classical in
theorem polyTime_gridGraph : Complexity.PolyTime fun (n : ℕ) (v w : Fin n) => decide ((gridGraph n).Adj v w) := by
  have number (n v w) : vertex n v = w ↔
      (finSumFinEquiv (v.map (fun p => finProdFinEquiv p) fun ℓ => finProdFinEquiv ℓ)).val = w.val := Fin.ext_iff
  simp only [gridGraph, SimpleGraph.map_adj, bipartiteGraph_adj, number]
  polytime

/-- The `3Δ³` shares of the grid add up to `Δ⁴` secrets, up to the loss from errors (Remark 12.4). -/
theorem gridGraph_entropy {n : ℕ} {K : Type} {σ : Scheme (Fin n) K} {η₁ η₂ : ℝ}
    (h : σ.IsNearlyPerfectFor (ofGraph (gridGraph n)) η₁ η₂) :
    gridWidth n ^ 4 * ((1 - η₁ - 2 * η₂) * σ.secretEntropy) ≤ ∑ v, σ.shareEntropy (vertex n v) := by
  rw [← Nat.cast_pow, ← card_incidences]
  exact (gridDrawing _).edges_le_entropy (.map (vertex n) _) h

theorem gridGraph_ratios {n : ℕ} (hn : 3 ≤ n) : (gridWidth n : ℝ) ^ 4 ≤ (ofGraph (gridGraph n)).totalInformationRatio ∧
    (gridWidth n : ℝ) / 3 ≤ (ofGraph (gridGraph n)).informationRatio := by
  have pos : 0 < gridWidth n := le_gridWidth_iff.2 hn
  have : Nonempty (GridPoint (gridWidth n) ⊕ GridLine (gridWidth n)) := ⟨.inr (⟨0, pos⟩, ⟨0, Nat.mul_pos pos pos⟩)⟩
  obtain ⟨total, largest⟩ := le_ratios (Γ := ofGraph (gridGraph n)) (vertex n) (c := gridWidth n ^ 4)
    fun K σ perfect => by simpa using gridGraph_entropy perfect.nearly
  refine ⟨total, le_trans (le_of_eq ?_) largest⟩
  have : (gridWidth n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 pos.ne'
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  push_cast
  field_simp
  ring

theorem isHardFamily_gridGraph : IsHardFamily gridGraph :=
  ⟨polyTime_gridGraph, fun n hn =>
    ⟨(bipartiteGraph_isBipartite _).map (vertex n), gridWidth_eq n ▸ gridGraph_ratios hn⟩⟩

/-- **Corollary 12.2.** -/
theorem hard_graphs : HardGraphs := ⟨gridGraph, isHardFamily_gridGraph⟩

end SuperlinearShares
