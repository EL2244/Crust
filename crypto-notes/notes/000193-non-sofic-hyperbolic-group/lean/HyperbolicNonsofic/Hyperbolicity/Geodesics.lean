import Mathlib

/-!
# Distances and geodesics in a connected graph

A geodesic is treated as an infinite sequence of vertices that stops moving when it reaches its end.
-/

namespace HyperbolicNonsofic

open SimpleGraph

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {x y : V}

theorem graph_dist_le_one_of_adj (h : G.Adj x y) : G.dist x y ≤ 1 := (dist_eq_one_iff_adj.2 h).le

theorem graph_dist_le_one_iff (hG : G.Connected) : G.dist x y ≤ 1 ↔ x = y ∨ G.Adj x y := by
  rw [Nat.le_one_iff_eq_zero_or_eq_one, hG.dist_eq_zero_iff, dist_eq_one_iff_adj]

/-- A map that stretches edges by at most `k` stretches all distances by at most `k`. -/
theorem graph_dist_map_le (hG : G.Connected) (hH : H.Connected) {f : V → W} {k : ℕ}
    (hf : ∀ u v, G.Adj u v → H.dist (f u) (f v) ≤ k) (x y : V) : H.dist (f x) (f y) ≤ k * G.dist x y := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x y
  rw [← hp]
  clear hp
  induction p with
  | nil => simp
  | cons adj p ih =>
    rw [Walk.length_cons, Nat.mul_succ, add_comm]
    exact hH.dist_triangle.trans (add_le_add (hf _ _ adj) ih)

/-- The sequence `c` goes from `x` to `y` at unit speed along a shortest path, and then stays at `y`. -/
structure IsGraphGeodesic (G : SimpleGraph V) (x y : V) (c : ℕ → V) : Prop where
  start : c 0 = x
  finish : ∀ i, G.dist x y ≤ i → c i = y
  dist_eq : ∀ i j, i ≤ j → G.dist (c i) (c j) = min j (G.dist x y) - i

namespace IsGraphGeodesic

variable {c : ℕ → V}

theorem dist_start (h : IsGraphGeodesic G x y c) (i : ℕ) : G.dist x (c i) = min i (G.dist x y) := by
  simpa [h.start] using h.dist_eq 0 i i.zero_le

theorem dist_finish (h : IsGraphGeodesic G x y c) (i : ℕ) : G.dist (c i) y = G.dist x y - i := by
  simpa [h.finish] using h.dist_eq i (i + G.dist x y) (by omega)

theorem adj (h : IsGraphGeodesic G x y c) {i : ℕ} (lt : i < G.dist x y) : G.Adj (c i) (c (i + 1)) :=
  dist_eq_one_iff_adj.1 (by rw [h.dist_eq _ _ i.le_succ]; omega)

theorem exists_le (h : IsGraphGeodesic G x y c) {v : V} : v ∈ Set.range c → ∃ i ≤ G.dist x y, c i = v := by
  rintro ⟨i, rfl⟩
  obtain le | le := le_total i (G.dist x y)
  exacts [⟨i, le, rfl⟩, ⟨_, le_rfl, by rw [h.finish i le, h.finish _ le_rfl]⟩]

end IsGraphGeodesic

/-- The vertices of a shortest walk form a geodesic, because its parts are shortest walks too. -/
theorem isGraphGeodesic_getVert {p : G.Walk x y} (hp : p.length = G.dist x y) : IsGraphGeodesic G x y p.getVert := by
  refine ⟨p.getVert_zero, fun i hi => p.getVert_of_length_le (hp ▸ hi), fun i j h => ?_⟩
  have part := length_eq_dist_of_subwalk hp (((p.take j).isSubwalk_drop i).trans (p.isSubwalk_take j))
  rwa [Walk.drop_length, Walk.take_length, Walk.take_getVert, min_eq_right h, hp, eq_comm] at part

theorem exists_isGraphGeodesic (hG : G.Connected) (x y : V) : ∃ c, IsGraphGeodesic G x y c :=
  let ⟨_, hp⟩ := hG.exists_walk_length_eq_dist x y
  ⟨_, isGraphGeodesic_getVert hp⟩

end HyperbolicNonsofic
