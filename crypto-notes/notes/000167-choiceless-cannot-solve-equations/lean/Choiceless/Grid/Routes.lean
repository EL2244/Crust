import Choiceless.Grid.Segments
/-! Routes from a base point `o`, which lies on three of the planes `K`, to the other vertices of these planes. A route
goes straight to a plane through its destination and then stays in that plane. -/
namespace Choiceless
open Function
noncomputable section

variable {p m : ℕ} {K : Set (Plane m)} {o v : Vertex m} {i j k i' j' k' : Fin 3}

/-- The path from `o` to `v` that changes the coordinates `i`, `j` and `k`, in this order. -/
def route (p : ℕ) (o v : Vertex m) (i j k : Fin 3) : C₁ p m :=
  segment p o i (v i) + segment p (update o i (v i)) j (v j) + segment p (update (update o i (v i)) j (v j)) k (v k)

theorem Axes.arrives (axes : Axes i j k) (o v : Vertex m) : update (update (update o i (v i)) j (v j)) k (v k) = v := by
  funext l
  obtain ⟨ij, ik, jk⟩ := axes
  obtain rfl | rfl | rfl : l = i ∨ l = j ∨ l = k := by omega
  all_goals simp [*]

theorem boundary_route (axes : Axes i j k) (o v : Vertex m) : ∂₁ (route p o v i j k) = point p v - point p o := by
  simp only [route, map_add, boundary_segment, axes.arrives]; abel

theorem route_shift (axes : Axes i j k) (inside : (v k : ℕ) < m) :
    route p o (shift v k) i j k = route p o v i j k + arrow p v k := by
  simp only [route, segment, axes.arrives]
  rw [shift_of_ne v axes.ik, shift_of_ne v axes.jk, ray_shift inside]; abel

theorem route_mem (base : ∀ i, (i, o i) ∈ K) (axes : Axes i j k) (plane : (i, v i) ∈ K) :
    route p o v i j k ∈ chainsIn p K :=
  add_mem (add_mem (segment_mem (base j) axes.ij.symm _) (segment_mem (by rwa [update_self]) axes.ij _))
    (segment_mem (by rwa [update_of_ne axes.ij, update_self]) axes.ik _)

/-- The first two directions can be exchanged across a rectangle in a plane through `o`. -/
theorem route_swap_first (base : ∀ i, (i, o i) ∈ K) (axes : Axes i j k) :
    route p o v i j k - route p o v j i k ∈ boundariesIn p K := by
  rw [route, route, update_comm axes.ij, add_sub_add_right_eq_sub]
  exact rectangle_mem axes (base k) _ _

/-- The last two directions can be exchanged across a rectangle in the plane through `v`. -/
theorem route_swap_last (axes : Axes i j k) (axes' : Axes i j' k') (plane : (i, v i) ∈ K) :
    route p o v i j k - route p o v i j' k' ∈ boundariesIn p K := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : j = j' ∧ k = k' ∨ j = k' ∧ k = j' := by cases axes; cases axes'; omega
  · simp
  · rw [route, route, add_assoc, add_assoc, add_sub_add_left_eq_sub]
    exact rectangle_mem ⟨axes.jk, axes.ij.symm, axes.ik.symm⟩ (by rwa [update_self]) _ _

/-- Any two routes to a vertex differ by a boundary, even if they go through different planes. -/
theorem route_sub_route (base : ∀ i, (i, o i) ∈ K) (axes : Axes i j k) (axes' : Axes i' j' k') (plane : (i, v i) ∈ K)
    (plane' : (i', v i') ∈ K) : route p o v i j k - route p o v i' j' k' ∈ boundariesIn p K := by
  obtain rfl | ne := eq_or_ne i i'
  · exact route_swap_last axes axes' plane
  obtain ⟨l, hi, hi'⟩ := (by decide : ∀ i i' : Fin 3, ∃ l, i ≠ l ∧ i' ≠ l) i i'
  simpa only [sub_add_sub_cancel] using add_mem (add_mem (route_swap_last (p := p) (o := o) axes ⟨ne, hi, hi'⟩ plane)
    (route_swap_first (v := v) base ⟨ne, hi, hi'⟩)) (route_swap_last (o := o) ⟨ne.symm, hi', hi⟩ axes' plane')

/-- **One route can be chosen for each vertex, so that each edge in the planes closes up to a boundary** with the routes
to its two ends. -/
theorem exists_routes (p : ℕ) (hK : AllDirections K) : ∃ ρ : Vertex m → C₁ p m,
    ∀ e : Edge m, LiesIn e.vertices K → Pi.single e 1 - (ρ e.head - ρ e.tail) ∈ boundariesIn p K := by
  choose o base using hK
  have choice (v : Vertex m) :
      ∃ ρ, ∀ {i j k}, Axes i j k → (i, v i) ∈ K → route p o v i j k - ρ ∈ boundariesIn p K := by
    by_cases h : ∃ i j k, Axes i j k ∧ (i, v i) ∈ K
    · obtain ⟨_, _, _, axes', plane'⟩ := h
      exact ⟨_, fun axes plane => route_sub_route base axes axes' plane plane'⟩
    · exact ⟨0, fun axes plane => (h ⟨_, _, _, axes, plane⟩).elim⟩
  choose ρ same using choice
  refine ⟨ρ, fun e ⟨(i, t), plane, inside⟩ => ?_⟩
  have tail : e.tail i = t := inside _ (Edge.mem_vertices.2 (.inl rfl))
  have head : e.head i = t := inside _ (Edge.mem_vertices.2 (.inr rfl))
  -- Compare with the routes that go to the plane of the edge first and in the direction of the edge last.
  have ne : i ≠ e.dir := by simpa [head, tail] using e.val_head i
  obtain ⟨j, hi, hd⟩ := (by decide : ∀ i k : Fin 3, ∃ j, i ≠ j ∧ j ≠ k) i e.dir
  have axes : Axes i j e.dir := ⟨hi, ne, hd⟩
  convert sub_mem (same e.head axes (head ▸ plane)) (same e.tail axes (tail ▸ plane)) using 1
  rw [Edge.head, route_shift axes e.inside, arrow_eq_single]; abel

end
end Choiceless
