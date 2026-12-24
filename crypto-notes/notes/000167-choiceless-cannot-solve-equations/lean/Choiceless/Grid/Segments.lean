import Choiceless.Grid.Planes
/-! Straight paths in the grid. The loop around a rectangle is a signed sum of the boundaries of its faces. -/
namespace Choiceless
open Function
noncomputable section

variable {p m : ℕ} {K : Set (Plane m)} {v : Vertex m} {i j k : Fin 3}

/-- The boundaries of the 2-chains in the union of the planes `K`. -/
def boundariesIn (p : ℕ) (K : Set (Plane m)) : Submodule (ZMod p) (C₁ p m) :=
  Submodule.span (ZMod p) (Face.boundary p '' {f | LiesIn f.vertices K})

/-- The three directions, in some order. -/
structure Axes (i j k : Fin 3) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

theorem update_shift (ne : i ≠ j) (v : Vertex m) (t : Fin (m + 1)) :
    update (shift v j) i t = shift (update v i t) j := by
  rw [shift, shift, update_of_ne ne.symm, update_comm ne]

/-- Add up the changes of `F` over the steps along a line. -/
theorem telescope {M : Type} [AddCommGroup M] [Module (ZMod p) M] (N : Submodule (ZMod p) M) (F : Vertex m → M)
    (v : Vertex m) (i : Fin 3) (t : Fin (m + 1))
    (h : ∀ u : Vertex m, (∀ k ≠ i, u k = v k) → (u i : ℕ) < m → F (shift u i) - F u ∈ N) :
    F (update v i t) - F v ∈ N := by
  have fromZero (t : Fin (m + 1)) : F (update v i t) - F (update v i 0) ∈ N := by
    induction t using Fin.induction with
    | zero => simp
    | succ t ih =>
      simpa [shift] using N.add_mem (h (update v i t.castSucc) (fun k ne => update_of_ne ne _ _) (by simp)) ih
  simpa using N.sub_mem (fromZero t) (fromZero (v i))

/-- The path that arrives at `v` in direction `i` from the side of the grid. -/
def ray (p : ℕ) (i : Fin 3) (v : Vertex m) : C₁ p m := fun e =>
  if e.dir = i ∧ (∀ k ≠ i, e.tail k = v k) ∧ (e.tail i : ℕ) < v i then 1 else 0

theorem ray_shift (h : (v i : ℕ) < m) : ray p i (shift v i) = ray p i v + arrow p v i := by
  funext e
  have sameLine : (∀ k ≠ i, e.tail k = shift v i k) ↔ ∀ k ≠ i, e.tail k = v k :=
    forall₂_congr fun k ne => by rw [shift_of_ne v ne]
  have sameVertex : e.tail = v ↔ (∀ k ≠ i, e.tail k = v k) ∧ (e.tail i : ℕ) = v i := by rw [funext_iff]; grind
  simp only [Pi.add_apply, ray, arrow, sameLine, sameVertex, val_shift h, ite_true]
  generalize (e.tail i : ℕ) = a
  split_ifs <;> first | (simp; done) | grind

/-- The straight path from `v` that changes the `i`th coordinate to `t`. -/
def segment (p : ℕ) (v : Vertex m) (i : Fin 3) (t : Fin (m + 1)) : C₁ p m := ray p i (update v i t) - ray p i v

theorem boundary_segment (v : Vertex m) (i : Fin 3) (t : Fin (m + 1)) :
    ∂₁ (segment p v i t) = point p (update v i t) - point p v := by
  have h := telescope (p := p) ⊥ (fun u => ∂₁ (ray p i u) - point p u) v i t fun u _ inside => by
    simp only [Submodule.mem_bot, ray_shift inside, map_add, boundary₁_arrow inside]; abel
  rw [segment, map_sub, sub_eq_sub_iff_sub_eq_sub]
  exact sub_eq_zero.1 h

theorem segment_mem (plane : (k, v k) ∈ K) (ne : k ≠ i) (t : Fin (m + 1)) : segment p v i t ∈ chainsIn p K :=
  telescope _ (ray p i) v i t fun u line inside => by
    rw [ray_shift inside, add_sub_cancel_left]
    refine fun e outside => ite_eq_right ?_
    rintro ⟨rfl, rfl⟩
    exact outside ⟨_, plane, by simp [Edge.vertices, Edge.head, shift_of_ne _ ne, line k ne]⟩

/-! ## Filling in a square, a strip of squares, and a rectangle -/

theorem square_mem (axes : Axes i j k) (plane : (k, v k) ∈ K) (hi : (v i : ℕ) < m) (hj : (v j : ℕ) < m) :
    square p v i j ∈ boundariesIn p K := by
  obtain ⟨f, vertices, sign⟩ := exists_face_square p axes.ij hi hj
  have face : f.boundary p ∈ boundariesIn p K := Submodule.subset_span
    ⟨f, ⟨_, plane, by simp [vertices, shift_of_ne _ axes.ik.symm, shift_of_ne _ axes.jk.symm]⟩, rfl⟩
  rcases sign with h | h <;> simpa [h] using face

theorem strip_mem (axes : Axes i j k) (plane : (k, v k) ∈ K) (hj : (v j : ℕ) < m) (s : Fin (m + 1)) :
    segment p v i s + arrow p (update v i s) j - segment p (shift v j) i s - arrow p v j ∈ boundariesIn p K := by
  have h := telescope (boundariesIn p K) (fun u => ray p i u + arrow p u j - ray p i (shift u j)) v i s
    fun u line inside => by
      have inside' : (shift u j i : ℕ) < m := by rwa [shift_of_ne _ axes.ij]
      convert square_mem (p := p) axes (line k axes.ik.symm ▸ plane) inside (line j axes.ij.symm ▸ hj) using 1
      simp only [shift_comm u i j, ray_shift inside, ray_shift inside', square]; abel
  convert h using 1
  simp only [segment, update_shift axes.ij]; abel

/-- The two ways around a rectangle in one of the planes differ by a boundary. -/
theorem rectangle_mem (axes : Axes i j k) (plane : (k, v k) ∈ K) (s t : Fin (m + 1)) :
    segment p v i s + segment p (update v i s) j t - (segment p v j t + segment p (update v j t) i s) ∈
      boundariesIn p K := by
  have h := telescope (boundariesIn p K) (fun u => ray p j (update u i s) - segment p u i s - ray p j u) v j t
    fun u line inside => by
      have inside' : (update u i s j : ℕ) < m := by rwa [update_of_ne axes.ij.symm]
      convert strip_mem (p := p) axes (line k axes.jk.symm ▸ plane) inside s using 1
      simp only [update_shift axes.ij, ray_shift inside, ray_shift inside']; abel
  convert h using 1
  simp only [segment, update_comm axes.ij]; abel

end
end Choiceless
