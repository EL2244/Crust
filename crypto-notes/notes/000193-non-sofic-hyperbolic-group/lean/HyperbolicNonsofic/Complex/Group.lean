import HyperbolicNonsofic.Construction

/-!
# Coordinates, edges and vertices

Everyday facts about the field `K`, the group `G` and its cosets. The main one is that on an edge of type `i`, the
coordinate `x i` takes each value once and the other two are constant.
-/

noncomputable section

namespace HyperbolicNonsofic

/-! ## The field -/

theorem card_K : Fintype.card K = 2 ^ 16 := GaloisField.fintype_card 2 16 (by decide)

@[simp] theorem bar_zero : bar 0 = 0 := zero_pow (by decide)

theorem bar_mul (s t : K) : bar (s * t) = bar s * bar t := mul_pow ..

@[simp] theorem bar_bar (t : K) : bar (bar t) = t := by
  rw [bar, bar, ← pow_mul, ← pow_add, ← card_K, FiniteField.pow_card]

@[simp] theorem bar_eq_zero {t : K} : bar t = 0 ↔ t = 0 := pow_eq_zero_iff (by decide)

/-! ## The group -/

theorem card_G : Fintype.card G = 2 ^ 112 := by
  rw [Fintype.card_congr (β := (Fin 3 → K) × (Fin 4 → K))
    ⟨fun g : G => (g.x, g.z), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩]
  simp [card_K]

@[simp] theorem G.x_mul (g h : G) : (g * h).x = g.x + h.x := rfl
@[simp] theorem G.z_mul (g h : G) : (g * h).z = g.z + h.z + μ g.x h.x := rfl
@[simp] theorem G.x_one : (1 : G).x = 0 := rfl
@[simp] theorem G.z_one : (1 : G).z = 0 := rfl
@[simp] theorem G.x_inv (g : G) : g⁻¹.x = -g.x := rfl
@[simp] theorem x_u (i : Fin 3) (t : K) : (u i t).x = (Pi.single i t : Fin 3 → K) := rfl
@[simp] theorem z_u (i : Fin 3) (t : K) : (u i t).z = 0 := rfl

@[simp] theorem u_zero (i : Fin 3) : u i 0 = 1 := by ext1 <;> simp

theorem u_add (i : Fin 3) (s t : K) : u i (s + t) = u i s * u i t := by
  ext l
  · simp [Pi.single_add]
  · fin_cases i <;> fin_cases l <;> simp [μ]

variable {g h : G} {i j : Fin 3} {t : K}

theorem u_mem_edgeGroup (i : Fin 3) (t : K) : u i t ∈ edgeGroup i := Subgroup.subset_closure ⟨t, rfl⟩

theorem mem_edgeGroup : g ∈ edgeGroup i ↔ ∃ t, g = u i t := by
  refine ⟨fun hg => ?_, fun ⟨t, e⟩ => e ▸ u_mem_edgeGroup i t⟩
  induction hg using Subgroup.closure_induction with
  | mem _ h => exact h.imp fun _ => Eq.symm
  | one => exact ⟨0, by simp⟩
  | mul _ _ _ _ h h' => obtain ⟨⟨s, rfl⟩, t, rfl⟩ := And.intro h h'; exact ⟨s + t, (u_add ..).symm⟩
  | inv _ _ h => obtain ⟨t, rfl⟩ := h; exact ⟨-t, inv_eq_of_mul_eq_one_right (by simp [← u_add])⟩

/-! ## Cosets -/

@[simp] theorem type_vertex : (vertex g i).type = i := rfl

theorem vertex_eq_vertex_iff : vertex g i = vertex h i ↔ g⁻¹ * h ∈ vertexGroup i := by
  simp [vertex, QuotientGroup.eq]

theorem edge_eq_edge_iff : edge g i = edge h i ↔ ∃ t, h = g * u i t := by
  simp [edge, QuotientGroup.eq, mem_edgeGroup, inv_mul_eq_iff_eq_mul]

@[simp] theorem edge_mul_u : edge (g * u i t) i = edge g i := (edge_eq_edge_iff.2 ⟨t, rfl⟩).symm

@[simp] theorem vertex_mul_u : vertex (g * u i t) i = vertex g i :=
  (vertex_eq_vertex_iff.2 (by rw [inv_mul_cancel_left]; exact Subgroup.mem_sup_left (u_mem_edgeGroup _ t))).symm

@[simp] theorem vertex_mul_u_succ : vertex (g * u (i + 1) t) i = vertex g i :=
  (vertex_eq_vertex_iff.2 (by rw [inv_mul_cancel_left]; exact Subgroup.mem_sup_right (u_mem_edgeGroup _ t))).symm

/-! ## The triangles around an edge -/

/-- The triangles around an edge of type `i` are like the pages of a book, numbered by the coordinate `x i`. This is
page `t` of the book that contains `g`. -/
def page (g : G) (i : Fin 3) (t : K) : G := g * u i (t - g.x i)

@[simp] theorem x_page : (page g i t).x = Function.update g.x i t := by
  ext j
  by_cases e : j = i <;> simp [page, e]

@[simp] theorem page_self : page g i (g.x i) = g := by simp [page]

@[simp] theorem page_mul_u : page (g * u i t) i = page g i := by
  ext1 s
  simp only [page, mul_assoc, ← u_add, G.x_mul, x_u, Pi.add_apply, Pi.single_eq_same]
  congr 2
  ring

@[simp] theorem page_page : page (page g i t) i = page g i := page_mul_u

@[simp] theorem edge_page : edge (page g i t) i = edge g i := edge_mul_u

theorem vertex_page (h : j = i ∨ j = i + 1) : vertex (page g j t) i = vertex g i := by
  rcases h with rfl | rfl
  exacts [vertex_mul_u, vertex_mul_u_succ]

end HyperbolicNonsofic
