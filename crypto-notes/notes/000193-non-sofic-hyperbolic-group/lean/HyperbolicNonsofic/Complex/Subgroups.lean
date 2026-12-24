import HyperbolicNonsofic.Complex.Group

/-!
# The vertex groups (Lemma 3.1)

Each extra coordinate `z l` belongs to one corner of the triangle. The group at a corner consists of the elements that
use only its two coordinates of `x` and its own extra coordinates. The point is that commutators give all the values of
the extra coordinates.
-/

noncomputable section

namespace HyperbolicNonsofic

/-- The corner to which the coordinate `z l` belongs. -/
def corner : Fin 4 → Fin 3 := ![0, 1, 2, 0]

/-- The power of `x` in the entry `l` of `μ x y`. -/
def power : Fin 4 → ℕ := ![1, 1, 1, 2]

theorem μ_apply (x y : Fin 3 → K) (l : Fin 4) : μ x y l = x (corner l) ^ power l * bar (y (corner l + 1)) := by
  fin_cases l <;> simp [μ, corner, power]

variable {g : G} {i : Fin 3}

/-- The element uses only the coordinates at the corner `i`. -/
structure G.SupportedAt (g : G) (i : Fin 3) : Prop where
  x_eq_zero : g.x (i - 1) = 0
  z_eq_zero : ∀ l, corner l ≠ i → g.z l = 0

theorem μ_eq_zero {x y : Fin 3 → K} {l : Fin 4} (hx : x (i - 1) = 0) (hy : y (i - 1) = 0) (hl : corner l ≠ i) :
    μ x y l = 0 := by
  obtain e | e : corner l = i - 1 ∨ corner l + 1 = i - 1 := by omega
  · simp [μ_apply, e, hx, show ∀ l, power l ≠ 0 by decide]
  · simp [μ_apply, e, hy]

theorem supportedAt_of_mem (hg : g ∈ vertexGroup i) : g.SupportedAt i := by
  rw [vertexGroup, edgeGroup, edgeGroup, ← Subgroup.closure_union] at hg
  induction hg using Subgroup.closure_induction with
  | mem _ h => obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := h <;> exact ⟨Pi.single_eq_of_ne (by omega) _, fun _ _ => rfl⟩
  | one => exact ⟨rfl, fun _ _ => rfl⟩
  | mul _ _ _ _ h h' => exact ⟨by simp [h.1, h'.1], fun l hl => by simp [h.2 l hl, h'.2 l hl, μ_eq_zero h.1 h'.1 hl]⟩
  | inv g _ h =>
    have neg : (-g.x) (i - 1) = 0 := by simp [h.1]
    exact ⟨neg, fun l hl => by simp [G.inv_def, h.2 l hl, μ_eq_zero neg h.1 hl]⟩

/-- The commutator of `u i t` and `u (i + 1) (bar s)`. -/
theorem commutator_mem_vertexGroup (i : Fin 3) (t s : K) :
    ⟨0, fun l => if corner l = i then t ^ power l * s else 0⟩ ∈ vertexGroup i := by
  have left : u i t ∈ vertexGroup i := Subgroup.mem_sup_left (u_mem_edgeGroup _ _)
  have right : u (i + 1) (bar s) ∈ vertexGroup i := Subgroup.mem_sup_right (u_mem_edgeGroup _ _)
  rw [← mul_mem_cancel_right (mul_mem right left)]
  convert mul_mem left right using 1
  ext l
  · simp [add_comm]
  · fin_cases i <;> fin_cases l <;> simp [μ_apply, corner, power]

/-- The commutators give all values of the extra coordinates, because the vectors `(t, t²)` span `K²`. -/
theorem central_mem_vertexGroup {z : Fin 4 → K} (hz : ∀ l, corner l ≠ i → z l = 0) : ⟨0, z⟩ ∈ vertexGroup i := by
  obtain ⟨t, a, b, h⟩ : ∃ t a b : K, ∀ l, corner l = i → z l = a + t ^ power l * b := by
    obtain ⟨t, -, ht⟩ : ∃ t ∈ Finset.univ, t ∉ ({0, 1} : Finset K) :=
      Finset.exists_mem_notMem_of_card_lt_card (by simp [card_K])
    have ne : t * (t - 1) ≠ 0 := by simpa [sub_eq_zero] using ht
    obtain ⟨b, hb⟩ : ∃ b, t * (t - 1) * b = z 3 - z 0 := ⟨_, mul_div_cancel₀ _ ne⟩
    refine ⟨t, z i.castSucc - t * b, b, ?_⟩
    rintro l rfl
    fin_cases l <;> simp [corner, power]
    linear_combination -hb
  convert mul_mem (commutator_mem_vertexGroup i 1 a) (commutator_mem_vertexGroup i t b) using 1
  ext l
  · simp
  · by_cases e : corner l = i
    · simp [e, h l e]
    · simp [e, hz l e]

/-- **Lemma 3.1.** The vertex group consists of all the elements that use only the coordinates at its corner. -/
theorem mem_vertexGroup : g ∈ vertexGroup i ↔ g.SupportedAt i := by
  refine ⟨supportedAt_of_mem, fun ⟨hx, hz⟩ => ?_⟩
  have : g = ⟨0, g.z⟩ * u (i + 1) (g.x (i + 1)) * u i (g.x i) := by
    ext l
    · fin_cases i <;> fin_cases l <;> simp <;> exact hx
    · fin_cases i <;> fin_cases l <;> simp [μ_apply, corner, power]
  rw [this]
  exact mul_mem (mul_mem (central_mem_vertexGroup hz) (Subgroup.mem_sup_right (u_mem_edgeGroup _ _)))
    (Subgroup.mem_sup_left (u_mem_edgeGroup _ _))

/-- **Lemma 3.1**, second part. The three edge groups generate `G`. -/
theorem edgeGroups_generate {H : Subgroup G} (hH : ∀ i t, u i t ∈ H) (g : G) : g ∈ H := by
  have edges (i) : edgeGroup i ≤ H := (Subgroup.closure_le H).2 (Set.range_subset_iff.2 (hH i))
  have central (z : Fin 4 → K) : ⟨0, z⟩ ∈ H := by
    have part (i) : ⟨0, fun l => if corner l = i then z l else 0⟩ ∈ H :=
      sup_le (edges i) (edges (i + 1)) (central_mem_vertexGroup fun _ hl => ite_eq_right hl)
    convert mul_mem (mul_mem (part 0) (part 1)) (part 2) using 1
    ext l
    · simp
    · fin_cases l <;> simp [corner]
  obtain ⟨h, mem, hx⟩ : ∃ h ∈ H, h.x = g.x :=
    ⟨_, mul_mem (mul_mem (hH 0 (g.x 0)) (hH 1 (g.x 1))) (hH 2 (g.x 2)), by ext i; fin_cases i <;> simp⟩
  rw [← mul_mem_cancel_right (inv_mem mem), show g * h⁻¹ = ⟨0, (g * h⁻¹).z⟩ from G.ext (by simp [hx]) rfl]
  exact central _

/-- **Equation (3.2).** The groups at the two ends of an edge meet in the group of the edge. -/
theorem vertexGroup_inf (i : Fin 3) : vertexGroup (i - 1) ⊓ vertexGroup i = edgeGroup i := by
  refine le_antisymm (fun g h => ?_) (le_inf ?_ le_sup_left)
  · have ⟨hx, hz⟩ := supportedAt_of_mem h.1
    have ⟨hx', hz'⟩ := supportedAt_of_mem h.2
    refine mem_edgeGroup.2 ⟨g.x i, ?_⟩
    ext l
    · fin_cases i <;> fin_cases l <;> simp <;> assumption
    · exact (by omega : corner l ≠ i - 1 ∨ corner l ≠ i).elim (hz l) (hz' l)
  · rw [vertexGroup, show i - 1 + 1 = i by omega]
    exact le_sup_right

end HyperbolicNonsofic
