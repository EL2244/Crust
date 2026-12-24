import HypercubeSlicing.Statements
import HypercubeSlicing.Background.Hyperplanes

/-!
# Families that slice every edge (Section 1)

These are the known constructions that the introduction describes. They show that Theorem 1.1 is optimal up to its
logarithm.
-/

noncomputable section

namespace HypercubeSlicing

open Finset Cube Hyperplane

variable {n : ℕ}

/-! ## Two ways with `n` hyperplanes -/

/-- The hyperplane `xᵢ = 1/2`. -/
def halving (i : Fin n) : Hyperplane (Fin n) := ⟨Pi.single i 1, 1 / 2⟩

theorem halving_slices_iff (i j : Fin n) (x : Vertex (Fin n)) : (halving i).Slices x j ↔ i = j := by
  have side (y : Vertex (Fin n)) : (halving i).eval y = (if y i then 1 else 0) - 1 / 2 := by
    rw [eval, Fintype.sum_eq_single i fun j hj => by simp [halving, hj]]
    simp [halving]
  rw [Slices, side, side, flipAt_apply]
  cases x i <;> by_cases h : i = j <;> norm_num [h]

/-- The hyperplanes `xᵢ = 1/2` slice every edge. -/
theorem halving_slicesEveryEdge : SlicesEveryEdge (halving (n := n)) := fun x i => ⟨i, (halving_slices_iff i i x).2 rfl⟩

/-- The first `m` of them slice `m` edges at every vertex. -/
theorem every_vertex_on_many_sliced_edges : EveryVertexOnManySlicedEdges := by
  refine fun n m le => ⟨fun g => halving (g.castLE le), fun x => ?_⟩
  calc _ = #(univ.image (Fin.castLE le)) := congrArg card (by ext i; simp [Sliced, halving_slices_iff])
    _ = m := by rw [card_image_of_injective _ (Fin.castLE_injective le), card_univ, Fintype.card_fin]

/-- The `n` parallel hyperplanes between the layers of the hypercube slice every edge. -/
theorem layer_slicesEveryEdge : SlicesEveryEdge fun j : Fin n => layer (ι := Fin n) (j.val + 1 / 2) := by
  have between {x y : Vertex (Fin n)} (up : hammingNorm y = hammingNorm x + 1) :
      ∃ j : Fin n, (layer (j.val + 1 / 2)).eval x * (layer (j.val + 1 / 2)).eval y < 0 :=
    ⟨⟨hammingNorm x, by simpa [up] using hammingNorm_le_card_fintype (x := y)⟩, by norm_num [eval_layer, up]⟩
  intro x i
  obtain up | down := hammingNorm_flipAt i x
  · exact between up
  · exact (between down).imp fun j h => (mul_comm _ _).trans_lt h

/-! ## Paterson's five hyperplanes in dimension six -/

/-- The weights of the five hyperplanes. -/
def patersonWeights : Fin 5 → Fin 6 → ℤ :=
  ![![1, 1, 1, 3, 3, -4], ![-2, -2, -2, 3, 3, -1], ![3, 3, 3, 1, 1, -4], ![-1, -1, -1, 3, 3, 6], ![3, 3, 3, 1, 1, 8]]

/-- The hyperplanes with these weights through the center of the cube. -/
def paterson (g : Fin 5) : Hyperplane (Fin 6) := ⟨fun i => patersonWeights g i, (∑ i, (patersonWeights g i : ℝ)) / 2⟩

/-- The kernel tries all the edges, in integer arithmetic. -/
theorem paterson_slicesEveryEdge : SlicesEveryEdge paterson := by
  let side (g : Fin 5) (x : Vertex (Fin 6)) : ℤ :=
    2 * (∑ i, if x i then patersonWeights g i else 0) - ∑ i, patersonWeights g i
  have doubled (g x) : (side g x : ℝ) = 2 * (paterson g).eval x := by
    simp only [side, eval, paterson]
    push_cast
    ring
  have checked : ∀ x i, ∃ g, side g x * side g (flipAt i x) < 0 := by decide +kernel
  refine fun x i => (checked x i).imp fun g h => ?_
  have : (side g x : ℝ) * side g (flipAt i x) < 0 := mod_cast h
  rw [doubled, doubled] at this
  rw [Slices]
  linarith

/-! ## Blocks of coordinates -/

/-- A family that slices every edge of a smaller cube slices all the edges in a block of directions of a larger one. -/
theorem SlicesEveryEdge.on_block {k m : ℕ} {ℓ : Fin m → Hyperplane (Fin k)} (every : SlicesEveryEdge ℓ)
    {block : Fin k → Fin n} (distinct : block.Injective) :
    ∃ ℓ' : Fin m → Hyperplane (Fin n), ∀ x j, Sliced ℓ' x (block j) := by
  choose ℓ' same using fun g => (ℓ g).exists_subst (· ∘ block) fun j => .inl ⟨block j, fun _ => rfl⟩
  refine ⟨ℓ', fun x j => (every (x ∘ block) j).imp fun g slices => ?_⟩
  have : flipAt (block j) x ∘ block = flipAt j (x ∘ block) := by
    funext i
    simp only [Function.comp, flipAt_apply, distinct.eq_iff]
  rwa [Slices, same, same, this]

theorem SlicesEveryEdge.add {n₁ n₂ m₁ m₂ : ℕ} {ℓ₁ : Fin m₁ → Hyperplane (Fin n₁)} {ℓ₂ : Fin m₂ → Hyperplane (Fin n₂)}
    (h₁ : SlicesEveryEdge ℓ₁) (h₂ : SlicesEveryEdge ℓ₂) :
    ∃ ℓ : Fin (m₁ + m₂) → Hyperplane (Fin (n₁ + n₂)), SlicesEveryEdge ℓ := by
  obtain ⟨left, hleft⟩ := h₁.on_block (Fin.castAdd_injective n₁ n₂)
  obtain ⟨right, hright⟩ := h₂.on_block (Fin.natAdd_injective n₂ n₁)
  refine ⟨Fin.append left right, fun x => Fin.addCases (fun i => ?_) fun i => ?_⟩
  · obtain ⟨g, slices⟩ := hleft x i
    exact ⟨g.castAdd m₂, by rwa [Fin.append_left]⟩
  · obtain ⟨g, slices⟩ := hright x i
    exact ⟨g.natAdd m₁, by rwa [Fin.append_right]⟩

end HypercubeSlicing
