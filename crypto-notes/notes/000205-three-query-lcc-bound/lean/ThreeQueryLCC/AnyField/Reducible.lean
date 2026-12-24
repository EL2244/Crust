import ThreeQueryLCC.AnyField.RainbowCycles
import ThreeQueryLCC.Linear.NormalForm

/-!
# Finding reducible sets (Lemma 11.5)

Draw each relation `v i = α v a + β v b + γ v c` as an edge `ab` of color `i`. Two rainbow cycles with a common vertex
have more edges than vertices, so the terms `α v a + β v b` cancel in some combination of their relations. This rewrites
a combination of the `v i` as a combination of equally many `v c`. Two such combinations that share an index `c` add up
to one that saves a column.
-/

namespace ThreeQueryLCC.AnyField

open Finset
open Fintype (card)

variable (F : Type) {V ι E : Type} [Field F] [AddCommGroup V] [Module F V]

/-- Some combination of the vectors indexed by `T`, in which each of them occurs, can be written with fewer vectors. -/
def Reducible (v : ι → V) (T : Finset ι) : Prop :=
  ∃ (β γ : ι → F) (T' : Finset ι), (∀ j ∈ T, β j ≠ 0) ∧ #T' < #T ∧ ∑ j ∈ T, β j • v j = ∑ j ∈ T', γ j • v j

/-- Some combination of the vectors indexed by `Z`, in which each of them occurs, is zero. -/
def Cancels (w : E → V) (Z : Finset E) : Prop := ∃ μ : E → F, (∀ e ∈ Z, μ e ≠ 0) ∧ ∑ e ∈ Z, μ e • w e = 0

variable {F} [DecidableEq ι] [DecidableEq E] {v : ι → V} {w : E → V} {Y Z Z' : Finset E} {G : Multigraph ι E}

theorem Cancels.union (h : Cancels F w Z) (h' : Cancels F w Z') (disjoint : Disjoint Z Z') : Cancels F w (Z ∪ Z') := by
  obtain ⟨μ, ne, sum⟩ := h
  obtain ⟨μ', ne', sum'⟩ := h'
  refine ⟨fun e => if e ∈ Z then μ e else μ' e, fun e he => ?_, ?_⟩
  · rw [mem_union] at he; grind
  · rw [sum_union disjoint, ← add_zero 0]
    congr 1
    · exact (sum_congr rfl fun e he => by simp [he]).trans sum
    · exact (sum_congr rfl fun e he => by simp [disjoint_right.1 disjoint he]).trans sum'

/-- Two cycles with a common vertex have more edges than vertices. -/
theorem LinkedPair.card_vertices_lt (h : LinkedPair G.tail (Cyclic G) Y) : #(vertices G Y) < #Y := by
  obtain ⟨Z, Z', rfl, disjoint, cycle, cycle', e, he, e', he', same⟩ := h
  have shared : 0 < #(vertices G Z ∩ vertices G Z') :=
    card_pos.2 ⟨G.tail e, mem_inter.2 ⟨tail_mem_vertices he, same ▸ tail_mem_vertices he'⟩⟩
  have := card_union_add_card_inter (vertices G Z) (vertices G Z')
  rw [vertices_union, card_union_of_disjoint disjoint]
  unfold Cyclic at cycle cycle'
  omega

/-- If each edge carries a combination of the vectors at its ends, and there are more edges than vertices, then some of
the edges cancel. -/
theorem exists_cancels (α β : E → F) (h : #(vertices G Y) < #Y) :
    ∃ Z ⊆ Y, Z.Nonempty ∧ Cancels F (fun e => α e • v (G.tail e) + β e • v (G.head e)) Z := by
  classical
  have dependent : ¬LinearIndepOn F (fun e => α e • v (G.tail e) + β e • v (G.head e)) Y := fun independent => by
    have mem {a} (ha : a ∈ vertices G Y) : v a ∈ Submodule.span F ((vertices G Y).image v : Set V) :=
      Submodule.subset_span (mem_image_of_mem v ha)
    have := linearIndependent_le_span_aux' _ independent _ <| Set.range_subset_iff.2 fun e =>
      add_mem (Submodule.smul_mem _ (α e) (mem (tail_mem_vertices e.2)))
        (Submodule.smul_mem _ (β e) (mem (head_mem_vertices e.2)))
    simp only [coe_sort_coe, Fintype.card_coe] at this
    exact h.not_ge (this.trans card_image_le)
  obtain ⟨μ, sum, e, he⟩ := not_linearIndepOn_finset_iff.1 dependent
  exact ⟨{e ∈ Y | μ e ≠ 0}, filter_subset _ _, ⟨e, mem_filter.2 he⟩, μ, fun e he => (mem_filter.1 he).2,
    (sum_filter_of_ne fun _ _ => left_ne_zero_of_smul).trans sum⟩

/-- A combination over the edges is a combination over their labels. -/
theorem sum_by_label (label : E → ι) (μ : E → F) :
    ∑ j ∈ Y.image label, (∑ e ∈ Y with label e = j, μ e) • v j = ∑ e ∈ Y, μ e • v (label e) :=
  sum_image' _ fun _ _ => sum_smul.trans (sum_congr rfl fun e he => by rw [(mem_filter.1 he).2])

/-- If two cancelling sets of relations share a third index, then their colors form a reducible set. -/
theorem LinkedPair.reducible {color third : E → ι} {γ : E → F} (h : LinkedPair third (Cancels F w) Y)
    (rainbow : Rainbow color Y) (relation : ∀ e, v (color e) = w e + γ e • v (third e)) :
    Reducible F v (Y.image color) := by
  obtain ⟨Z, Z', union, disjoint, cancels, cancels', e, he, e', he', same⟩ := h
  obtain ⟨μ, ne, sum⟩ := union ▸ cancels.union cancels' disjoint
  refine ⟨fun j => ∑ e ∈ Y with color e = j, μ e, fun j => ∑ e ∈ Y with third e = j, μ e * γ e, Y.image third,
    fun j hj => ?_, ?_, ?_⟩
  · obtain ⟨f, hf, rfl⟩ := mem_image.1 hj
    exact (sum_eq_single_of_mem f (by simp [hf]) fun f' hf' ne =>
      (ne (rainbow (mem_filter.1 hf').1 hf (mem_filter.1 hf').2)).elim).trans_ne (ne f hf)
  · rw [card_image_of_injOn rainbow]
    refine card_image_le.lt_of_ne fun eq => disjoint_left.1 disjoint he ?_
    rwa [injOn_of_card_image_eq eq (by simp [union, he]) (by simp [union, he']) same]
  · simp only [sum_by_label, relation, smul_add, sum_add_distrib, sum, zero_add, mul_smul]

/-- **Lemma 11.5.** If every vector has `m = δ n` triples, then every set of more than `O(δ⁻¹ log n log log n)` of them
contains a reducible set. -/
theorem exists_reducible {n m : ℕ} {Λ : Subgroup Fˣ} {v : Fin n → V} (triples : HasTriples Λ v m) (two : 2 ≤ n)
    {S : Finset (Fin n)} (large : (4 * rainbowDegree n + 3) * n < #S * m) : ∃ T ⊆ S, Reducible F v T := by
  by_cases zero : ∃ i ∈ S, v i = 0
  · obtain ⟨i, hi, zero⟩ := zero
    exact ⟨{i}, singleton_subset_iff.2 hi, 1, 0, ∅, by simp [zero]⟩
  choose triple c _ relation using fun i : S => triples i fun h => zero ⟨i, i.2, h⟩
  let color (e : S × Fin m) : Fin n := e.1
  let member (k : Fin 3) (e : S × Fin m) : Fin n := triple e.1 (e.2, k)
  let coefficient (k : Fin 3) (e : S × Fin m) : F := c e.1 (e.2, k)
  have disjoint (k k') : ∀ e e', color e = color e' → member k e = member k' e' → e = e' := by
    rintro ⟨i, t⟩ ⟨i', t'⟩ eq same
    obtain rfl : i = i' := Subtype.ext eq
    rw [show t = t' from congrArg Prod.fst ((triple i).injective same)]
  let G : Multigraph (Fin n) (S × Fin m) := ⟨member 0, member 1⟩
  have proper : IsProper G color := fun e e' a eq ha ha' => by
    rcases G.mem_ends.1 ha with rfl | rfl <;> rcases G.mem_ends.1 ha' with same | same <;>
      exact disjoint _ _ e e' eq same
  have twoCycles := (rainbow_cycles proper (by simpa using two)).linkedPair G.tail (disjoint 0 0)
  have cancelling := twoCycles.mono fun Y h =>
    exists_cancels (v := v) (coefficient 0) (coefficient 1) h.card_vertices_lt
  obtain ⟨Y, -, -, rainbow, pair⟩ := cancelling.linkedPair (member 2) (disjoint 2 2) univ (by
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul]; linarith)
  exact ⟨Y.image color, image_subset_iff.2 fun e _ => e.1.2,
    pair.reducible (γ := coefficient 2) rainbow fun e => (relation e.1 e.2).trans (Fin.sum_univ_three _)⟩

end ThreeQueryLCC.AnyField
