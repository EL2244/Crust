import LinearLength.Definitions

/-! # Counting in hypergraphs -/

noncomputable section

namespace LinearLength.Hypergraph
open Finset

variable {k D : ℕ} {H : Hypergraph k} {S : Finset H.Edge} {e : H.Edge} {v : H.Unknown}

@[simp] theorem mem_unknownsOf : v ∈ H.unknownsOf S ↔ ∃ e ∈ S, ∃ i, H.unknown e i = v := by simp [unknownsOf]

@[simp] theorem mem_edgesAt : e ∈ H.edgesAt v ↔ ∃ i, H.unknown e i = v := by simp [edgesAt]

theorem card_unknownsOf_le (S : Finset H.Edge) : #(H.unknownsOf S) ≤ k * #S := by
  classical
  calc #(H.unknownsOf S) ≤ #((S ×ˢ univ).image fun p => H.unknown p.1 p.2) := card_le_card fun v hv => by
        obtain ⟨e, he, i, rfl⟩ := mem_unknownsOf.1 hv
        exact mem_image.2 ⟨(e, i), mem_product.2 ⟨he, mem_univ i⟩, rfl⟩
    _ ≤ k * #S := card_image_le.trans_eq (by simp [mul_comm])

theorem N_le (H : Hypergraph k) : H.N ≤ k * H.M := card_unknownsOf_le univ

theorem N_le_card (H : Hypergraph k) : H.N ≤ Fintype.card H.Unknown := card_le_univ _

/-- A sum over the unknowns of an edge can run over its places instead. -/
theorem sum_indicator_edgesAt {A : Type} [AddCommMonoid A] (f : H.Unknown → H.Edge → A) (e : H.Edge) :
    ∑ v, Set.indicator (H.edgesAt v) (f v) e = ∑ i, f (H.unknown e i) e := by
  classical
  have places : ({v | e ∈ H.edgesAt v} : Finset _) = univ.map ⟨H.unknown e, H.distinct e⟩ := by ext; simp
  simp only [Set.indicator_apply, mem_coe]
  rw [← sum_filter, places, sum_map]
  rfl

theorem sum_card_inter_edgesAt [DecidableEq H.Edge] (S : Finset H.Edge) : ∑ v, #(S ∩ H.edgesAt v) = k * #S := by
  have count (v : H.Unknown) : #(S ∩ H.edgesAt v) = ∑ e ∈ S, Set.indicator (H.edgesAt v) (fun _ => 1) e := by
    simp only [Set.indicator_apply, mem_coe]
    rw [← card_filter, filter_mem_eq_inter]
  simp only [count]
  rw [sum_comm]
  simp [sum_indicator_edgesAt (H := H) fun _ _ => 1, mul_comm]

theorem sum_card_edgesAt (H : Hypergraph k) : ∑ v, #(H.edgesAt v) = k * H.M := by
  classical
  simpa [M] using sum_card_inter_edgesAt (H := H) univ

/-- If the degree is bounded, there are `O(N)` edges. -/
theorem DegreeAtMost.mul_M_le (degree : H.DegreeAtMost D) : k * H.M ≤ D * H.N :=
  calc k * H.M = ∑ v ∈ H.unknownsOf univ, #(H.edgesAt v) := by
        rw [← sum_card_edgesAt]
        exact (sum_subset (subset_univ _) fun v _ unused =>
          card_eq_zero.2 (eq_empty_of_forall_notMem (by simpa using unused))).symm
    _ ≤ D * H.N := (sum_le_card_nsmul _ _ D fun v _ => degree v).trans_eq (mul_comm ..)

theorem Expands.mono {α β R R' : ℝ} (h : H.Expands α R) (factor : β ≤ α) (radius : R' ≤ R) : H.Expands β R' :=
  fun S small => (mul_le_mul_of_nonneg_right factor (Nat.cast_nonneg _)).trans (h S (small.trans radius))

@[simp] theorem M_triples {ι : Type} [Fintype ι] (pattern : ι → Fin 3 → Fin k) (distinct) :
    (H.triples pattern distinct).M = H.M * Fintype.card ι := Fintype.card_prod ..

end LinearLength.Hypergraph
