import LinearLength.Background.Codes
import LinearLength.Background.Hypergraph

/-!
# Dividing the unknowns into parts

Any hypergraph becomes partite if each unknown is replaced by one copy for each place in an edge. This can only lower
the degree and improve the expansion, and the multipliers remain multipliers.
-/

noncomputable section

namespace LinearLength.Hypergraph
open Finset

variable {k : ℕ} {H : Hypergraph k}

/-- In its place `i`, an edge uses the `i`th copy of its unknown. -/
abbrev splitByPlace (H : Hypergraph k) : Hypergraph k where
  Edge := H.Edge
  Unknown := H.Unknown × Fin k
  unknown e i := (H.unknown e i, i)
  distinct _ _ _ := congrArg Prod.snd

theorem isPartite_splitByPlace (H : Hypergraph k) : H.splitByPlace.IsPartite := fun _ _ _ _ => congrArg Prod.snd

theorem edgesAt_splitByPlace_subset (v : H.Unknown) (i : Fin k) : H.splitByPlace.edgesAt (v, i) ⊆ H.edgesAt v :=
  fun _ contains => mem_edgesAt.2 (((mem_edgesAt (H := H.splitByPlace)).1 contains).imp fun _ => congrArg Prod.fst)

theorem DegreeAtMost.splitByPlace {D : ℕ} (degree : H.DegreeAtMost D) : H.splitByPlace.DegreeAtMost D :=
  fun (v, i) => (card_le_card (edgesAt_splitByPlace_subset v i)).trans (degree v)

theorem Expands.splitByPlace {α R : ℝ} (expands : H.Expands α R) : H.splitByPlace.Expands α R := fun S small => by
  classical
  have copies : H.unknownsOf S ⊆ (H.splitByPlace.unknownsOf S).image Prod.fst := fun v contained => by
    obtain ⟨e, he, i, rfl⟩ := mem_unknownsOf.1 contained
    exact mem_image.2 ⟨_, (mem_unknownsOf (H := H.splitByPlace)).2 ⟨e, he, i, rfl⟩, rfl⟩
  exact (expands S small).trans (Nat.cast_le.2 ((card_le_card copies).trans card_image_le))

theorem HasMultipliers.splitByPlace {F : Type} [Field F] {T : LinearCode F H.Edge} {γ σ σ' : ℝ}
    (multipliers : H.HasMultipliers T γ σ) (room : k * σ ≤ σ') : H.splitByPlace.HasMultipliers T γ σ' where
  large := multipliers.large
  small := by
    have copy (v : H.Unknown) (i : Fin k) :
        (restricted T (H.splitByPlace.edgesAt (v, i))).dim ≤ (restricted T (H.edgesAt v)).dim := by
      rw [← restricted_restricted (edgesAt_splitByPlace_subset v i)]
      exact dim_restricted_le_dim ..
    calc _ ≤ ∑ v : H.Unknown × Fin k, ((restricted T (H.edgesAt v.1)).dim : ℝ) :=
          sum_le_sum fun v _ => Nat.cast_le.2 (copy v.1 v.2)
      _ = k * ∑ v, ((restricted T (H.edgesAt v)).dim : ℝ) := by simp [Fintype.sum_prod_type, mul_sum]
      _ ≤ k * σ * H.M := mul_assoc (k : ℝ) σ _ ▸ mul_le_mul_of_nonneg_left multipliers.small k.cast_nonneg
      _ ≤ σ' * H.M := mul_le_mul_of_nonneg_right room H.M.cast_nonneg

end LinearLength.Hypergraph
