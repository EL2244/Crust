import ThreeQueryLCC.Constructions.Checks

/-!
# Direct sums and repetition (Section 12.1)

Place `t` codewords end to end and repeat every position `R` times. This multiplies the dimension by `t`, and a
corrector can send each query to a random repetition. Any positions that are left over hold further repetitions, where
the paper has zeros.
-/

namespace ThreeQueryLCC.Constructions

open Function
open Fintype (card)

theorem HasChecks.exists_repeat {F ι : Type} [Field F] [Fintype ι] [Nonempty ι] {C : LinearCode F ι} {q M t R n : ℕ}
    (h : HasChecks q M (C : Set (ι → F))) (ht : 0 < t) (hR : 0 < R) (fits : t * card ι * R ≤ n) :
    ∃ C' : LinearCode F (Fin n), C'.dim = t * C.dim ∧ HasChecks q (M * R) (C' : Set (Fin n → F)) := by
  obtain ⟨place⟩ : Nonempty ((Fin t × ι) × Fin R ↪ Fin n) := Embedding.nonempty_of_card_le (by simpa using fits)
  obtain ⟨source, source_place⟩ : ∃ source : Fin n → Fin t × ι, ∀ p, source (place p) = p.1 :=
    have : Nonempty ((Fin t × ι) × Fin R) := ⟨(⟨0, ht⟩, Classical.arbitrary ι), ⟨0, hR⟩⟩
    ⟨fun p => (invFun place p).1, fun p => congrArg Prod.fst (leftInverse_invFun place.injective p)⟩
  let encode : (Fin t → C) →ₗ[F] Fin n → F :=
    { toFun x p := (x (source p).1).1 (source p).2
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have read (x b i r) : encode x (place ((b, i), r)) = (x b).1 i :=
    congrArg (fun s : Fin t × ι => (x s.1).1 s.2) (source_place _)
  have injective : Injective encode := fun x x' eq => by
    ext b i
    rw [← read x b i ⟨0, hR⟩, eq, read]
  refine ⟨LinearMap.range encode, ?_, fun p => ?_⟩
  · exact (LinearMap.finrank_range_of_inj injective).trans (by simp [Module.finrank_pi_fintype])
  obtain ⟨Ω, _, query, many, spread, determines⟩ := h (source p).2
  refine ⟨Ω × Fin R, inferInstance, fun h ω => place (((source p).1, query h ω.1), ω.2),
    by simpa using Nat.mul_le_mul_right R many, fun h ω ω' eq => ?_, ?_⟩
  · simpa [(spread h).eq_iff, Prod.ext_iff] using place.injective eq
  · rintro ω _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ agree
    simp only [read] at agree
    exact determines ω.1 _ (x _).2 _ (x' _).2 agree

end ThreeQueryLCC.Constructions
