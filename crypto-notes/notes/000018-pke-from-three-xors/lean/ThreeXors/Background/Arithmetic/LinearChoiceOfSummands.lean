import Mathlib
import Foundations.Math.Linear
import Foundations.Extra

/-! An element of a finite sum of linear images of subspaces over F2 can be decomposed linearly. The linear map
`route` returns one member of each subspace (`route_mem`), and the images of these members add up to the element
(`sum_route`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Shift

variable {D M M' : Type} [AddCommGroup M] [Module F2 M] [AddCommGroup M'] [Module F2 M']
  (s : Finset D) (Sp : D → Submodule F2 M) (emb : D → M →ₗ[F2] M')

/-- The summands of an element of a sum of subspaces can be chosen as a linear function of that element, by a right
inverse of the map that adds them up. -/
theorem exists_route : ∃ r : M' →ₗ[F2] D → M, (∀ f d, r f d ∈ Sp d) ∧ (∀ f, ∀ d ∉ s, r f d = 0) ∧
    ∀ f ∈ ⨆ d ∈ s, (Sp d).map (emb d), ∑ d ∈ s, emb d (r f d) = f := by
  classical
  let P : Submodule F2 (D → M) := .pi Set.univ fun d => if d ∈ s then Sp d else ⊥
  let T : P →ₗ[F2] M' := (∑ d ∈ s, emb d ∘ₗ LinearMap.proj d).domRestrict P
  have hT (v : P) : T v = ∑ d ∈ s, emb d (v.1 d) := by simp [T]
  obtain ⟨g, hg⟩ := exists_apply_eq_of_mem_range T
  refine ⟨P.subtype ∘ₗ g, fun f d => ?_, fun f d hd => by simpa [hd] using (g f).2 d trivial, fun f hf => ?_⟩
  · have := (g f).2 d trivial
    by_cases hd : d ∈ s
    · simpa [hd] using this
    · have zero : (g f).1 d = 0 := by simpa [hd] using this
      exact (show (P.subtype ∘ₗ g) f d = 0 from zero) ▸ zero_mem _
  · refine (hT _).symm.trans (hg f ((iSup₂_le fun d hd => ?_ : _ ≤ LinearMap.range T) hf))
    rintro _ ⟨m, hm, rfl⟩
    refine ⟨⟨Pi.single d m, fun d' _ => ?_⟩, (hT _).trans ?_⟩
    · by_cases e : d' = d
      · simpa [e, hd] using hm
      · simp [e]
    · exact (Finset.sum_eq_single_of_mem d hd fun d' _ e => by simp [e]).trans (by simp)

/-- A linear way to distribute a vector among the spaces `Sp d`, for d in s. It returns one element of each space, and
their images under `emb d` add up to the vector whenever that is possible. -/
noncomputable def route : M' →ₗ[F2] D → M := (exists_route s Sp emb).choose

/-- Each summand lies in its space, whatever the vector is. -/
theorem route_mem (f : M') (d : D) : route s Sp emb f d ∈ Sp d := (exists_route s Sp emb).choose_spec.1 f d

variable {s Sp emb}

/-- For a vector in the sum of the images, the summands add up to it. -/
theorem sum_route {f : M'} (hf : f ∈ ⨆ d ∈ s, (Sp d).map (emb d)) : ∑ d ∈ s, emb d (route s Sp emb f d) = f :=
  (exists_route s Sp emb).choose_spec.2.2 f hf

/-- A single term lies in the sum of the images. -/
theorem emb_mem_iSup {d : D} (hd : d ∈ s) {m : M} (hm : m ∈ Sp d) : emb d m ∈ ⨆ d ∈ s, (Sp d).map (emb d) :=
  (le_iSup₂ (f := fun d (_ : d ∈ s) => (Sp d).map (emb d)) d hd) ⟨m, hm, rfl⟩

end Pke.IndependentFactors.Shift
