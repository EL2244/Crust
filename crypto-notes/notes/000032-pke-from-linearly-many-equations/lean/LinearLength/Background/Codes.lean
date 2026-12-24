import LinearLength.Definitions.Scheme
import Shared.Algebra.Codes.Basic
import Shared.LinearAlgebra.Subspaces

/-! # Restrictions of a code, and information sets -/

noncomputable section

namespace LinearLength
open Finset LinearCode
open Tanner (TakesAllValues)

variable {E F : Type} [Field F] {T T' : LinearCode F E} {S U : Finset E} {β w : E → F}

theorem indicator_one_mul (S : Finset E) (β : E → F) : Set.indicator (S : Set E) 1 * β = Set.indicator S β :=
  funext fun e => by by_cases h : e ∈ S <;> simp [h]

theorem mem_restricted : w ∈ restricted T S ↔ ∃ β ∈ T, Set.indicator S β = w := by
  simp [restricted, indicator_one_mul]

theorem indicator_mem_restricted (h : β ∈ T) : Set.indicator S β ∈ restricted T S := mem_restricted.2 ⟨β, h, rfl⟩

theorem restricted_le_iff : restricted T S ≤ T' ↔ ∀ β ∈ T, Set.indicator S β ∈ T' :=
  ⟨fun h _ hβ => h (indicator_mem_restricted hβ), fun h _ hw =>
    let ⟨β, hβ, same⟩ := mem_restricted.1 hw
    same ▸ h β hβ⟩

theorem restricted_span (s : Set (E → F)) :
    restricted (Submodule.span F s) S = Submodule.span F (Set.indicator S '' s) := by
  rw [restricted, Submodule.map_span]
  exact congrArg (fun f => Submodule.span F (f '' s)) (funext (indicator_one_mul S))

theorem restricted_mono (h : T ≤ T') : restricted T S ≤ restricted T' S := Submodule.map_mono h

theorem restricted_restricted (h : S ⊆ U) : restricted (restricted T U) S = restricted T S := by
  ext w
  simp [mem_restricted, Set.indicator_indicator, Set.inter_eq_left.2 (coe_subset.2 h)]

variable [Fintype E]

theorem dim_restricted_add_dim_vanishingOn (T : LinearCode F E) (S : Finset E) :
    (restricted T S).dim + (T.vanishingOn S).dim = T.dim := by
  have kernel : T.vanishingOn S = T ⊓ LinearMap.ker (LinearMap.mulLeft F (Set.indicator S 1)) := by
    ext β
    simp [mem_vanishingOn, indicator_one_mul, funext_iff]
  rw [kernel]
  exact Submodule.finrank_map_add_finrank_inf_ker ..

/-- Setting coordinates to zero has the same effect on the dimension as deleting them. -/
theorem dim_restricted (T : LinearCode F E) (S : Finset E) :
    (restricted T S).dim = (T.restrict (Subtype.val : S → E)).dim := by
  have deleted := T.dim_restrict_add_dim_vanishingOn (Subtype.val : S → E)
  rw [show Set.range (Subtype.val : S → E) = S from Subtype.range_coe] at deleted
  have := dim_restricted_add_dim_vanishingOn T S
  omega

theorem dim_restricted_le_dim (T : LinearCode F E) (S : Finset E) : (restricted T S).dim ≤ T.dim :=
  Nat.le.intro (dim_restricted_add_dim_vanishingOn T S)

theorem dim_restricted_le_card (T : LinearCode F E) (S : Finset E) : (restricted T S).dim ≤ #S :=
  (dim_restricted T S).trans_le ((dim_le_card _).trans_eq (Fintype.card_coe S))

theorem dim_restricted_of_takesAllValues (all : TakesAllValues T S) : (restricted T S).dim = #S := by
  classical
  have everything : T.restrict (Subtype.val : S → E) = ⊤ := Submodule.eq_top_iff'.2 fun φ => by
    obtain ⟨β, hβ, agree⟩ := all fun e => if h : e ∈ S then φ ⟨e, h⟩ else 0
    exact mem_restrict.2 ⟨β, hβ, funext fun e => (agree e e.2).trans (dite_eq_left e.2)⟩
  rw [dim_restricted, everything, dim, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- A codeword that vanishes on `S` but not at `e` lets us choose the value at `e` as well. -/
theorem takesAllValues_insert {E : Type} [DecidableEq E] {T : LinearCode F E} {S : Finset E} {β : E → F} {e : E}
    (all : TakesAllValues T S) (hβ : β ∈ T) (zero : ∀ x ∈ S, β x = 0) (ne : β e ≠ 0) :
    TakesAllValues T (insert e S : Finset E) := fun φ => by
  obtain ⟨f, hf, agree⟩ := all φ
  refine ⟨f + ((φ e - f e) / β e) • β, T.add_mem hf (T.smul_mem _ hβ), fun x hx => ?_⟩
  obtain rfl | hx := mem_insert.1 hx
  · simp [div_mul_cancel₀ _ ne]
  · simp [zero x hx, agree x hx]

/-- Inside `S` there is an **information set**: the values of a codeword there are arbitrary, and they determine its
values on `S`. -/
theorem exists_information_set (T : LinearCode F E) (S : Finset E) :
    ∃ I ⊆ S, #I = (restricted T S).dim ∧ TakesAllValues T I ∧ ∀ β ∈ T, (∀ e ∈ I, β e = 0) → ∀ e ∈ S, β e = 0 := by
  classical
  obtain ⟨I, good, largest⟩ := exists_max_image {I : Finset E | I ⊆ S ∧ TakesAllValues T I} card
    ⟨∅, mem_filter.2 ⟨mem_univ _, empty_subset S, fun _ => ⟨0, T.zero_mem, by simp⟩⟩⟩
  simp only [mem_filter, mem_univ, true_and] at good largest
  -- A codeword that vanished on `I` but not at `e` would let us add `e` to `I`.
  have determines (β) (hβ : β ∈ T) (zero : ∀ e ∈ I, β e = 0) (e) (he : e ∈ S) : β e = 0 := by
    by_contra ne
    have larger := largest (insert e I) ⟨insert_subset he good.1, takesAllValues_insert good.2 hβ zero ne⟩
    rw [card_insert_of_notMem fun mem => ne (zero e mem)] at larger
    omega
  have same : T.vanishingOn I = T.vanishingOn S :=
    le_antisymm (fun β hβ => ⟨hβ.1, determines β hβ.1 hβ.2⟩) fun β hβ => ⟨hβ.1, fun e he => hβ.2 e (good.1 he)⟩
  have onI := dim_restricted_add_dim_vanishingOn T I
  have onS := dim_restricted_add_dim_vanishingOn T S
  rw [same, dim_restricted_of_takesAllValues good.2] at onI
  exact ⟨I, good.1, by omega, good.2, determines⟩

@[simp] theorem restricted_univ (T : LinearCode F E) : restricted T univ = T := by
  ext w
  simp [mem_restricted]

/-- A code of dimension `d` has a word with at least `d` nonzero coordinates. -/
theorem exists_heavy_word [DecidableEq F] (T : LinearCode F E) : ∃ β ∈ T, T.dim ≤ #{e | β e ≠ 0} := by
  obtain ⟨I, -, size, all, -⟩ := exists_information_set T univ
  obtain ⟨β, hβ, ones⟩ := all 1
  rw [restricted_univ] at size
  exact ⟨β, hβ, size ▸ card_le_card fun e he => by simp [ones e he]⟩

/-- Every code is spanned by the rows of a square matrix. -/
theorem exists_generators (T : LinearCode F E) : ∃ G : E → E → F, Submodule.span F (Set.range G) = T := by
  classical
  obtain ⟨I, -, -, all, determines⟩ := exists_information_set T univ
  choose G mem unit using fun e : E => all (Pi.single e 1)
  refine ⟨G, le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 mem)) fun β hβ => ?_⟩
  refine (Submodule.mem_span_range_iff_exists_fun F).2 ⟨β, sub_eq_zero.1 (funext fun e => ?_)⟩
  refine determines _ (T.sub_mem (T.sum_mem fun e _ => T.smul_mem _ (mem e)) hβ) (fun e he => ?_) e (mem_univ e)
  simp [unit _ e he, Pi.single_apply]

end LinearLength
