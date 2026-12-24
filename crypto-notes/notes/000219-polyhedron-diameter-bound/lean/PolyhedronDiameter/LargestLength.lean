import PolyhedronDiameter.Minors
import PolyhedronDiameter.Statements

/-!
# The function F

F(d, n) is a true maximum, and it bounds the length of every layer system of rank at most `d` that has at most `n` elements
in its support, whatever these elements are called.
-/

namespace PolyhedronDiameter
open Finset

variable {V V' : Type*} [DecidableEq V] [DecidableEq V'] {𝒦 : List (Family V)} {d n : ℕ}

/-- Every term of a layer system has a maximal face of its own, so no term is repeated. -/
theorem IsLayerSystem.nodup (system : IsLayerSystem 𝒦) : 𝒦.Nodup :=
  system.maximal_once.imp_of_mem fun hK _ once e => by
    obtain ⟨T, hT⟩ := exists_maximal ⟨∅, (system.convex.isComplex _ hK).empty_mem⟩
    exact once T hT (e ▸ hT)

theorem largest_length : LargestLength := fun d n => by
  have bounded : BddAbove (lengths d n) :=
    ⟨Fintype.card (Family (Fin n)), fun _ ⟨_, system, _, e⟩ => e ▸ system.nodup.length_le_card⟩
  have zero : 0 ∈ lengths d n := ⟨[], ⟨⟨by simp, by simp⟩, .nil⟩, by simp [RankAtMost], rfl⟩
  exact ⟨Nat.sSup_mem ⟨0, zero⟩ bounded, fun _ => le_csSup bounded⟩

/-- A single complex is a layer system. -/
theorem F_pos (d n : ℕ) : 0 < F d n := by
  have complex : IsComplex ({∅} : Family (Fin n)) := ⟨by simp, fun _ _ le hT => by simp_all⟩
  exact (largest_length d n).2
    ⟨[{∅}], ⟨⟨by simpa, fun _ _ _ three => by simpa using three.length_le⟩, by simp⟩, by simp [RankAtMost], rfl⟩

/-- Without elements, the empty set is a maximal face of every term. -/
theorem F_zero_le (d : ℕ) : F d 0 ≤ 1 := by
  obtain ⟨𝒦, system, -, e⟩ := (largest_length d 0).1
  have maximal (K) (hK : K ∈ 𝒦) : Maximal (· ∈ K) ∅ := ⟨(system.convex.isComplex K hK).empty_mem, fun _ _ _ x => x.elim0⟩
  rw [← e]
  match 𝒦, system.maximal_once, maximal with
  | [], _, _ | [_], _, _ => simp
  | K :: K' :: _, .cons once _, maximal => exact (once K' (by simp) ∅ (maximal K (by simp)) (maximal K' (by simp))).elim

variable [Fintype V]

/-- Giving the elements of the support new and distinct names preserves a layer system. -/
theorem IsLayerSystem.rename (system : IsLayerSystem 𝒦) {g : Finset V → Finset V'}
    (order : ∀ S ∈ unionOf 𝒦, ∀ T, g S ⊆ g T ↔ S ⊆ T) (onto : ∀ T, ∀ U ⊆ g T, ∃ S ⊆ T, g S = U) :
    IsLayerSystem (𝒦.map (image g)) := by
  have mem {K T} (hK : K ∈ 𝒦) (hT : T ∈ unionOf 𝒦) (h : g T ∈ K.image g) : T ∈ K := by
    obtain ⟨S, hS, e⟩ := mem_image.1 h
    rwa [((order T hT S).1 e.ge).antisymm ((order S (subset_unionOf hK hS) T).1 e.le)]
  have maximal {K T} (hK : K ∈ 𝒦) (hT : T ∈ unionOf 𝒦) (h : Maximal (· ∈ K.image g) (g T)) : Maximal (· ∈ K) T :=
    ⟨mem hK hT h.1, fun U hU le => (order U (subset_unionOf hK hU) T).1 (h.2 (mem_image_of_mem g hU) ((order T hT U).2 le))⟩
  refine ⟨⟨fun _ term => ?_, fun _ _ _ renamed U hU => ?_⟩, List.pairwise_map.2 (system.maximal_once.imp_of_mem ?_)⟩
  · obtain ⟨K, hK, rfl⟩ := List.mem_map.1 term
    have complex := system.convex.isComplex K hK
    have down {U U'} (le : U ⊆ U') (h : U' ∈ K.image g) : U ∈ K.image g := by
      obtain ⟨T, hT, rfl⟩ := mem_image.1 h
      obtain ⟨S, sub, rfl⟩ := onto T U le
      exact mem_image_of_mem g (complex.subset_mem sub hT)
    exact ⟨down (empty_subset _) (mem_image_of_mem g complex.empty_mem), fun _ _ => down⟩
  · obtain ⟨K, K', K'', three, rfl, rfl, rfl⟩ := three_of_map renamed
    obtain ⟨T, hT, rfl⟩ := mem_image.1 (mem_inter.1 hU).1
    exact mem_image_of_mem g <| system.convex.between K K' K'' three <| mem_inter.2
      ⟨hT, mem (three.subset (by simp)) (subset_unionOf (three.subset (by simp)) hT) (mem_inter.1 hU).2⟩
  · intro K K' hK hK' once U h h'
    obtain ⟨T, hT, rfl⟩ := mem_image.1 h.1
    exact once T (maximal hK (subset_unionOf hK hT) h) (maximal hK' (subset_unionOf hK hT) h')

/-- A layer system may be regarded as one on its support. -/
theorem IsLayerSystem.length_le (system : IsLayerSystem 𝒦) (rank : RankAtMost (unionOf 𝒦) d)
    (few : #(support (unionOf 𝒦)) ≤ n) : 𝒦.length ≤ F d n := by
  obtain ⟨name⟩ : Nonempty (support (unionOf 𝒦) ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_coe, Fintype.card_fin])
  let g (T : Finset V) : Finset (Fin n) := (univ.filter fun x => x.1 ∈ T).map name
  have mem_g {T i} : i ∈ g T ↔ ∃ x, x.1 ∈ T ∧ name x = i := by simp only [g, mem_map, mem_filter, mem_univ, true_and]
  have name_mem {T x} : name x ∈ g T ↔ x.1 ∈ T := by simp only [mem_g, name.injective.eq_iff, exists_eq_right]
  refine (largest_length d n).2 ⟨𝒦.map (image g), system.rename (fun S hS T => ?_) fun T U le => ?_, ?_, List.length_map _⟩
  · obtain ⟨K, hK, face⟩ := mem_unionOf.1 hS
    refine ⟨fun le x hx => ?_, fun le i hi => mem_g.2 ((mem_g.1 hi).imp fun _ h => ⟨le h.1, h.2⟩)⟩
    have : x ∈ support (unionOf 𝒦) :=
      mem_support.2 (subset_unionOf hK ((system.convex.isComplex K hK).subset_mem (singleton_subset_iff.2 hx) face))
    exact (name_mem (x := ⟨x, this⟩)).1 (le (name_mem.2 hx))
  · refine ⟨{y ∈ T | ∀ x : support (unionOf 𝒦), x.1 = y → name x ∈ U}, filter_subset _ _, Subset.antisymm ?_ ?_⟩
    · intro i hi
      obtain ⟨x, hx, rfl⟩ := mem_g.1 hi
      exact (mem_filter.1 hx).2 x rfl
    · intro i hi
      obtain ⟨x, hx, rfl⟩ := mem_g.1 (le hi)
      exact name_mem.2 (mem_filter.2 ⟨hx, fun y e => Subtype.ext e ▸ hi⟩)
  · intro U hU
    obtain ⟨_, term, face⟩ := mem_unionOf.1 hU
    obtain ⟨K, hK, rfl⟩ := List.mem_map.1 term
    obtain ⟨T, hT, rfl⟩ := mem_image.1 face
    refine le_trans ?_ (rank T (subset_unionOf hK hT))
    rw [card_map]
    exact card_le_card_of_injOn Subtype.val (fun _ hx => (mem_filter.1 hx).2) Subtype.val_injective.injOn

end PolyhedronDiameter
