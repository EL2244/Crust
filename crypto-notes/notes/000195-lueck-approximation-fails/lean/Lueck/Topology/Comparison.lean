import Lueck.Topology.SmallChains

/-!
# Singular homology is simplicial homology

A complex is put together from its closed faces, and a model of it is put together in the same pattern from contractible
open sets. All these pieces are acyclic, so the chains of the complex have the same homology as the small chains of the
model.
-/

noncomputable section

open Finsupp

namespace Lueck

open DeltaSet

variable {V : Type} {K : AbstractSimplicialComplex V} {height : V → ℕ}

/-- A closed face is acyclic, being the cone from its lowest vertex. -/
theorem acyclic_face (k : Type) [Field k] {s : Finset V} (hs : s ∈ K) (distinct : Set.InjOn height s) :
    (ordered K height).AcyclicOn k fun _ => {σ | Set.range σ.1 ⊆ s} := by
  classical
  obtain ⟨v, hv, lowest⟩ := s.exists_min_image height (K.isRelLowerSet_faces hs).1
  -- A list of vertices as a chain, which is zero unless the list is a simplex.
  let chain {n} (τ : Fin (n + 1) → V) : (ordered K height).Simplex n →₀ k :=
    if h : StrictMono (height ∘ τ) ∧ Spans K (.range τ) then single ⟨τ, h⟩ 1 else 0
  have chain_val {n} (σ : (ordered K height).Simplex n) : chain σ.1 = single σ 1 := dite_eq_left σ.2
  have repeated {n} {τ : Fin (n + 1) → V} (h : τ 0 = v) : chain (Fin.cons v τ) = 0 :=
    dite_eq_right fun valid => by simpa [h] using valid.1 (Fin.succ_pos 0)
  have faces {n} (σ : (ordered K height).Simplex n) (inside : Set.range σ.1 ⊆ s) :
      (ordered K height).boundary k n (chain (Fin.cons v σ.1)) =
        ∑ i : Fin (n + 2), (-1 : k) ^ i.val • chain (Fin.cons v σ.1 ∘ i.succAbove) := by
    by_cases first : σ.1 0 = v
    · obtain _ | n := n
      · have (i : Fin 2) : Fin.cons v σ.1 ∘ i.succAbove = σ.1 := by ext j; fin_cases i <;> fin_cases j <;> simp [first]
        simp [repeated first, this]
      · have (i : Fin (n + 1)) := repeated (τ := i.succ.removeNth σ.1) (by simpa [Fin.removeNth] using first)
        have same : Fin.cons v (Fin.tail σ.1) = σ.1 := first ▸ Fin.cons_self_tail σ.1
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.cons_comp_succ_succAbove]
        simp [repeated first, this, same]
    · have below : height v < height (σ.1 0) :=
        (lowest _ (inside ⟨0, rfl⟩)).lt_of_ne' fun e => first (distinct (inside ⟨0, rfl⟩) hv e)
      let τ : (ordered K height).Simplex (n + 1) := ⟨Fin.cons v σ.1,
        Fin.comp_cons height v σ.1 ▸ σ.2.1.vecCons below, s, hs, by simpa [Set.insert_subset_iff, hv] using inside⟩
      rw [chain_val τ, boundary_single]
      simp only [← chain_val, τ]
  let apex : (ordered K height).Simplex 0 := ⟨fun _ => v, Subsingleton.strictMono (α := Fin 1) _, s, hs, by simpa⟩
  let cone (n) := linearCombination k fun σ : (ordered K height).Simplex n => chain (Fin.cons v σ.1)
  refine ⟨⟨apex, by simpa [apex]⟩, fun n z hz cycle => ⟨cone n z, map_mem_of_supported _ hz fun σ inside => ?_, ?_⟩⟩
  · simp only [cone, chain, linearCombination_single, one_smul]
    split_ifs
    exacts [single_mem_supported _ _ (by simpa [Set.insert_subset_iff, hv] using inside), zero_mem _]
  obtain _ | n := n
  · have := map_mem_of_supported (W := ⊥) ((ordered K height).boundary k 0 ∘ₗ cone 0 - .id +
        ((ordered K height).augmentation k).smulRight (single apex 1)) hz fun σ inside => by
      have : Fin.cons v σ.1 ∘ Fin.succAbove 1 = apex.1 := by ext j; fin_cases j; rfl
      simp [cone, faces σ inside, augmentation, this, chain_val]
    simpa [LinearMap.mem_ker.1 cycle, sub_eq_zero] using this
  · have := map_mem_of_supported (W := ⊥) ((ordered K height).boundary k (n + 1) ∘ₗ cone (n + 1) - .id +
        cone n ∘ₗ (ordered K height).boundary k n) hz fun σ inside => by
      have face (i : Fin (n + 2)) : i.removeNth σ.1 = σ.1 ∘ i.succAbove := rfl
      simp [cone, faces σ inside, (ordered K height).boundary_single, Fin.sum_univ_succ (n := n + 2), chain_val,
        pow_succ, face]
    simpa [LinearMap.mem_ker.1 cycle, sub_eq_zero] using this

variable (K) in
/-- The faces of a complex, as sets. -/
abbrev Face : Type := {t : Set V // t.Nonempty ∧ Spans K t}

theorem Face.exists_mem (t : Face K) : ∃ s ∈ K, (s : Set V) = t := by
  obtain ⟨t, nonempty, s, hs, le⟩ := t
  lift t to Finset V using s.finite_toSet.subset le
  exact ⟨t, (K.isRelLowerSet_faces hs).2 (Finset.coe_subset.1 le) nonempty, rfl⟩

/-- The complex, divided into its closed faces. -/
def closedFaces (distinct : ∀ s ∈ K, Set.InjOn height s) (k : Type) [Field k] :
    (ordered K height).Carrier k (Face K) where
  span σ := ⟨.range σ.1, Set.range_nonempty _, σ.2.2⟩
  span_face i σ := Set.range_comp_subset_range i.succAbove σ.1
  acyclic t := by
    obtain ⟨s, hs, e⟩ := t.exists_mem
    simpa only [e] using! acyclic_face k hs (distinct s hs)

/-- The small simplices of a model, divided according to the open sets in which they lie. -/
def Model.openSets {X : Type} [TopologicalSpace X] (m : Model K X) (k : Type) [Field k] :
    (small fun s : K => {x | m.carrier x ⊆ s.1}).Carrier k (Face K) where
  span σ := ⟨⋃ t, m.carrier (σ.1 t),
    Set.nonempty_iUnion.2 ⟨stdSimplex.vertex 0, (K.isRelLowerSet_faces (m.carrier_mem _)).1⟩,
    σ.2.elim fun s inside => ⟨s, s.2, Set.iUnion_subset fun t => Finset.coe_subset.2 (inside t)⟩⟩
  span_face i σ := iSup_comp_le (fun t => (m.carrier (σ.1 t) : Set V)) (stdSimplex.map i.succAbove)
  acyclic t := by
    obtain ⟨s, hs, e⟩ := t.exists_mem
    have := m.contractible s hs
    let f : Hom (singular {x | m.carrier x ⊆ s}) (small fun s : K => {x | m.carrier x ⊆ s.1}) :=
      ⟨fun _ σ => ⟨⟨fun t => σ t, by fun_prop⟩, ⟨s, hs⟩, fun t => (σ t).2⟩, fun _ _ _ => rfl⟩
    convert (acyclic_singular _ k).range f fun _ _ _ h => ContinuousMap.ext fun t => Subtype.ext (congrArg (·.1 t) h)
      using 2
    ext σ
    simp only [Set.mem_ofPred_eq, ← Subtype.coe_le_coe, ← e, Set.iUnion_subset_iff, Finset.coe_subset]
    exact ⟨fun inside => ⟨⟨fun t => ⟨σ.1 t, inside t⟩, by fun_prop⟩, rfl⟩, by rintro ⟨τ, rfl⟩ t; exact (τ t).2⟩

/-- **Singular homology is simplicial homology.** -/
theorem Model.betti_eq {X : TopCat.{0}} (m : Model K X) {height : V → ℕ} (distinct : ∀ s ∈ K, Set.InjOn height s)
    (k : Type) [Field k] (n : ℕ) : betti k n X = (ordered K height).betti k n := by
  rw [betti_eq_singular, (closedFaces distinct k).betti_eq (m.openSets k),
    betti_small (fun s : K => m.isOpen s s.2) fun x => ⟨⟨_, m.carrier_mem x⟩, Finset.Subset.refl (m.carrier x)⟩]

end Lueck
