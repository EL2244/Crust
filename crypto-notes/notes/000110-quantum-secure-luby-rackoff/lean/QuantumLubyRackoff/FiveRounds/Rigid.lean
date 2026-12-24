import Mathlib

/-! # Rigid sets of entries

An entry `i` has the input `a i` to the second round and the input `c i` to the fourth. The real database links them only
through the output `a i + c i` of the middle round. A set of entries is rigid if these links fit together in just one way. -/

namespace QuantumLubyRackoff.Five
open Equiv Finset
variable {E G : Type} {a c : E → G} {I J : Finset E} {σ τ : Perm E}

theorem perm_mem (fixes : ∀ i ∉ I, σ i = i) {i : E} (hi : i ∈ I) : σ i ∈ I :=
  (Set.image_perm (s := I) fun j => not_imp_comm.1 (fixes j)).subset ⟨i, hi, rfl⟩

/-- Two ways of giving the same distinct values to the elements of `I` differ by a permutation of `I`. -/
theorem exists_perm [DecidableEq G] {a' : E → G} (distinct : Set.InjOn a I) (same : I.image a' = I.image a) :
    ∃ σ : Perm E, (∀ i ∉ I, σ i = i) ∧ ∀ i ∈ I, a (σ i) = a' i := by
  classical
  have first := distinct.bijOn_image
  have second : Set.BijOn a' I (a '' I) := by
    rw [← coe_image, ← same, coe_image]
    exact (card_image_iff.1 (same ▸ card_image_iff.2 distinct)).bijOn_image
  refine ⟨Perm.ofSubtype (second.equiv.trans first.equiv.symm), fun i hi => Perm.ofSubtype_apply_of_not_mem _ hi, fun i hi => ?_⟩
  rw [Perm.ofSubtype_apply_of_mem _ (mem_coe.2 hi)]
  exact congrArg Subtype.val (first.equiv.apply_symm_apply _)

variable [AddCommGroup G]

/-- Two permutations of the entries that keep every link, as in (11.1). -/
structure Rematching (a c : E → G) (I : Finset E) (σ τ : Perm E) : Prop where
  left : ∀ i ∉ I, σ i = i
  right : ∀ i ∉ I, τ i = i
  links : ∀ i, a (σ i) + c (τ i) = a i + c i

/-- The words `a i` are distinct, the words `c i` are distinct, and the only rematching is the trivial one. -/
structure Rigid (a c : E → G) (I : Finset E) : Prop where
  left : Set.InjOn a I
  right : Set.InjOn c I
  unique : ∀ {σ τ}, Rematching a c I σ τ → ∀ i, σ i = i ∧ τ i = i

theorem rigid_empty : Rigid a c ∅ := ⟨by simp, by simp, fun h i => ⟨h.left i (by simp), h.right i (by simp)⟩⟩

theorem Rigid.symm (h : Rigid a c I) : Rigid c a I :=
  ⟨h.right, h.left, fun re i => (h.unique ⟨re.right, re.left, fun i => by rw [add_comm, re.links, add_comm]⟩ i).symm⟩

/-- Rigidity passes to subsets, and depends only on the words `a i` and `c i`. -/
theorem Rigid.of_perm (h : Rigid a c I) (π : Perm E) (ha : ∀ i, a (π i) = a i) (hc : ∀ i, c (π i) = c i)
    (maps : ∀ i ∈ J, π i ∈ I) : Rigid a c J where
  left i hi j hj same := π.injective (h.left (maps i hi) (maps j hj) (by rwa [ha, ha]))
  right i hi j hj same := π.injective (h.right (maps i hi) (maps j hj) (by rwa [hc, hc]))
  unique {σ τ} re i := by
    have outside (i : E) (hi : i ∉ I) : π.symm i ∉ J := fun hJ => hi (by simpa using maps _ hJ)
    have moved : Rematching a c I (π.symm.trans (σ.trans π)) (π.symm.trans (τ.trans π)) :=
      ⟨fun i hi => by simp [re.left _ (outside i hi)], fun i hi => by simp [re.right _ (outside i hi)],
        π.surjective.forall.2 fun i => by simpa [ha, hc] using re.links i⟩
    simpa using h.unique moved (π i)

theorem Rigid.mono (h : Rigid a c I) (sub : J ⊆ I) : Rigid a c J := h.of_perm (.refl E) (fun _ => rfl) (fun _ => rfl) sub

/-- The two sets of words and the links determine which words belong to which entry. -/
theorem Rigid.eq_of_links [DecidableEq G] (h : Rigid a c I) {a' c' : E → G} (ha : I.image a' = I.image a)
    (hc : I.image c' = I.image c) (links : ∀ i ∈ I, a' i + c' i = a i + c i) {i : E} (hi : i ∈ I) :
    a' i = a i ∧ c' i = c i := by
  obtain ⟨σ, σ_outside, σ_inside⟩ := exists_perm h.left ha
  obtain ⟨τ, τ_outside, τ_inside⟩ := exists_perm h.right hc
  have re : Rematching a c I σ τ := ⟨σ_outside, τ_outside, fun j => by
    by_cases hj : j ∈ I
    · rw [σ_inside j hj, τ_inside j hj, links j hj]
    · rw [σ_outside j hj, τ_outside j hj]⟩
  rw [← σ_inside i hi, ← τ_inside i hi, (h.unique re i).1, (h.unique re i).2]
  exact ⟨rfl, rfl⟩

/-- Without collisions, the two permutations of a rematching move the same entries. -/
theorem Rematching.fixes_iff (re : Rematching a c I σ τ) (ha : Set.InjOn a I) (hc : Set.InjOn c I) (i : E) :
    σ i = i ↔ τ i = i := by
  by_cases hi : i ∈ I
  · exact ⟨fun fixed => hc (perm_mem re.right hi) hi (by simpa [fixed] using re.links i),
      fun fixed => ha (perm_mem re.left hi) hi (by simpa [fixed] using re.links i)⟩
  · exact iff_of_true (re.left i hi) (re.right i hi)

end QuantumLubyRackoff.Five
