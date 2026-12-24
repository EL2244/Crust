import PolyhedronDiameter.Polyhedra.Inequalities

/-!
# One inequality for each facet

A textbook fact: the number of facets of a polyhedron is the least number of inequalities that cut it out of its affine
hull.
-/

namespace PolyhedronDiameter
open Finset Module

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Set E}

/-- No inequality can be left out: each of them is the only one to exclude some point of the affine hull. -/
def Inequalities.Irredundant (I : Inequalities Q V) : Prop :=
  ∀ x, ∃ q ∈ affineSpan ℝ Q, I.β x < I.a x q ∧ ∀ y ≠ x, I.a y q ≤ I.β y

/-- A smallest set of inequalities that suffices is irredundant. -/
theorem IsPolyhedron.exists_irredundant (hQ : IsPolyhedron Q) :
    ∃ (V : Type) (_ : Fintype V) (I : Inequalities Q V), I.Irredundant := by
  obtain ⟨k, a, β, eq⟩ := hQ
  have mem {p} : p ∈ Q ↔ ∀ x, a x p ≤ β x := Set.ext_iff.1 eq p
  obtain ⟨T, enough, fewest⟩ := (measure fun T : Finset (Fin k) => #T).wf.has_min
    {T | ∀ p ∈ affineSpan ℝ Q, (∀ x ∈ T, a x p ≤ β x) → p ∈ Q} ⟨univ, fun _ _ all => mem.2 fun x => all x (mem_univ x)⟩
  refine ⟨T, inferInstance, ⟨fun x => a x, fun x => β x, fun hp x => mem.1 hp x,
    fun hp all => enough _ hp fun x hx => all ⟨x, hx⟩⟩, fun x => by_contra fun redundant => ?_⟩
  refine fewest (T.erase x) (fun p hp others => enough p hp fun y hy => ?_) (card_erase_lt_of_mem x.2)
  obtain rfl | ne := eq_or_ne y x
  · exact not_lt.1 fun out =>
      redundant ⟨p, hp, out, fun y ne => others y (mem_erase.2 ⟨Subtype.coe_ne_coe.2 ne, y.2⟩)⟩
  · exact others y (mem_erase.2 ⟨ne, hy⟩)

namespace Inequalities
variable [Fintype V] {I : Inequalities Q V}

theorem Irredundant.exists_interior (irredundant : I.Irredundant) (ne : Q.Nonempty) : ∃ z ∈ Q, ∀ x, I.a x z < I.β x := by
  obtain ⟨z, hz, whole⟩ := I.exists_eq_face (.refl Q) ne
  refine ⟨z, hz, fun x => (I.valid hz x).lt_of_ne fun tight => ?_⟩
  -- An inequality that is tight on all of `Q` is tight on its affine hull.
  obtain ⟨q, hq, out, -⟩ := irredundant x
  have keeps := vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hq (mem_affineSpan ℝ hz)
  rw [whole, I.vectorSpan_face hz, vsub_eq_sub] at keeps
  linarith [(I.mem_along.1 keeps).2 x (I.mem_tight.2 tight), map_sub (I.a x) q z]

/-- On the way from an interior point to a point that only `x` excludes, there is a point where only `x` is tight. -/
theorem Irredundant.exists_tight_eq (irredundant : I.Irredundant) (x : V) : ∃ w ∈ Q, I.tight w = {x} := by
  obtain ⟨q, hq, out, others⟩ := irredundant x
  obtain ⟨z, hz, interior⟩ := irredundant.exists_interior ((affineSpan_nonempty ℝ).1 ⟨q, hq⟩)
  have direction : q - z ∈ vectorSpan ℝ Q := vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hq (mem_affineSpan ℝ hz)
  have rises : 0 < I.a x q - I.a x z := by linarith [interior x]
  obtain ⟨s, pos, lt, reached⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ s * (I.a x q - I.a x z) = I.β x - I.a x z :=
    ⟨_, div_pos (sub_pos.2 (interior x)) rises, (div_lt_one rises).2 (by linarith), div_mul_cancel₀ _ rises.ne'⟩
  have tight : I.a x (z + s • (q - z)) = I.β x := by rw [apply_move, map_sub, reached, add_sub_cancel]
  have slack (y) (ne : y ≠ x) : I.a y (z + s • (q - z)) < I.β y := by
    rw [apply_move, map_sub]
    linarith [mul_le_mul_of_nonneg_left (others y ne) pos.le, mul_lt_mul_of_pos_left (interior y) (sub_pos.2 lt)]
  refine ⟨_, I.move_mem (s := s) hz direction fun y => ?_,
    eq_singleton_iff_unique_mem.2 ⟨I.mem_tight.2 tight, fun y hy => by_contra fun ne => (slack y ne).ne (I.mem_tight.1 hy)⟩⟩
  obtain rfl | ne := eq_or_ne y x
  exacts [tight.le, (slack y ne).le]

variable [FiniteDimensional ℝ E]

/-- Irredundant inequalities define different facets. -/
theorem Irredundant.card_le_facets (irredundant : I.Irredundant) : Fintype.card V ≤ (facets Q).encard := by
  classical
  choose w hw only using irredundant.exists_tight_eq
  have facet (x : V) : I.face {x} ∈ facets Q := by
    obtain ⟨z, hz, interior⟩ := irredundant.exists_interior ⟨_, hw x⟩
    refine ⟨I.isExposed_face _, ⟨_, hw x, (only x).ge⟩, ?_⟩
    rw [dim, ← only x, I.vectorSpan_face (hw x), only x]
    refine I.finrank_along_singleton (vsub_mem_vectorSpan ℝ (hw x) hz) ?_
    rw [vsub_eq_sub, map_sub, I.mem_tight.1 ((only x).ge (mem_singleton_self x))]
    exact (sub_pos.2 (interior x)).ne'
  have different : Function.Injective fun x => I.face {x} := fun x y same => by
    have : w y ∈ I.face {x} := same.ge ⟨hw y, (only y).ge⟩
    simpa [only] using this.2
  simpa using Set.encard_le_encard_of_injOn (s := Set.univ) (fun x _ => facet x) different.injOn

/-- Conversely, every facet is defined by one of the inequalities. -/
theorem facets_le_card (I : Inequalities Q V) : (facets Q).encard ≤ Fintype.card V := by
  classical
  suffices facets Q ⊆ (fun x => I.face {x}) '' Set.univ by
    simpa using (Set.encard_le_encard this).trans (Set.encard_image_le _ _)
  rintro S ⟨face, ne, dimension⟩
  obtain ⟨z, hz, rfl⟩ := I.exists_eq_face face ne
  rw [dim, I.vectorSpan_face hz.1] at dimension
  obtain ⟨e, he, x, hx, blocks⟩ : ∃ e ∈ vectorSpan ℝ Q, ∃ x ∈ I.tight z, I.a x e ≠ 0 := by
    by_contra! none
    have : dim Q ≤ finrank ℝ (I.along (I.tight z)) := Submodule.finrank_mono fun e he => I.mem_along.2 ⟨he, none e he⟩
    omega
  have sub := singleton_subset_iff.2 hx
  have same : I.along (I.tight z) = I.along {x} :=
    Submodule.eq_of_le_of_finrank_eq (I.along_anti sub) (by have := I.finrank_along_singleton he blocks; omega)
  refine ⟨x, trivial, Set.ext fun p => ⟨fun hp => ⟨hp.1, ?_⟩, fun hp => ⟨hp.1, sub.trans hp.2⟩⟩⟩
  simpa using I.tight_move Subset.rfl (same.ge (I.sub_mem_along hp ⟨hz.1, sub⟩)) 1

end Inequalities

/-- **A polyhedron with at most `n` facets is cut out of its affine hull by at most `n` inequalities.** -/
theorem IsPolyhedron.exists_inequalities [FiniteDimensional ℝ E] (hQ : IsPolyhedron Q) {n : ℕ}
    (few : (facets Q).encard ≤ n) : ∃ (V : Type) (_ : Fintype V) (_ : Inequalities Q V), Fintype.card V ≤ n := by
  obtain ⟨V, _, I, irredundant⟩ := hQ.exists_irredundant
  exact ⟨V, _, I, Nat.cast_le.1 (irredundant.card_le_facets.trans few)⟩

end PolyhedronDiameter
