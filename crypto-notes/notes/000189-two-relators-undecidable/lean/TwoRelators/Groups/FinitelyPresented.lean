import Shared.Complexity.Definitions.WordProblem
import TwoRelators.Definitions.Presentations
import TwoRelators.Groups.Conjugation

/-!
# Finitely presented groups

A group is finitely presented if and only if it is isomorphic to some `Presented R`. Mathlib shows that the class is closed
under free products, and under adding finitely many relations. We deduce that it is closed under direct products, and under
identifying two images of a finitely generated group.
-/

namespace TwoRelators

open Function Subgroup Monoid Monoid.Coprod
open FreeGroup (evalWord)
open Group (IsFinitelyPresented)

variable {ι C G H K : Type} [Group C] [Group G] [Group H] [Group K]

theorem Embeds.of_equiv (e : G ≃* H) : Embeds G H := ⟨e, e.injective⟩

theorem Embeds.inl : Embeds G (G × H) := ⟨.inl G H, Prod.mk_left_injective 1⟩

theorem Embeds.trans : Embeds G H → Embeds H K → Embeds G K
  | ⟨f, hf⟩, ⟨g, hg⟩ => ⟨g.comp f, hg.comp hf⟩

/-! ## The group `Presented R` -/

section
variable {k : ℕ} {R : List (Word k)} {x : Fin k → G} {w : Word k}

/-- The homomorphism given by elements that satisfy the relators. -/
def Presented.toGroup (h : ∀ r ∈ R, evalWord x r = 1) : Presented R →* G :=
  PresentedGroup.toGroup (f := x) (Set.forall_mem_image.2 h)

@[simp] theorem Presented.toGroup_of (h : ∀ r ∈ R, evalWord x r = 1) (i : Fin k) : Presented.toGroup h (.of i) = x i :=
  PresentedGroup.toGroup.of _

theorem mem_wordProblem : w ∈ Complexity.wordProblem R ↔ evalWord (G := Presented R) PresentedGroup.of w = 1 := by
  rw [← FreeGroup.lift_mk_eq_evalWord, ← PresentedGroup.mk_eq_lift]; rfl

theorem Presented.relator (h : w ∈ R) : evalWord (G := Presented R) PresentedGroup.of w = 1 :=
  mem_wordProblem.1 (PresentedGroup.one_of_mem ⟨w, h, rfl⟩)

end

theorem subsingleton_iff_generators {S : Set (FreeGroup ι)} :
    Subsingleton (PresentedGroup S) ↔ ∀ i, (.of i : PresentedGroup S) = 1 :=
  ⟨fun _ _ => Subsingleton.elim _ _, fun h => subsingleton_of_forall_eq 1 (PresentedGroup.generated_by S ⊥ h)⟩

instance {k : ℕ} (R : List (Word k)) : IsFinitelyPresented (Presented R) :=
  have := (R.finite_toSet.image FreeGroup.mk).to_subtype
  inferInstance

variable (G) in
theorem exists_equiv_presented [IsFinitelyPresented G] : ∃ (k : ℕ) (R : List (Word k)), Nonempty (G ≃* Presented R) := by
  obtain ⟨k, S, hS, e⟩ := IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := G)
  obtain ⟨R, rfl⟩ : ∃ R : List (Word k), FreeGroup.mk '' {r | r ∈ R} = S :=
    ⟨hS.toFinset.toList.map FreeGroup.toWord, by ext; simp [FreeGroup.mk_toWord]⟩
  exact ⟨k, R, e⟩

/-! ## Closure properties -/

instance (priority := low) [h : IsFinitelyPresented G] : Group.FG G :=
  have ⟨_, _, onto, _⟩ := h.out
  Group.fg_of_surjective onto

/-- A homomorphism `φ` that identifies `α c` with `β c` for all `c` factors through a finitely presented quotient that does
the same. It is enough to impose this relation for the generators of `C`. -/
theorem exists_finitelyPresented_factor [IsFinitelyPresented G] [hC : Group.FG C] (α β : C →* G) (φ : G →* H)
    (h : ∀ c, φ (α c) = φ (β c)) : ∃ (Z : Type) (_ : Group Z) (_ : IsFinitelyPresented Z) (π : G →* Z) (ψ : Z →* H),
      Surjective π ∧ (∀ c, π (α c) = π (β c)) ∧ ∀ g, ψ (π g) = φ g := by
  obtain ⟨S, generates, finite⟩ := Group.fg_iff.1 hC
  let N := normalClosure ((fun c => α c / β c) '' S)
  have same : (QuotientGroup.mk' N).comp α = (QuotientGroup.mk' N).comp β :=
    MonoidHom.eq_of_eqOn_dense generates fun c hc => QuotientGroup.eq_iff_div_mem.2 (subset_normalClosure ⟨c, hc, rfl⟩)
  have kills : N ≤ φ.ker := normalClosure_le_normal (Set.image_subset_iff.2 fun c _ => by simp [h])
  exact ⟨G ⧸ N, _, .quotient N ⟨_, finite.image _, rfl⟩, QuotientGroup.mk' N, QuotientGroup.lift N φ kills,
    QuotientGroup.mk'_surjective N, DFunLike.congr_fun same, fun _ => rfl⟩

/-- The direct product is the free product in which the generators of the two factors are made to commute. -/
instance [IsFinitelyPresented G] [IsFinitelyPresented H] : IsFinitelyPresented (G × H) := by
  obtain ⟨S, hS, finiteS⟩ := Group.fg_iff.1 (inferInstance : Group.FG G)
  obtain ⟨T, hT, finiteT⟩ := Group.fg_iff.1 (inferInstance : Group.FG H)
  let relators : Set (G ∗ H) := .image2 (fun x y => comm (inl x) (inr y)) S T
  let π := QuotientGroup.mk' (normalClosure relators)
  have generators (x) (hx : x ∈ S) (y) (hy : y ∈ T) : Commute (π (inl x)) (π (inr y)) :=
    comm_eq_one.1 ((QuotientGroup.eq_one_iff _).2 (subset_normalClosure ⟨x, hx, y, hy, rfl⟩))
  have all (g : G) (h : H) : Commute (π.comp inl g) (π.comp inr h) := commute_of_generators _ hS
    (fun x hx => (commute_of_generators (π.comp inr) hT (fun y hy => (generators x hx y hy).symm) h).symm) g
  have factors : (MonoidHom.noncommCoprod _ _ all).comp toProd = π := by ext <;> simp
  refine .of_surjective toProd toProd_surjective ⟨relators, finiteS.image2 _ finiteT, le_antisymm ?_ fun x hx => ?_⟩
  · exact normalClosure_le_normal (Set.image2_subset_iff.2 (by simp [comm, conj]))
  · exact (QuotientGroup.eq_one_iff x).1 (show π x = 1 by rw [← factors, MonoidHom.comp_apply, hx, map_one])

end TwoRelators
