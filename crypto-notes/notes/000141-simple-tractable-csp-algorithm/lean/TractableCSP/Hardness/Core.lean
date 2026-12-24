import TractableCSP.Polymorphisms

/-!
# The core of a language (Theorem 12.1, Step 1)

Restricting a language to the image of a unary polymorphism changes neither its problem nor whether it is tractable. If the
image is as small as possible, then every unary polymorphism of the restriction is a permutation.
-/

namespace TractableCSP
open Function Set
variable {D V : Type} {Γ : ConstraintLanguage D} {e : D → D}

/-- The same relations on a subset of the domain. The two languages have the same instances. -/
@[reducible] def ConstraintLanguage.on (Γ : ConstraintLanguage D) (C : Set D) : ConstraintLanguage C :=
  ⟨Γ.size, Γ.arity, fun i => {t | (fun j => (t j).1) ∈ Γ.rel i}⟩

theorem IsUnaryPolymorphism.hasSolution_on_range (preserves : IsUnaryPolymorphism Γ e) (I : Instance Γ V) :
    HasSolution (Γ := Γ.on (range e)) I ↔ HasSolution I :=
  ⟨fun ⟨s, solves⟩ => ⟨fun v => s v, solves⟩,
    fun ⟨s, solves⟩ => ⟨fun v => rangeFactorization e (s v), fun c mem => preserves _ _ (solves c mem)⟩⟩

theorem IsUnaryPolymorphism.tractable_of_on_range (preserves : IsUnaryPolymorphism Γ e) :
    Tractable (Γ.on (range e)) → Tractable Γ := fun ⟨ℓ, f, polymorphism, taylor⟩ =>
  ⟨ℓ, fun x => f fun m => rangeFactorization e (x m),
    fun i t mem => polymorphism i (fun m j => rangeFactorization e (t m j)) fun m => preserves i _ (mem m),
    taylor.comp (rangeFactorization e) Subtype.val⟩

/-- Every unary polymorphism is injective, and so is a permutation if the domain is finite. -/
def IsCore (Γ : ConstraintLanguage D) : Prop := ∀ f, IsUnaryPolymorphism Γ f → Injective f

theorem exists_core [Finite D] (Γ : ConstraintLanguage D) : ∃ e, IsUnaryPolymorphism Γ e ∧ IsCore (Γ.on (range e)) := by
  obtain ⟨e, preserves, smallest⟩ :=
    exists_min_image {e | IsUnaryPolymorphism Γ e} (fun e => (range e).ncard) (toFinite _) ⟨id, fun _ _ mem => mem⟩
  refine ⟨e, preserves, fun f hf => Finite.injective_iff_surjective.2 fun b => ?_⟩
  -- The image of f ∘ e lies in that of e, and cannot be smaller.
  have same : range (fun a => (f (rangeFactorization e a)).1) = range e :=
    eq_of_subset_of_ncard_le (range_subset_iff.2 fun a => (f _).2)
      (smallest _ fun i t mem => hf i (fun j => rangeFactorization e (t j)) (preserves i t mem))
  obtain ⟨a, hit⟩ := same.ge b.2
  exact ⟨_, Subtype.ext hit⟩

end TractableCSP
