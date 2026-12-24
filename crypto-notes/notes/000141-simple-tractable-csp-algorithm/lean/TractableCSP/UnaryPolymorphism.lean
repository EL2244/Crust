import TractableCSP.Multisorted
import TractableCSP.Iteration

/-!
# Finding a unary polymorphism (Section 8)

Let the term t(x, z) be x on a quotient S, and fail to be injective in x on some domain. Substituting solutions for z would
give a unary polymorphism that shrinks that domain. Having no solutions, we follow Maróti and write the search for the
polymorphism as another instance, with smaller domains. The stable family takes the place of the missing solutions.
-/

noncomputable section
namespace TractableCSP
open Finset Classical

variable {ℓ d k r : ℕ} {V X S : Type} {A : V → Type} [∀ v, Alg ℓ (A v)] [Alg ℓ S] [Finite V] [∀ v, Finite (A v)]

/-- The instance whose solutions are the unary polymorphisms f of I. Its variable (v, a) stands for f_v(a). -/
def Multisorted.maps (I : Multisorted r A) : Multisorted r fun e : Σ v, A v => A e.1 where
  Con := Σ c, I.rel c
  scope := fun ⟨c, y⟩ => (I.scope c).image fun v => ⟨v, y.1 v⟩
  rel := fun ⟨c, y⟩ => {f | (fun v => f ⟨v, y.1 v⟩) ∈ I.rel c}
  scope_le c := card_image_le.trans (I.scope_le c.1)
  depends c _ _ agree := I.depends c.1 fun _ hv => agree _ (mem_image_of_mem _ hv)
  closed := fun ⟨c, y⟩ f => I.closed c fun i v => f i ⟨v, y.1 v⟩

variable {I : Multisorted r A} {Z : Family A}

/-- The maps a ↦ t(a, z), with the entries of z taken from a stable family for I, form a stable family for that instance. -/
theorem StableFor.maps [Finite X] (family : StableFor d k I Z) (t : Term ℓ (Option X)) :
    StableFor d k I.maps (Family.image Sigma.fst (fun e c => t.unary c e.2) fun _ => Z) where
  stable := .image family.stable.two_le (fun _ => family.stable) _ _
  satisfies := by
    rintro ⟨c, y, hy⟩ _ ⟨z, mem, rfl⟩
    have solves (i : X) : z i ∈ I.rel c := family.satisfies c <|
      family.stable.restrict (fun v hv => mem_image.2 ⟨⟨v, y v⟩, mem_image_of_mem _ hv, rfl⟩) (mem i)
    refine I.depends c (fun v _ => ?_) ((I.closed c).realize t (x := (Option.elim · y z)) (Option.rec hy solves))
    exact (t.realize_apply _ v).trans (congrArg t.realize (funext fun i => by cases i <;> rfl))

/-- A term that is invertible on S but not on B has an iterate that is x on S, and that identifies two elements of B. -/
theorem exists_collapsing_term {B : Type} [Alg ℓ B] [Finite S] (fails : ¬ Invertibility S B) :
    ∃ (X : Type) (_ : Finite X) (t : Term ℓ (Option X)), (∀ c (x : S), t.unary c x = x) ∧
      ∃ (c : X → B) (b b' : B), b ≠ b' ∧ t.unary c b = t.unary c b' := by
  simp only [Invertibility, Invertible, not_forall] at fails
  obtain ⟨X, finite, t, invertible, c, not_injective⟩ := fails
  obtain ⟨b, b', same, distinct⟩ := Function.not_injective_iff.1 not_injective
  refine ⟨X, finite, t.iterate (Nat.card S).factorial, fun c x => ?_, c, b, b', distinct, ?_⟩
  · rw [Term.unary_iterate, iterate_factorial_of_injective le_rfl (invertible c)]
  · rw [Term.unary_iterate, iterate_factorial_eq, same, ← iterate_factorial_eq]

/-- **Proposition 5.8.** Suppose that some term is invertible on S but not on the domain of u. Then the instance of unary
polymorphisms can be restricted so that
* (a) every domain that has the quotient S becomes smaller,
* (b) there is a stable family for it, two levels lower, and
* (c) its solutions are not injective at u. -/
theorem smaller_instance [Finite S] [Nontrivial S] (family : StableFor d (k + 2) I Z) (subdirect : Subdirect Z)
    (level : 1 ≤ k) {u : V} (fails : ¬ Invertibility S (A u)) :
    ∃ C : ∀ e : Σ v, A v, Subalg (A e.1),
      (∀ e, HasQuotient (A e.1) S → C e ≠ ⊤) ∧
      (∃ Z', StableFor d k (I.maps.restrict C) Z') ∧
      ((I.maps.restrict C).Solvable → ∃ f, I.PreservedBy f ∧ ¬ Function.Injective (f u)) := by
  obtain ⟨X, _, t, identity, c, b, b', distinct, same⟩ := exists_collapsing_term fails
  -- The entries of c occur in Z. So the family of maps has a tuple g with equal values at (u, b) and (u, b').
  choose z mem value using fun i => subdirect.onto u (c i)
  let g (e : Σ v, A v) := t.unary (fun i => z i e.1) e.2
  let T : Finset (Σ v, A v) := {⟨u, b⟩, ⟨u, b'⟩}
  -- Keep f_v(a) in the class of a, and let f agree with g on those two variables.
  let C (e : Σ v, A v) : Subalg (A e.1) :=
    .of {a | (∀ π : A e.1 → S, IsHom π → π a = π e.2) ∧ (e ∈ T → a = g e)} fun x mem =>
      ⟨fun π hom => hom.closed_fiber _ x fun i => (mem i).1 π hom, fun he => w_eq_of_const fun i => (mem i).2 he⟩
  refine ⟨C, ?smaller, ?family, ?collapses⟩
  case smaller =>
    refine fun e ⟨π, hom, onto⟩ => Subalg.of_ne_top fun everything => ?_
    exact fiber_ne_univ onto (π e.2) (Set.eq_univ_of_subset (fun a mem => mem.1 π hom) everything)
  case family =>
    have maps := family.maps t
    have conditioned := maps.stable.condition (j := k) (T := T) (z := g) ⟨z, by simpa [T] using mem, rfl⟩
      (Nat.add_le_add_left card_le_two k)
    refine (maps.subfamily conditioned maps.stable.condition_subset).restrict level ?_
    rintro e _ ⟨⟨y, -, rfl⟩, agree⟩
    refine ⟨fun π hom => ?_, agree e⟩
    rw [← identity (fun i => π (y i e.1)) (π e.2)]
    exact (hom.realize t _).trans (congrArg t.realize (funext fun i => by cases i <;> rfl))
  case collapses =>
    intro ⟨f, solves⟩
    refine ⟨fun v a => f ⟨v, a⟩, fun c y hy => solves ⟨c, y, hy⟩, fun injective => distinct (injective ?_)⟩
    calc (f ⟨u, b⟩).1 = g ⟨u, b⟩ := (f _).2.2 (by simp [T])
      _ = g ⟨u, b'⟩ := by simpa only [g, value] using same
      _ = f ⟨u, b'⟩ := ((f ⟨u, b'⟩).2.2 (by simp [T])).symm

end TractableCSP
