import TractableCSP.Algebras
import TractableCSP.Iteration

/-!
# From a Taylor polymorphism to a Taylor algebra (Section 5.1)

A Taylor polymorphism need not be idempotent. It can be made so on the image of a unary polymorphism.
-/

namespace TractableCSP
open Function
variable {D : Type} {ℓ : ℕ} {Γ : ConstraintLanguage D}

/-- The map f is a polymorphism of arity one. -/
def IsUnaryPolymorphism (Γ : ConstraintLanguage D) (f : D → D) : Prop := ∀ i, ∀ t ∈ Γ.rel i, (fun j => f (t j)) ∈ Γ.rel i

theorem IsUnaryPolymorphism.iterate {f : D → D} (preserves : IsUnaryPolymorphism Γ f) (n : ℕ) :
    IsUnaryPolymorphism Γ f^[n] := by
  induction n with
  | zero => exact fun _ _ mem => mem
  | succ n ih => exact fun i t mem => ih i _ (preserves i t mem)

/-- A Taylor algebra A that can stand in for the domain of Γ. Its operation preserves the relations of Γ, read on A, and
the whole domain can be mapped into A without leaving any relation. -/
structure TaylorRetract (Γ : ConstraintLanguage D) (A : Type) [Alg ℓ A] where
  val : A ↪ D
  retract : D → A
  taylor : TaylorAlg A
  closed : ∀ i, Closed {t : Fin (Γ.arity i) → A | (fun j => val (t j)) ∈ Γ.rel i}
  preserves : IsUnaryPolymorphism Γ fun a => val (retract a)

theorem exists_taylorRetract [Finite D] {w₀ : (Fin ℓ → D) → D} (polymorphism : IsPolymorphism Γ w₀)
    (taylor : IsTaylor w₀) : ∃ (A : Type) (_ : Alg ℓ A) (_ : Finite A), Nonempty (TaylorRetract Γ A) := by
  -- The iterate e of f(x) = w₀(x, …, x) satisfies e ∘ e = e. On its image, e ∘ f^(d! - 1) ∘ w₀ is idempotent.
  let f (a : D) := w₀ fun _ => a
  have unary : IsUnaryPolymorphism Γ f := fun i t mem => polymorphism i (fun _ => t) fun _ => mem
  let n := (Nat.card D).factorial
  let A := {a // f^[n] a = a}
  let e (a : D) : A := ⟨f^[n] a, iterate_factorial_idem le_rfl f a⟩
  let algebra : Alg ℓ A := ⟨fun x => e (f^[n - 1] (w₀ fun i => x i)), fun a => Subtype.ext <|
    show f^[n] (f^[n - 1] (f a)) = a by rw [← iterate_factorial_eq, a.2, a.2]⟩
  exact ⟨A, algebra, inferInstance, ⟨Embedding.subtype _, e, taylor.comp Subtype.val fun a => e (f^[n - 1] a),
    fun i t mem => unary.iterate n i _ (unary.iterate (n - 1) i _ (polymorphism i _ mem)), unary.iterate n⟩⟩

end TractableCSP
