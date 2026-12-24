import TractableCSP.Algebras

/-! # Terms on an affine algebra, and lists of terms -/

namespace TractableCSP.AffineCase
open Finset Function
variable {ℓ p : ℕ} {A S X : Type} [Alg ℓ A] [Alg ℓ S]

/-- The term m(s, t, u). -/
def apply₃ (m : Term ℓ (Fin 3)) (s t u : Term ℓ X) : Term ℓ X := m.subst ![s, t, u]

@[simp] theorem realize_apply₃ (m : Term ℓ (Fin 3)) (s t u : Term ℓ X) (x : X → A) :
    (apply₃ m s t u).realize x = m.realize ![s.realize x, t.realize x, u.realize x] := by
  rw [apply₃, Term.realize_subst]
  exact congrArg m.realize (funext fun i => by fin_cases i <;> rfl)

/-- The map on tuples that a list of terms defines. -/
def realizeList (Ψ : X → Term ℓ X) (x : X → A) : X → A := fun i => (Ψ i).realize x

/-- The n-fold iterate of a list of terms. -/
def iterateList (Ψ : X → Term ℓ X) : ℕ → X → Term ℓ X
  | 0 => .var
  | n + 1 => fun i => (iterateList Ψ n i).subst Ψ

@[simp] theorem realize_iterateList (Ψ : X → Term ℓ X) (n : ℕ) (i : X) (x : X → A) :
    (iterateList Ψ n i).realize x = (realizeList Ψ)^[n] x i := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iterateList, Term.realize_subst, ih]; rfl

/-- Any argument of a term can play the role of the first: a term that is the projection onto j on S is injective in the
argument j on A. -/
theorem injective_of_projection [Finite X] [DecidableEq X] (invertible : Invertibility S A) {t : Term ℓ X} {j : X}
    (projection : ∀ x : X → S, t.realize x = x j) (x : X → A) : Injective fun a => t.realize (update x j a) := by
  let t' : Term ℓ (Option X) := t.relabel fun i => if i = j then none else some i
  have unary {B : Type} [Alg ℓ B] (x : X → B) : t'.unary x = fun a => t.realize (update x j a) := by
    funext a
    rw [Term.unary, Term.realize_relabel]
    exact congrArg t.realize (funext fun i => by by_cases h : i = j <;> simp [h])
  exact unary x ▸ invertible X t' (fun c a b => by simp [unary, projection]) x

/-- We can divide by any number that is prime to p, so the mean of that many arguments is a term. -/
theorem exists_mean [AddCommGroup S] [Fintype X] (affine : IsAffine p S) (first : X)
    (coprime : (Fintype.card X).Coprime p) : ∃ (c : Term ℓ X) (n : ℕ), ∀ x : X → S, c.realize x = n • ∑ i, x i := by
  obtain ⟨m, difference⟩ := affine.difference
  obtain ⟨n, -, inverse⟩ := Nat.exists_mul_mod_eq_one_of_coprime coprime affine.prime.one_lt
  -- With x - y + z we can add any sum of differences to the first argument.
  let offsets : AddSubmonoid ((X → S) → S) :=
    { carrier := {f | ∃ t : Term ℓ X, ∀ x, t.realize x = x first + f x}
      zero_mem' := ⟨.var first, by simp⟩
      add_mem' := fun ⟨s, hs⟩ ⟨t, ht⟩ => ⟨apply₃ m s (.var first) t, fun x => by
        simp [difference, hs, ht, add_left_comm]⟩ }
  obtain ⟨c, value⟩ : (n • ∑ i, fun x : X → S => x i - x first) ∈ offsets :=
    offsets.nsmul_mem (offsets.sum_mem fun i _ => ⟨.var i, by simp⟩) n
  refine ⟨c, n, fun x => ?_⟩
  have one : n • Fintype.card X • x first = x first := by
    rw [← mul_nsmul, ← Nat.div_add_mod (_ * n) p, inverse, add_nsmul, mul_nsmul, affine.exponent]
    simp
  simp [value, Finset.sum_apply, nsmul_sub, one]

end TractableCSP.AffineCase
