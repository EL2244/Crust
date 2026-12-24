import Mathlib
import Shared.LinearAlgebra.Subspaces

/-! # Modules

A *module* is a space `V` with a linear operator `A`. A polynomial `f` acts on it by `aeval A f`, which is `f(A)`. -/

noncomputable section
namespace EquivalenceEncryption.Rigidity
open Module Polynomial
variable {F U V : Type} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  {A : V →ₗ[F] V} {B : U →ₗ[F] U} {S : Submodule F V} {v : V}

/-! ## Polynomials of the operator -/

/-- The dimension of the kernel of `f(A)`. -/
def nullity (A : V →ₗ[F] V) (f : F[X]) : ℕ := finrank F (LinearMap.ker (aeval A f))

theorem rank_add_nullity [FiniteDimensional F V] (A : V →ₗ[F] V) (f : F[X]) :
    finrank F (LinearMap.range (aeval A f)) + nullity A f = finrank F V := LinearMap.finrank_range_add_finrank_ker _

theorem aeval_mul_apply (f g : F[X]) (v : V) : aeval A (f * g) v = aeval A f (aeval A g v) := by simp

theorem aeval_C_apply (c : F) (v : V) : aeval A (C c) v = c • v := by simp

theorem aeval_eq_zero_of_dvd {f g : F[X]} (dvd : f ∣ g) (zero : aeval A f v = 0) : aeval A g v = 0 := by
  obtain ⟨s, rfl⟩ := dvd
  rw [mul_comm, aeval_mul_apply, zero, map_zero]

/-! ## Homomorphisms -/

/-- The maps of modules from `(V, A)` to `(U, B)`. The centralizer of `A` is `Hom A A`. -/
def Hom (A : V →ₗ[F] V) (B : U →ₗ[F] U) : Submodule F (V →ₗ[F] U) where
  carrier := {τ | ∀ x, τ (A x) = B (τ x)}
  add_mem' {σ τ} h h' x := by simp [h x, h' x]
  zero_mem' x := by simp
  smul_mem' c τ h x := by simp [h x]

theorem mem_Hom {τ : V →ₗ[F] U} : τ ∈ Hom A B ↔ ∀ x, τ (A x) = B (τ x) := Iff.rfl

def homDim (A : V →ₗ[F] V) (B : U →ₗ[F] U) : ℕ := finrank F (Hom A B)

/-- The images `τ v` of one vector under all homomorphisms `τ`. -/
def homImages (A : V →ₗ[F] V) (B : U →ₗ[F] U) (v : V) : Submodule F U := (Hom A B).map (LinearMap.applyₗ v)

theorem map_aeval {τ : V →ₗ[F] U} (h : τ ∈ Hom A B) (f : F[X]) (v : V) : τ (aeval A f v) = aeval B f (τ v) := by
  induction f using Polynomial.induction_on generalizing v with
  | C a => rw [aeval_C_apply, aeval_C_apply, map_smul]
  | add f g hf hg => simp [hf, hg]
  | monomial n a ih => rw [pow_succ, ← mul_assoc, aeval_mul_apply, ih, aeval_mul_apply _ X, aeval_X, aeval_X, h v]

/-! ## Submodules -/

theorem invariant_ker {τ : V →ₗ[F] U} (h : τ ∈ Hom A B) : LinearMap.ker τ ∈ End.invtSubmodule A :=
  fun x (hx : τ x = 0) => (h x).trans (by rw [hx, map_zero])

theorem invariant_range_aeval (A : V →ₗ[F] V) (f : F[X]) : LinearMap.range (aeval A f) ∈ End.invtSubmodule A := by
  rintro _ ⟨x, rfl⟩
  exact ⟨A x, (map_aeval (τ := A) (mem_Hom.2 fun _ => rfl) f x).symm⟩

/-- The cyclic submodule `⟨v⟩`, which is spanned by `v`, `A v`, `A² v`, and so on. -/
def cyclic (A : V →ₗ[F] V) (v : V) : Submodule F V := sInf {S | v ∈ S ∧ S ∈ End.invtSubmodule A}

theorem self_mem_cyclic (A : V →ₗ[F] V) (v : V) : v ∈ cyclic A v := Submodule.mem_sInf.2 fun _ h => h.1

theorem invariant_cyclic (A : V →ₗ[F] V) (v : V) : cyclic A v ∈ End.invtSubmodule A :=
  fun _ hx => Submodule.mem_sInf.2 fun S h => h.2 (Submodule.mem_sInf.1 hx S h)

theorem aeval_mem_cyclic (A : V →ₗ[F] V) (f : F[X]) (v : V) : aeval A f v ∈ cyclic A v :=
  aeval_apply_smul_mem_of_le_comap (self_mem_cyclic A v) f A (invariant_cyclic A v)

theorem cyclic_le (hv : v ∈ S) (hS : S ∈ End.invtSubmodule A) : cyclic A v ≤ S := sInf_le ⟨hv, hS⟩

theorem map_cyclic {τ : V →ₗ[F] U} (h : τ ∈ Hom A B) (v : V) : (cyclic A v).map τ = cyclic B (τ v) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (cyclic_le (self_mem_cyclic B _) fun x hx => ?_))
    (cyclic_le ⟨v, self_mem_cyclic A v, rfl⟩ ?_)
  · rw [Submodule.mem_comap, Submodule.mem_comap, h x]
    exact invariant_cyclic B _ hx
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨A x, invariant_cyclic A v hx, h x⟩

end EquivalenceEncryption.Rigidity
