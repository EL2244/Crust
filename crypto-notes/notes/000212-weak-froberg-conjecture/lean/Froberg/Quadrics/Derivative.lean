import Froberg.Elementary.Freeness
import Froberg.Elementary.OneVariable
/-!
# The derivative of a graded module (Section 6.2)

The derivative of B has the components B'ₑ = Bₑ₊₁ ⊗ Pₑ, where Pₑ is the space of polynomials in t of degree at
most e. So its Hilbert series is the derivative of that of B.
-/
noncomputable section
namespace Froberg
open Module Submodule Polynomial
open scoped TensorProduct

variable {F M : Type*} [Field F] [AddCommGroup M] [Module F M]

/-! ## Polynomials with coefficients in a vector space -/

/-- The map b ↦ b ⊗ g. -/
abbrev tensorWith (g : F[X]) : M →ₗ[F] M ⊗[F] F[X] := (TensorProduct.mk F M F[X]).flip g

/-- The map A ⊗ q, where `q` acts by multiplication. -/
def tensorMap (A : End F M) (q : F[X]) : End F (M ⊗[F] F[X]) := TensorProduct.map A (.mulLeft F q)

theorem tensorMap_tmul (A : End F M) (q : F[X]) (b : M) (g : F[X]) : tensorMap A q (b ⊗ₜ g) = A b ⊗ₜ (q * g) := rfl

theorem tensorMap_mul (A B : End F M) (p q : F[X]) : tensorMap A p * tensorMap B q = tensorMap (A * B) (p * q) :=
  TensorProduct.ext' fun b g => by simp [tensorMap_tmul, mul_assoc]

@[simp] theorem tensorMap_zero (q : F[X]) : tensorMap (0 : End F M) q = 0 := TensorProduct.map_zero_left _

theorem commute_tensorMap {A B : End F M} (h : Commute A B) (p q : F[X]) :
    Commute (tensorMap A p) (tensorMap B q) := by
  rw [commute_iff_eq, tensorMap_mul, tensorMap_mul, h.eq, mul_comm p]

/-- The polynomials of degree below `k` with coefficients in `V`. -/
def polys (V : Submodule F M) (k : ℕ) : Submodule F (M ⊗[F] F[X]) := map₂ (TensorProduct.mk F _ _) V (degreeLT F k)

variable {V : Submodule F M} {k : ℕ} {E : Submodule F (M ⊗[F] F[X])}

theorem tmul_mem_polys {b : M} {g : F[X]} (hb : b ∈ V) (hg : g ∈ degreeLT F k) : b ⊗ₜ g ∈ polys V k :=
  apply_mem_map₂ _ hb hg

theorem polys_le (h : ∀ g ∈ degreeLT F k, ∀ b ∈ V, b ⊗ₜ g ∈ E) : polys V k ≤ E :=
  map₂_le.2 fun b hb g hg => h g hg b hb

/-- A subspace that contains b ⊗ 1, …, b ⊗ t^(k-1) contains b ⊗ g for all g of degree below `k`. -/
theorem tmul_mem_of_powers {b : M} {g : F[X]} (hg : g ∈ degreeLT F k) (h : ∀ a < k, b ⊗ₜ (X ^ a) ∈ E) : b ⊗ₜ g ∈ E :=
  degreeLT_le (E := E.comap (TensorProduct.mk F _ _ b)) h hg

/-- These polynomials form a tensor product of their own. -/
def polysEquiv (V : Submodule F M) (k : ℕ) : V ⊗[F] degreeLT F k ≃ₗ[F] polys V k :=
  .ofInjective _ (Flat.tensorProduct_mapIncl_injective_of_right V _) ≪≫ₗ .ofEq _ _ (TensorProduct.range_mapIncl V _)

instance [FiniteDimensional F V] : FiniteDimensional F (polys V k) := Module.Finite.equiv (polysEquiv V k)

theorem finrank_polys : finrank F (polys V k) = k * finrank F V := by
  rw [← (polysEquiv V k).finrank_eq, finrank_tensorProduct, finrank_degreeLT, mul_comm]

theorem dimModulo_polys_le [FiniteDimensional F V] (N : Submodule F M) :
    dimModulo (polys V k) (polys N k) ≤ k * dimModulo V N := by
  simpa using dimModulo_le_sum (Finset.range k) (fun a => tensorWith (X ^ a)) (fun _ => V) (fun _ => N)
    (fun a ha _ _ hv => tmul_mem_polys hv (X_pow_mem_degreeLT (Finset.mem_range.1 ha)))
    fun E _ h => polys_le fun g hg b hb => tmul_mem_of_powers hg fun a ha => h a (Finset.mem_range.2 ha) b hb

/-! ## The derivative -/

/-- The derivative of a graded space: B'ₑ = Bₑ₊₁ ⊗ Pₑ. -/
abbrev derived (G : ℕ → Submodule F M) (e : ℕ) : Submodule F (M ⊗[F] F[X]) := polys (G (e + 1)) (e + 1)

variable {G : ℕ → Submodule F M}

theorem Raises.tensorMap {A : End F M} {d : ℕ} (h : Raises G A d) {q : F[X]} (hq : q.natDegree ≤ d) :
    Raises (derived G) (tensorMap A q) d := fun e =>
  polys_le (E := (derived G (e + d)).comap _) fun g hg b hb => by
    rw [mem_comap, tensorMap_tmul]
    exact tmul_mem_polys (h.mem hb (by omega)) (mul_mem_degreeLT hg (by omega))

/-- The module is spanned by elements that some variable annihilates. -/
def IsSplit {n : ℕ} (G : ℕ → Submodule F M) (x : Fin n → End F M) : Prop :=
  ∀ e (E : Submodule F M), (∀ j, ∀ b ∈ G e, x j b = 0 → b ∈ E) → G e ≤ E

variable {n : ℕ} {x : Fin n → End F M} {p : Fin n → F}

/-- **Lemma 6.5, first half.** With xⱼ acting as xⱼ ⊗ (t - pⱼ), the derivative of an Rₙ-module is again generated
in degree zero. A product xⱼ xₗ b is reached with the multiples of t - pⱼ and with those of t - pₗ. -/
theorem IsModuleModSquares.derived (hx : IsModuleModSquares G x) (hp : Function.Injective p) :
    IsModuleModSquares (derived G) fun j => tensorMap (x j) (X - C (p j)) where
  raises j := (hx.raises j).tensorMap (natDegree_X_sub_C _).le
  commute j l := commute_tensorMap (hx.commute j l) _ _
  mul_self j := by rw [tensorMap_mul, hx.mul_self, tensorMap_zero]
  spans e E h := polys_le fun g hg => hx.spans _ (E.comap (tensorWith g)) fun j =>
    hx.spans e (E.comap (tensorWith g ∘ₗ x j)) fun l b hb => show x j (x l b) ⊗ₜ g ∈ E by
      obtain rfl | ne := eq_or_ne j l
      · simp [← End.mul_apply, hx.mul_self]
      obtain ⟨u, hu, v, hv, rfl⟩ :=
        exists_combination (k := e) (monic_X_sub_C (p j)) (pairwise_coprime_X_sub_C hp ne) hg (by simp)
      rw [natDegree_X_sub_C] at hu hv
      have first := h j _ (tmul_mem_polys (hx.raises l e b hb) hu)
      have second := h l _ (tmul_mem_polys (hx.raises j e b hb) hv)
      rw [tensorMap_tmul] at first second
      rw [TensorProduct.tmul_add]
      exact add_mem first ((hx.commute l j).apply_comm b ▸ second)

/-- **Lemma 6.5, second half.** The derivative is spanned by the elements xⱼ b ⊗ g, which xⱼ annihilates. -/
theorem IsModuleModSquares.derived_isSplit (hx : IsModuleModSquares G x) (p : Fin n → F) :
    IsSplit (Froberg.derived G) fun j => tensorMap (x j) (X - C (p j)) := fun e E h =>
  polys_le fun g hg => hx.spans e (E.comap (tensorWith g)) fun j b hb =>
    h j _ (tmul_mem_polys (hx.raises j e b hb) hg) (by simp [tensorMap_tmul, ← End.mul_apply, hx.mul_self])

end Froberg
