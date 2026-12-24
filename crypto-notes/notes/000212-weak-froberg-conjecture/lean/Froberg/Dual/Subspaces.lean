import Froberg.Background.Cokernels
/-!
# Quotients as subspaces

The proof for arbitrary degrees (Sections 8 to 10) is carried out on dual spaces, as in Macaulay's theory of inverse
systems. The linear functionals on a quotient M / N are the functionals on M that vanish on N. So every module of
the paper becomes a family of subspaces of one ambient space, of the same dimensions, and no quotient is ever formed.

| In the paper | Transposed |
|-|-|
| a variable raises the degree | it lowers the degree |
| a quotient of Mₑ | a subspace `P` |
| the cokernel of maps fᵢ | their joint kernel, `jointKernel` |
| the quotient by the powers yₗ^dₗ | `moduloPowers` |
| generated in degree zero | the variables have no joint kernel in positive degree |
| the least that a quotient with the component `P` must keep `j` degrees lower | `lowerBy v j P` |

Names and comments use the paper's words. Dimensions are real numbers, since they are compared with infima.
-/
namespace Froberg.Dual
open Module
universe u

variable {F : Type u} [Field F]
variable {M M' : Type u} [AddCommGroup M] [Module F M] [AddCommGroup M'] [Module F M']

/-! ## Joint kernels -/

/-- The joint kernel of a family of maps inside `T`. -/
def jointKernel {ι : Type} (T : Submodule F M) (f : ι → M →ₗ[F] M') : Submodule F M :=
  (T ⊓ ⨅ i, LinearMap.ker (f i)).copy {m | m ∈ T ∧ ∀ i, f i m = 0} (by ext; simp)

theorem mem_jointKernel {ι : Type} {T : Submodule F M} {f : ι → M →ₗ[F] M'} {m : M} :
    m ∈ jointKernel T f ↔ m ∈ T ∧ ∀ i, f i m = 0 := Iff.rfl

theorem jointKernel_le {ι : Type} (T : Submodule F M) (f : ι → M →ₗ[F] M') : jointKernel T f ≤ T :=
  fun _ h => h.1

instance {ι : Type} (T : Submodule F M) [FiniteDimensional F T] (f : ι → M →ₗ[F] M') :
    FiniteDimensional F (jointKernel T f) := Submodule.finiteDimensional_of_le (jointKernel_le T f)

/-- The quotient of `T` by the powers `y l ^ k l` with `l ∈ S`, as their joint kernel. -/
def moduloPowers {Λ : Type} (T : Submodule F M) (S : Finset Λ) (y : Λ → End F M) (k : Λ → ℕ) :
    Submodule F M := jointKernel T fun l : {l // l ∈ S} => y l.1 ^ k l.1

theorem mem_moduloPowers {Λ : Type} {T : Submodule F M} {S : Finset Λ} {y : Λ → End F M} {k : Λ → ℕ}
    {m : M} : m ∈ moduloPowers T S y k ↔ m ∈ T ∧ ∀ l ∈ S, (y l ^ k l) m = 0 :=
  ⟨fun h => ⟨h.1, fun l hl => h.2 ⟨l, hl⟩⟩, fun h => ⟨h.1, fun l => h.2 l.1 l.2⟩⟩

theorem moduloPowers_le {Λ : Type} (T : Submodule F M) (S : Finset Λ) (y : Λ → End F M) (k : Λ → ℕ) :
    moduloPowers T S y k ≤ T := fun _ h => h.1

instance {Λ : Type} (T : Submodule F M) [FiniteDimensional F T] (S : Finset Λ) (y : Λ → End F M) (k : Λ → ℕ) :
    FiniteDimensional F (moduloPowers T S y k) := Submodule.finiteDimensional_of_le (moduloPowers_le T S y k)

theorem moduloPowers_congr {Λ : Type} (T : Submodule F M) {S : Finset Λ} {y y' : Λ → End F M} {d d' : Λ → ℕ}
    (h : ∀ l ∈ S, y l ^ d l = y' l ^ d' l) : moduloPowers T S y d = moduloPowers T S y' d' := by
  ext m
  rw [mem_moduloPowers, mem_moduloPowers]
  exact and_congr_right fun _ => forall_congr' fun l => forall_congr' fun hl => by rw [h l hl]

theorem moduloPowers_inf {Λ : Type} (T U : Submodule F M) (S : Finset Λ) (y : Λ → End F M) (d : Λ → ℕ) :
    moduloPowers T S y d ⊓ U = moduloPowers (T ⊓ U) S y d := by
  ext m
  exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

/-- A map that commutes with the `y l` preserves the joint kernel of their powers. -/
theorem moduloPowers_map {Λ : Type} {T T' : Submodule F M} {S : Finset Λ} {y : Λ → End F M} {k : Λ → ℕ}
    {f : End F M} (hc : ∀ l ∈ S, Commute f (y l)) {m : M} (hm : m ∈ moduloPowers T S y k) (h : f m ∈ T') :
    f m ∈ moduloPowers T' S y k :=
  mem_moduloPowers.2 ⟨h, fun l hl => by
    rw [← ((hc l hl).pow_right (k l)).apply_comm, (mem_moduloPowers.1 hm).2 l hl, map_zero]⟩

/-! ## Dimension -/

/-- The dimension, as a real number. -/
noncomputable def dim (P : Submodule F M) : ℝ := finrank F P

theorem dim_nonneg (P : Submodule F M) : 0 ≤ dim P := Nat.cast_nonneg _

@[simp] theorem dim_bot : dim (⊥ : Submodule F M) = 0 := by rw [dim, finrank_bot, Nat.cast_zero]

theorem dim_mono {P Q : Submodule F M} [FiniteDimensional F Q] (h : P ≤ Q) : dim P ≤ dim Q :=
  Nat.cast_le.2 (Submodule.finrank_mono h)

theorem eq_of_le_of_dim_le {P Q : Submodule F M} [FiniteDimensional F Q] (h : P ≤ Q) (hd : dim Q ≤ dim P) : P = Q :=
  Submodule.eq_of_le_of_finrank_le h (Nat.cast_le.1 hd)

theorem eq_bot_of_dim_le {P : Submodule F M} [FiniteDimensional F P] (h : dim P ≤ 0) : P = ⊥ :=
  Submodule.finrank_eq_zero.1 (Nat.cast_nonpos.1 h)

theorem dim_sup_add_inf (P Q : Submodule F M) [FiniteDimensional F P] [FiniteDimensional F Q] :
    dim (P ⊔ Q) + dim (P ⊓ Q) = dim P + dim Q := by
  simp only [dim, ← Nat.cast_add, Submodule.finrank_sup_add_finrank_inf_eq P Q]

/-- Rank and nullity on a subspace. -/
theorem dim_split (P : Submodule F M) [FiniteDimensional F P] (f : M →ₗ[F] M') :
    dim P = dim (P ⊓ LinearMap.ker f) + dim (P.map f) := by
  rw [dim, ← Submodule.finrank_map_add_finrank_inf_ker f P, Nat.cast_add, add_comm, dim, dim]

theorem dim_map_le (P : Submodule F M) [FiniteDimensional F P] (f : M →ₗ[F] M') : dim (P.map f) ≤ dim P :=
  Nat.cast_le.2 (Submodule.finrank_map_le f P)

theorem dim_map_eq {P : Submodule F M} (f : M →ₗ[F] M') (hi : ∀ m ∈ P, f m = 0 → m = 0) : dim (P.map f) = dim P := by
  rw [dim, dim, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj]
  exact (injective_iff_map_eq_zero _).2 fun m h => Subtype.ext (hi m m.2 h)

theorem dim_le_of_injective {P : Submodule F M} {Q : Submodule F M'} [FiniteDimensional F Q] (f : M →ₗ[F] M')
    (hm : ∀ m ∈ P, f m ∈ Q) (hi : ∀ m ∈ P, f m = 0 → m = 0) : dim P ≤ dim Q :=
  dim_map_eq f hi ▸ dim_mono (Submodule.map_le_iff_le_comap.2 hm)

/-- If the kernel of `f` on `P` lies in `N` and its image in `Q`, then `P` is no larger than the two together. -/
theorem dim_le_add (P N : Submodule F M) (Q : Submodule F M') [FiniteDimensional F P] [FiniteDimensional F N]
    [FiniteDimensional F Q] (f : M →ₗ[F] M') (hk : ∀ m ∈ P, f m = 0 → m ∈ N) (hm : ∀ m ∈ P, f m ∈ Q) :
    dim P ≤ dim N + dim Q :=
  (dim_split P f).trans_le <|
    add_le_add (dim_mono fun m h => hk m h.1 h.2) (dim_mono (Submodule.map_le_iff_le_comap.2 hm))

end Froberg.Dual
