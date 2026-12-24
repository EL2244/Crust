import SubgroupMembership.Background.FreeGroups
import SubgroupMembership.Background.Nielsen
import SubgroupMembership.Statements

/-!
# The one-relator group is free-by-cyclic (Section 5.3)

Put `yᵢ = s⁻ⁱ (a s⁻¹) sⁱ`. The relation of `E` becomes `y₀ y₁ = y₂ y₋₁`, so conjugation by `s` is an automorphism of the
free group on `y₋₁, y₀, y₁`. It follows that `E` does not contain `F₂ × F₂`. The paper deduces this from the theorem of
Feighn and Handel; here it comes from the absence of `ℤ²` in a free group.
-/

namespace SubgroupMembership

open FreeGroup (of lift)
open Multiplicative (ofAdd)
open SemidirectProduct (inl inr rightHom)
open scoped commutatorElement

variable {G N : Type} [Group G] [Group N]

/-- The semidirect product `N ⋊ ℤ` in which the generator of `ℤ` acts as `φ`. -/
abbrev MappingTorus (φ : MulAut N) : Type := N ⋊[zpowersHom _ φ] Multiplicative ℤ

namespace MappingTorus

/-- A homomorphism on `N` extends to the mapping torus if it turns `φ` into a conjugation. -/
def extend (φ : MulAut N) (f : N →* G) (c : G) (h : ∀ n, f (φ n) = c * f n * c⁻¹) : MappingTorus φ →* G :=
  SemidirectProduct.lift f (zpowersHom _ c) fun k => by
    suffices ∀ n, f ((φ ^ k.toAdd) n) = c ^ k.toAdd * f n * (c ^ k.toAdd)⁻¹ from MonoidHom.ext this
    induction k.toAdd using Int.induction_on with
    | zero => simp
    | succ k ih => intro n; rw [zpow_add_one, MulAut.mul_apply, ih, h]; group
    | pred k ih =>
      intro n
      obtain ⟨n, rfl⟩ := φ.surjective n
      rw [← MulAut.mul_apply, ← zpow_add_one, sub_add_cancel, ih, h]
      group

variable {r : ℕ}

/-- The words `y₋₁, y₀, y₁, …` in `a = of 0` and `s = of 1`. -/
def y (i : Fin r) : F 2 := (of 1 ^ i.val)⁻¹ * of 1 * (of 0 * (of 1)⁻¹) * (of 1)⁻¹ * of 1 ^ i.val

/-- In the other direction, `a = y₀ s` and `s` as elements of a mapping torus. -/
def letters (φ : MulAut (F (r + 2))) : Fin 2 → MappingTorus φ := ![inl (of 1) * inr (ofAdd 1)⁻¹, inr (ofAdd 1)⁻¹]

/-- The two substitutions are inverse isomorphisms, given three computations with words: the relator holds in the mapping
torus, the `yᵢ` become its free generators, and `φ yᵢ = s⁻¹ yᵢ s` holds freely or is the relation. -/
theorem nonempty_mulEquiv {relator : F 2} (φ : MulAut (F (r + 2))) (holds : lift (letters φ) relator = 1)
    (basis : ∀ i, lift (letters φ) (y i) = inl (of i))
    (shifts : ∀ i, lift y (φ (of i)) * ((of 1)⁻¹ * y i * of 1)⁻¹ ∈ [1, relator]) :
    Nonempty (PresentedGroup {relator} ≃* MappingTorus φ) := by
  let value := PresentedGroup.mk {relator}
  have conj : (value.comp (lift y)).comp φ.toMonoidHom =
      (MulAut.conj (value (of 1))⁻¹).toMonoidHom.comp (value.comp (lift y)) := FreeGroup.ext_hom _ _ fun i => by
    have : value (lift y (φ (of i))) = value ((of 1)⁻¹ * y i * of 1) := by
      obtain h | h := List.mem_cons.1 (shifts i)
      · rw [mul_inv_eq_one.1 h]
      · exact PresentedGroup.mk_eq_mk_of_mul_inv_mem (List.mem_singleton.1 h)
    simpa using this
  let there : PresentedGroup {relator} →* MappingTorus φ :=
    PresentedGroup.toGroup (f := letters φ) (by rintro _ rfl; exact holds)
  let back := extend φ (value.comp (lift y)) (value (of 1))⁻¹ (DFunLike.congr_fun conj)
  refine ⟨there.toMulEquiv back (PresentedGroup.ext (Fin.forall_fin_two.2 ?_))
    (SemidirectProduct.hom_ext (FreeGroup.ext_hom _ _ fun i => ?_) (MonoidHom.ext_mint ?_))⟩
  · simp [there, back, extend, letters, y, value]
  · simp [there, back, extend, value, basis]
  · simp [there, back, extend, value, letters]

end MappingTorus

/-- Conjugation by `s` takes `y₋₁, y₀, y₁` to `y₀, y₁, y₀ y₁ y₋₁⁻¹`. -/
def E.monodromy : MulAut (F 3) :=
  Nielsen.substitution ![of 1, of 2, of 1 * of 2 * (of 0)⁻¹] ![(of 2)⁻¹ * of 0 * of 1, of 0, of 1]

theorem E.mappingTorus : Nonempty (E ≃* MappingTorus E.monodromy) :=
  MappingTorus.nonempty_mulEquiv E.monodromy
    (by rw [SemidirectProduct.ext_iff]; decide +kernel) (by simp only [SemidirectProduct.ext_iff]; decide +kernel)
    (by decide +kernel)

/-- **The group `E` is a semidirect product `F₃ ⋊ ℤ`.** -/
theorem E.freeByCyclic : FreeByCyclic := ⟨_, E.mappingTorus⟩

/-- **Remark 5.5.** The group of Burns, Karrass and Solitar is `F₂ ⋊ ℤ`, since its relation reads `y₀² = y₁ y₋₁`. -/
theorem BKS.freeByCyclic : ∃ φ : Multiplicative ℤ →* MulAut (F 2), Nonempty (BKS ≃* F 2 ⋊[φ] Multiplicative ℤ) :=
  ⟨_, MappingTorus.nonempty_mulEquiv (Nielsen.substitution ![of 1, of 1 ^ 2 * (of 0)⁻¹] ![(of 1)⁻¹ * of 0 ^ 2, of 0])
    (by rw [SemidirectProduct.ext_iff]; decide +kernel) (by simp only [SemidirectProduct.ext_iff]; decide +kernel)
    (by decide +kernel)⟩

/-! ## No product of free groups -/

/-- A free-by-cyclic group does not contain `F₂ × F₂`: a commutator from each factor would give a `ℤ²` in the free group. -/
theorem not_injective_of_freeByCyclic {r : ℕ} {φ : Multiplicative ℤ →* MulAut (F r)}
    (f : F 2 × F 2 →* F r ⋊[φ] Multiplicative ℤ) : ¬Function.Injective f := by
  intro inj
  have free (g h : F 2 × F 2) : ∃ u, inl u = f ⁅g, h⁆ := by
    rw [← MonoidHom.mem_range, SemidirectProduct.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_commutatorElement,
      map_commutatorElement]
    exact (Commute.all _ _).commutator_eq
  let c := ⁅(of 0 : F 2), (of 1 : F 2)⁆
  obtain ⟨u, hu⟩ : ∃ u, inl u = f (c, 1) := free (of 0, 1) (of 1, 1)
  obtain ⟨v, hv⟩ : ∃ v, inl v = f (1, c) := free (1, of 0) (1, of 1)
  have commute : Commute u v := SemidirectProduct.inl_injective (φ := φ) <| by
    rw [map_mul, map_mul, hu, hv, ← map_mul, ← map_mul]; simp
  obtain ⟨w, m, n, rfl, rfl⟩ := exists_zpow_of_commute commute
  have ne : c ≠ 1 := by decide
  have relation : ((c, 1) ^ n : F 2 × F 2) = (1, c) ^ m := inj <| by
    rw [map_zpow, map_zpow, ← hu, ← hv, map_zpow, map_zpow, zpow_comm]
  obtain rfl : m = 0 := (IsMulTorsionFree.zpow_eq_one_iff_right ne).1 ((congrArg Prod.snd relation).symm.trans (one_zpow n))
  exact ne (congrArg Prod.fst (@inj (c, 1) 1 (by simp [← hu])))

/-- **The group `E` does not contain `F₂ × F₂`.** -/
theorem E.noProductOfFreeGroups : NoProductOfFreeGroups := fun ⟨f, inj⟩ =>
  let ⟨_, ⟨e⟩⟩ := E.freeByCyclic
  not_injective_of_freeByCyclic (e.toMonoidHom.comp f) (e.injective.comp inj)

end SubgroupMembership
