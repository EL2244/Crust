import FourierGrowth.Modules.Derived
/-!
# Euler characteristics

An exact functor Φ from modules to vector spaces gives every object `E` of Dₙ the Euler characteristic
Σ (-1)ⁱ dim Φ(Hⁱ E). It is additive, by the long exact sequence. Both the central charge and the function r_E are
made of such numbers.
-/
noncomputable section
namespace FourierGrowth
open CategoryTheory Limits DerivedCategory GradedModule Module Function

/-! ## Alternating sums -/

/-- Σ (-1)ⁱ aᵢ. -/
def alternating (a : ℤ → ℕ) : ℤ := ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * a i

theorem alternating_add {s a b : ℤ → ℕ} (finite : (support s).Finite) (sum : ∀ i, s i = a i + b i) :
    alternating s = alternating a + alternating b := by
  simp only [alternating, sum, Nat.cast_add, mul_add]
  apply finsum_add_distrib <;> exact finite.subset fun i => by simp +contextual [sum]

theorem alternating_shift (a : ℤ → ℕ) : alternating (fun i => a (i + 1)) = -alternating a := by
  rw [alternating, alternating, ← finsum_neg_distrib]
  exact finsum_eq_of_bijective (· + 1) (Equiv.addRight _).bijective fun i => by simp [Int.negOnePow_succ]

theorem alternating_single {a : ℤ → ℕ} (zero : ∀ i ≠ 0, a i = 0) : alternating a = a 0 :=
  (finsum_eq_single _ 0 fun i ne => by simp [zero i ne]).trans (one_mul _)

/-! ## Ranks -/

variable {K : Type} [Field K] {m n : ℕ} {U V W : ModuleCat.{0} K}

/-- The rank of a linear map. -/
def rank (f : V ⟶ W) : ℕ := finrank K (LinearMap.range f.hom)

theorem rank_epi_comp (p : U ⟶ V) [Epi p] (f : V ⟶ W) : rank (p ≫ f) = rank f := by
  rw [rank, ModuleCat.hom_comp, LinearMap.range_comp_of_range_eq_top _ (ModuleCat.range_eq_top_of_epi p), rank]

theorem rank_comp_mono (f : U ⟶ V) (j : V ⟶ W) [Mono j] : rank (f ≫ j) = rank f := by
  rw [rank, ModuleCat.hom_comp, LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective _ ((ModuleCat.mono_iff_injective j).1 ‹_›) _).finrank_eq.symm

theorem rank_of_mono (j : V ⟶ W) [Mono j] : rank j = finrank K V :=
  LinearMap.finrank_range_of_inj ((ModuleCat.mono_iff_injective j).1 ‹_›)

theorem finrank_of_isZero (zero : IsZero V) : finrank K V = 0 :=
  have := ModuleCat.subsingleton_of_isZero zero
  finrank_zero_of_subsingleton

theorem rank_of_isZero (f : V ⟶ W) (zero : IsZero W) : rank f = 0 :=
  have := ModuleCat.subsingleton_of_isZero zero
  finrank_zero_of_subsingleton

theorem finrank_of_exact {S : ShortComplex (ModuleCat.{0} K)} (exact : S.Exact) (_ : FiniteDimensional K S.X₂) :
    finrank K S.X₂ = rank S.g + rank S.f := by
  rw [rank, rank, exact.moduleCat_range_eq_ker, LinearMap.finrank_range_add_finrank_ker]

/-! ## The Euler characteristic -/

variable (Φ : GradedModule K n ⥤ ModuleCat.{0} K)

/-- Σ (-1)ⁱ dim Φ(Hⁱ E). -/
def euler (E : 𝒟 K n) : ℤ := GradedObject.eulerChar (.up ℤ) fun i => Φ.obj (E.H i)

theorem euler_def (E : 𝒟 K n) : euler Φ E = alternating fun i => finrank K (Φ.obj (E.H i)) := rfl

theorem euler_lift (F : GradedModule K m ⥤ GradedModule K n) [F.Additive] [F.PreservesHomology] [𝒟.PreservesFinite F]
    (E : 𝒟 K m) : euler Φ ((𝒟.lift F).obj E) = euler (F ⋙ Φ) E :=
  congrArg alternating (funext fun i => (Φ.mapIso (𝒟.homologyLift F E i)).toLinearEquiv.finrank_eq)

variable [Φ.Additive]

theorem finite_support_finrank (E : 𝒟 K n) : (support fun i => finrank K (Φ.obj (E.H i))).Finite :=
  E.finite_support.subset fun _ ne zero => ne (finrank_of_isZero (Φ.map_isZero zero))

theorem euler_of {M : GradedModule K n} (finite : M.IsFinite) : euler Φ (.of finite) = finrank K (Φ.obj M) := by
  rw [euler_def, alternating_single fun _ ne => finrank_of_isZero (Φ.map_isZero (𝒟.isZero_homology_single M ne))]
  exact congrArg _ (Φ.mapIso ((singleFunctorCompHomologyFunctorIso _ 0).app M)).toLinearEquiv.finrank_eq

open HomologySequence in
/-- In the long exact sequence, each dimension is the sum of the ranks of the two adjacent maps. -/
theorem euler_additive [Φ.PreservesHomology] (finite : ∀ M, IsFinite M → FiniteDimensional K (Φ.obj M)) :
    IsAdditive (euler Φ) := by
  rintro X E Y ⟨f, g, h, t⟩
  replace t := (hasFiniteCohomology K n).ι.map_distinguished _ t
  have first := alternating_add (s := fun i => finrank K (Φ.obj (𝒟.H X (i + 1))))
    ((finite_support_finrank Φ X).preimage (add_left_injective 1).injOn) fun i =>
    finrank_of_exact ((exact₁ _ t i (i + 1) rfl).map Φ) (finite _ (𝒟.isFinite_H X _))
  have second := alternating_add (finite_support_finrank Φ E) fun i =>
    finrank_of_exact ((exact₂ _ t i).map Φ) (finite _ (𝒟.isFinite_H E _))
  have third := alternating_add (finite_support_finrank Φ Y) fun i =>
    finrank_of_exact ((exact₃ _ t i (i + 1) rfl).map Φ) (finite _ (𝒟.isFinite_H Y _))
  replace first := ((alternating_shift fun i => finrank K (Φ.obj (𝒟.H X i))).symm.trans first).trans <|
    congrArg (· + _) (alternating_shift fun i => rank (Φ.map ((homologyFunctor _ i).map f.hom)))
  have cancel {x e y a b c : ℤ} : -x = -a + c → e = b + a → y = c + b → e = x + y := by omega
  exact cancel first second third

end FourierGrowth
