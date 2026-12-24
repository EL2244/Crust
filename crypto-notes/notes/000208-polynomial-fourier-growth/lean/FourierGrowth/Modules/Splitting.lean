import FourierGrowth.Modules.Barcodes
import FourierGrowth.Modules.Derived
/-!
# With no variables, a complex is the sum of its cohomology (Fact 3.1 (f))

The top cohomology of a complex is attached to the rest by classes in Extⁱ with i ≥ 2. Over K[t] these vanish.
-/
noncomputable section
namespace FourierGrowth.𝒟
open CategoryTheory Limits DerivedCategory GradedModule Pretriangulated Abelian

variable {K : Type} [Field K] {M N : GradedModule K 0}

/-- Hom(M[i], N[j]) = Ext^(j - i)(M, N), which is zero for j < i. -/
theorem orthogonal_of_ext (hM : M.IsFinite) (hN : N.IsFinite) {i j : ℤ}
    (vanishes : ∀ k : ℕ, j = k + i → ∀ e : Ext.{1} M N k, e = 0) : (of hM)⟦i⟧ ⟂ (of hN)⟦j⟧ := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + i := ⟨j - i, by omega⟩
  suffices orth : (singleFunctor _ 0).obj M ⟂ ((singleFunctor _ 0).obj N)⟦k⟧ by
    let ι := (hasFiniteCohomology K 0).ι
    have : of hM ⟂ (of hN)⟦k⟧ :=
      (orthogonal_map_iff ι).1 (orth.congr (.refl _) ((ι.commShiftIso k).app (of hN)).symm)
    exact ((orthogonal_map_iff (shiftFunctor _ i)).2 this).congr (.refl _) (shiftAdd _ k i).symm
  intro f
  obtain neg | nonneg := lt_or_ge k 0
  · have := TStructure.t.isGE_shift ((singleFunctor _ 0).obj N) 0 k (-k)
    exact TStructure.t.zero f 0 (-k)
  · lift k to ℕ using nonneg
    exact Ext.homEquiv.symm.injective ((vanishes k rfl _).trans (vanishes k rfl _).symm)

/-- An object with cohomology in a single place is the shift of a module. -/
theorem exists_iso_shift (E : 𝒟 K 0) (i : ℤ) [standard.IsGE E i] [standard.IsLE E i] :
    ∃ (M : GradedModule K 0) (finite : M.IsFinite), Nonempty ((of finite)⟦-i⟧ ≅ E) := by
  have := (ObjectProperty.tStructure_isGE_iff ..).1 (standard.isGE_shift E i i 0)
  have := (ObjectProperty.tStructure_isLE_iff ..).1 (standard.isLE_shift E i i 0)
  obtain ⟨M, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE (E⟦i⟧).obj 0
  have finite : IsFinite M := (isFinite_H (E⟦i⟧) 0).of_iso
    ((homologyFunctor _ 0).mapIso e ≪≫ (singleFunctorCompHomologyFunctorIso _ 0).app M)
  exact ⟨M, finite, ⟨(shiftFunctor _ (-i)).mapIso (ObjectProperty.isoMk _ e.symm) ≪≫ shiftShiftNeg E i⟩⟩

/-- **Every object of D₀ is a direct sum of shifts of modules.** -/
@[elab_as_elim]
theorem induction_on_modules {motive : 𝒟 K 0 → Prop} (zero : ∀ E, IsZero E → motive E)
    (sum : ∀ (X E) (M : GradedModule K 0) (finite : M.IsFinite) (i : ℤ), (E ≅ X ⊞ (of finite)⟦i⟧) → motive X → motive E)
    (E : 𝒟 K 0) : motive E := by
  obtain ⟨⟨a, lower⟩, b, upper⟩ := E.property.1
  -- Along the way: a module that lies above `E` has no maps to E[1].
  suffices ∀ b ≥ a - 1, ∀ E, standard.IsGE E a → standard.IsLE E b →
      motive E ∧ ∀ (M : GradedModule K 0) (finite : M.IsFinite), ∀ i > b, (of finite)⟦-i⟧ ⟂ E⟦(1 : ℤ)⟧ from
    (this _ (le_max_right b _) E ((ObjectProperty.tStructure_isGE_iff ..).2 lower)
      ((ObjectProperty.tStructure_isLE_iff ..).2 (TStructure.t.isLE_of_le _ b _ (le_max_left ..)))).1
  intro b le
  induction b, le using Int.leInduction with
  | base =>
    intro E _ _
    have h := standard.isZero E (a - 1) a
    exact ⟨zero E h, fun _ _ _ _ => (Functor.map_isZero _ h).eq_zero_of_tgt⟩
  | succ b le ih =>
    intro E lower upper
    obtain ⟨X, Y, hX, hY, f, g, δ, t⟩ := standard.exists_triangle E b _ rfl
    have : standard.IsLE X b := ⟨hX⟩
    have : standard.IsGE Y (b + 1) := ⟨hY⟩
    have : standard.IsLE Y (b + 1) := standard.isLE₂ _ (rot_of_distTriang _ t) _ upper
      ((standard.isLE_shift_iff X (b + 2) 1 (b + 1)).2 (standard.isLE_of_le X b (b + 2)))
    have lowerX : standard.IsGE X a := standard.isGE₂ _ (inv_rot_of_distTriang _ t) _
      ((standard.isGE_shift_iff Y (a - 1) (-1) a).2 (standard.isGE_of_ge Y (a - 1) (b + 1))) lower
    obtain ⟨rest, orth⟩ := ih X lowerX ⟨hX⟩
    obtain ⟨N, hN, ⟨e⟩⟩ := exists_iso_shift Y (b + 1)
    obtain ⟨split, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ t ((orth N hN _ (lt_add_one b)).congr e (.refl _) δ)
    refine ⟨sum X E N hN _ (split ≪≫ biprod.mapIso (.refl X) e.symm) rest, fun M hM i lt => ?_⟩
    have := hM.hasProjectiveDimensionLT
    exact (((IsExtension.of_distinguished t).congr (.refl X) (.refl E) e.symm).shift 1).orthogonal_right
      (orth M hM i (by omega)) <| .congr (e := .refl _) (e' := shiftAdd ..) <|
        orthogonal_of_ext hM hN fun k _ e => e.eq_zero_of_hasProjectiveDimensionLT 2 (by omega)

end FourierGrowth.𝒟
