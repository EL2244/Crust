import PolynomialFactoring.Schemes.Definitions
import PolynomialFactoring.Schemes.Interdefinable

/-!
# The schemes conjecture makes a constant width suffice

On a class of points, the tuples with distinct entries of a configuration form a homogeneous scheme. A symmetry of one
of its classes, or a matching, would give two tuples of one class that are definable over each other. So a closed
configuration that has not told its points apart is a counterexample to the conjecture.
-/

noncomputable section

namespace PolynomialFactoring

namespace Configuration

variable {Ω P : Type} [Fintype Ω] [Fintype P] {w m s t : ℕ} {X : Configuration Ω w} {e : P → Ω}

/-- The extensions of `u` to a given class can be carried over to any tuple of the class of `u`. -/
theorem IsPart.extensions_le (part : X.IsPart e) (fits : s + t + shortLength < w) {u v : Fin s ↪ P}
    (alike : X.color (e ∘ u) = X.color (e ∘ v)) (π : Fin s ↪ Fin t) (c : ℕ) :
    {x : Fin t ↪ P | X.color (e ∘ x) = c ∧ π.trans x = u}.ncard ≤
      {x : Fin t ↪ P | X.color (e ∘ x) = c ∧ π.trans x = v}.ncard := by
  have hR := part.isCoherent (by omega)
  obtain ⟨σ, hσ⟩ :=
    part.matching (u := u) (v := v) t (by simp; omega) ((on_iff (by omega) Function.surjective_id).2 alike)
  have distinct (x : Fin t ↪ P) : (σ x).Injective := fun i j h =>
    x.injective (hR.equalities ((hR.equivalence _).symm (hσ x)) (i := .inr i) (j := .inr j) h)
  refine Set.ncard_le_ncard_of_injOn (fun x => ⟨σ x, distinct x⟩) ?_
    (fun x _ y _ h => DFunLike.coe_injective (σ.injective (congrArg DFunLike.coe h))) (Set.toFinite _)
  rintro x ⟨rfl, rfl⟩
  exact ⟨(hσ x t (by omega) .inr).symm,
    DFunLike.ext _ _ fun i => hR.equalities (hσ x) (i := .inr (π i)) (j := .inl i) rfl⟩

variable (part : X.IsPart e) (fits : 3 * m + shortLength < w)

/-- The scheme of a configuration. -/
def IsPart.scheme : Scheme P m where
  color u := X.color (e ∘ u)
  compatible _ alike i := X.parts (by omega) (by omega) alike i.succAbove
  regular _ alike _ c :=
    (part.extensions_le (by omega) alike _ c).antisymm (part.extensions_le (by omega) alike.symm _ c)
  invariant _ alike σ := X.parts (by omega) (by omega) alike σ

/-- If deleting entries is injective on a class, then the entries that are left define the whole tuple. -/
theorem IsPart.defines_of_injOn (hs : s ≤ m) (ht : t ≤ m) {u : Fin s ↪ P} {π : Fin t ↪ Fin s}
    (injective : Set.InjOn π.trans {v : Fin s ↪ P | (part.scheme fits).color v = (part.scheme fits).color u}) :
    (X.on e).Defines (u ∘ π) u := fun v r => by
  have hR := part.isCoherent (by omega)
  have distinct : v.Injective := fun i j h =>
    u.injective (hR.equalities ((hR.equivalence _).symm r) (i := .inr i) (j := .inr j) h)
  exact congrArg DFunLike.coe (injective (x₁ := u) (x₂ := ⟨v, distinct⟩) rfl (r s (by omega) .inr).symm
    (DFunLike.ext _ _ fun i => hR.equalities r (i := .inl i) (j := .inr (π i)) rfl))

variable (rigid : ∀ s ≤ m, ∀ u v : Fin s → P, X.color (e ∘ v) = X.color (e ∘ u) →
  (X.on e).Defines u v → (X.on e).Defines v u → u = v)
include rigid

theorem IsPart.scheme_isAntisymmetric : (part.scheme fits).IsAntisymmetric := fun s hs u σ alike => by
  have back : (X.on e).Defines (u ∘ σ) u := by
    simpa [Function.comp_def] using part.defines_comp (by omega) (u ∘ σ) σ.symm
  have equal := rigid s hs u (u ∘ σ) alike (part.defines_comp (by omega) u σ) back
  exact Equiv.ext fun i => u.injective (congrFun equal i).symm

theorem IsPart.scheme_not_hasMatching : ¬ (part.scheme fits).HasMatching := by
  rintro ⟨s, hs, u, t, π, ρ, -, -, ne, images, count⟩
  have ht : t ≤ s := by simpa using Fintype.card_le_of_injective π π.injective
  have first := part.defines_of_injOn fits hs (by omega) (Set.injOn_of_ncard_image_eq count (Set.toFinite _))
  have second :=
    part.defines_of_injOn fits hs (by omega) (Set.injOn_of_ncard_image_eq (images ▸ count) (Set.toFinite _))
  obtain ⟨v, hv, same⟩ := images.le ⟨u, rfl, rfl⟩
  have alike : X.color (e ∘ ρ.trans u) = X.color (e ∘ π.trans u) := same ▸ X.parts (by omega) (by omega) (Eq.symm hv) ρ
  have equal := rigid t (by omega) (u ∘ π) (u ∘ ρ) alike
    (part.defines_trans (by omega) first (part.defines_comp (by omega) u ρ))
    (part.defines_trans (by omega) second (part.defines_comp (by omega) u π))
  exact ne (DFunLike.ext _ _ fun i => u.injective (congrFun equal i))

end Configuration

/-- Under the schemes conjecture, one width suffices for any number of points. -/
theorem SchemesConjecture.constant_width (conjecture : SchemesConjecture) : ∃ η > 0, ∃ w, ∀ n, WidthSuffices η w n := by
  obtain ⟨m, conjecture⟩ := conjecture
  refine ⟨((2 * m + 3 : ℕ) : ℝ)⁻¹, inv_pos.2 (Nat.cast_pos.2 (by omega)), 3 * ((m + 1) ^ (2 * m + 3) + m + shortLength),
    fun _ Ω _ X _ closed => ?_⟩
  by_contra stuck
  obtain ⟨P, _, e, unsplit⟩ := X.exists_isUnsplit stuck
  have pos := shortLength_pos
  have large := unsplit.width_lt closed
  have fewer := Fintype.card_le_of_injective e unsplit.injective
  have rigid (s : ℕ) (hs : s ≤ m) (u v : Fin s → P) (alike : X.color (e ∘ v) = X.color (e ∘ u)) :=
    unsplit.eq_of_defines closed (by omega) (by omega) hs (u := u) (v := v)
      ((X.on_iff (by omega) Function.surjective_id).2 alike)
  exact unsplit.scheme_not_hasMatching (by omega) rigid
    (conjecture P _ (by omega) (fun u v => unsplit.alike u v) (unsplit.scheme_isAntisymmetric _ rigid))

end PolynomialFactoring
