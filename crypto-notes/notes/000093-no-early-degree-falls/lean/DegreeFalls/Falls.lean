import DegreeFalls.Falls.Lifting
import DegreeFalls.Statements

/-!
# Regular systems have no degree falls (Lemma 5.1)
-/

namespace DegreeFalls
open Finset Λ

section
variable {V ι : Type} {F : ι → BoolPoly V} {P : BoolPoly V} {D : ℕ}

theorem mac_eq_products (F : ι → BoolPoly V) (d : ℕ) : Mac F d = products F fun _ => {s | #s + 2 ≤ d} := rfl

theorem mac_one (F : ι → BoolPoly V) : Mac F 1 = ⊥ :=
  le_bot_iff.1 (products_le (A := fun _ => {s | #s + 2 ≤ 1}) fun _ s (_ : #s + 2 ≤ 1) => by omega)

variable [DecidableEq V]

/-- Without a degree fall, `Mac(D)` already contains everything that can be derived within degree `D`. -/
theorem Derivable.mem_mac (derivable : Derivable F D P) (hD : 2 ≤ D) (none : ¬ HasDegreeFall F D) : P ∈ Mac F D := by
  induction derivable with
  | equation i => exact Submodule.subset_span ⟨∅, i, hD, (one_mul _).symm⟩
  | add _ _ hP hQ => exact add_mem hP hQ
  | @mul P u d e _ hP hu le ih =>
    have low : P ∈ Mac F d := by_contra fun new => none ⟨P, ih, d, hP, new⟩
    rw [mac_eq_products] at low ⊢
    refine products_le (N := Submodule.comap (LinearMap.mulLeft 𝔽₂ u) (products F fun _ => {s | #s + 2 ≤ D}))
      (fun i s hs => ?_) low
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply, ← mul_assoc]
    refine mul_mem_products (BoolPoly.mul_mem_supported (BoolPoly.hasDegreeLE_iff.1 hu)
      (BoolPoly.monomial_mem_supported hs) fun t (ht : #t ≤ e) s (hs : #s + 2 ≤ d) => ?_)
    have := card_union_le t s
    exact (by omega : #(t ∪ s) + 2 ≤ D)

/-- **Lemma 5.1.** If the quadratic parts are regular up to `D`, then a member of `Mac(D)` of degree `d` lies in
`Mac(d)`. -/
theorem Regular.not_hasDegreeFall [Fintype V] [Fintype ι] {f : ι → Λ 𝔽₂ V}
    (reg : Regular (fun _ => 1) (fun _ => 2) (Set.Iic D) ⊥ f univ) (form : ∀ i, f i ∈ forms 𝔽₂ (fun _ => 1) 2)
    (parts : ∀ i, HasDegreeLE (F i - toBoolPoly (f i)) 1) : ¬ HasDegreeFall F D := by
  have tops : HasTopForms (fun _ => 1) (fun _ => 2) univ F f := by
    refine ⟨fun i => supported_mono (fun t ht => by simpa using ht) (form i),
      fun i => BoolPoly.supported_mono ?_ (BoolPoly.hasDegreeLE_iff.1 (parts i))⟩
    exact fun t (ht : #t ≤ 1) => ⟨subset_univ t, ht, by rw [degree_one]; omega⟩
  have same (d) : Mac F d = products F (multipliers (fun _ => 1) (fun _ => 2) univ (Set.Iic d)) := by
    rw [mac_eq_products]
    exact congrArg _ (funext fun _ => by simp [multipliers])
  rintro ⟨P, mem, d, deg, new⟩
  rw [same] at mem new
  exact new (tops.mem_products (isLowerSet_Iic D) (isLowerSet_Iic d)
    (fun ω hω => by simpa using reg.mono (Set.singleton_subset_iff.2 hω)) mem
    (by simpa using BoolPoly.hasDegreeLE_iff.1 deg))

end

variable {M m n D : ℕ}

theorem Quadratics.RegularUpTo.not_hasDegreeFall {f : Quadratics M n} {F : Fin M → BoolPoly (Fin n)}
    (reg : f.RegularUpTo D) (parts : f.ArePartsOf F) : ¬ HasDegreeFall F D :=
  (Quadratics.regularUpTo_iff.1 reg).not_hasDegreeFall f.graded.form fun i => by
    simpa only [Quadratics.form, map_sum, map_smul, toBoolPoly_monomial] using parts i

theorem Bilinears.not_hasDegreeFall {f : Bilinears M m n} {F : Fin M → BoolPoly (Fin m ⊕ Fin n)}
    (reg : ∀ a b, a + b = D → f.RegularUpTo a b) (parts : f.ArePartsOf F) : ¬ HasDegreeFall F D :=
  (Bilinears.regular_total reg).not_hasDegreeFall f.form_quadratic fun i => by
    simpa only [Bilinears.form, ← monomial_pair Sum.inl_ne_inr, map_sum, map_smul, toBoolPoly_monomial] using parts i

/-- **Lemma 5.1 and its consequence for derivations.** -/
theorem regularity_excludes_falls : RegularityExcludesFalls := by
  intro n M D f F hD parts reg
  have none := reg.not_hasDegreeFall parts
  refine ⟨none, fun P derivable => ⟨derivable.mem_mac hD none, fun linear => by_contra fun nonzero => ?_⟩⟩
  refine none ⟨P, derivable.mem_mac hD none, 1, linear, ?_⟩
  rwa [mac_one]

end DegreeFalls
