import FourSphere.Groups.Amalgams

/-!
# The groups of the manifolds and of the knots

These are the two group-theoretic steps of Section 7.2. If the test element `u` and the meridian `μ` generate a free
group, then the fundamental group of `Σ_w` is an amalgam of two copies of the knot group `G`, and the group of `K_w` is
an HNN extension of `G`. Either way `G` survives, and the free group with it.
-/
namespace FourSphere

open Monoid Monoid.Coprod
open scoped commutatorElement

variable {G H K L : Type} [Group G] [Group H] [Group K] [Group L] {u μ : G}

theorem FreePair.symm (free : FreePair u μ) : FreePair μ u := by
  have : ⇑(FreeGroup.lift ![μ, u]) = FreeGroup.lift ![u, μ] ∘ FreeGroup.map (Equiv.swap 0 1) := funext fun g => by
    rw [Function.comp_apply, FreeGroup.lift_map]
    exact congrArg (FreeGroup.lift · g) (funext fun i => by fin_cases i <;> rfl)
  rw [FreePair, this]
  exact Function.Injective.comp free (FreeGroup.map_injective (Equiv.injective _))

/-- A nontrivial word in a free pair has infinite order. -/
theorem FreePair.orderOf_eq_zero (free : FreePair u μ) {w : FreeGroup (Fin 2)} (ne : w ≠ 1) :
    orderOf (FreeGroup.lift ![u, μ] w) = 0 :=
  (orderOf_injective _ free w).trans (orderOf_eq_zero_iff.2 (not_isOfFinOrder_of_isMulTorsionFree ne))

/-- A pair stays free in a quotient if it is free in some group where the relators hold. -/
theorem IsQuotientBy.containsFreeGroup {f : K →* H} {s : Set K} (quot : IsQuotientBy f s) (g : K →* L)
    (kills : ∀ r ∈ s, g r = 1) {a b : K} (free : FreePair (g a) (g b)) : ContainsFreeGroup H := by
  obtain ⟨k, hk⟩ := quot.exists_lift g kills
  rw [← hk, ← hk] at free
  exact (free.of_map k).containsFreeGroup

/-! ## Two copies that hold each other up -/

/-- The two relators of `π₁(Σ_w)`: the meridian of each copy equals the test element of the other. -/
def crossRelators (μ u : G) : Set (G ∗ G) := {inl μ * (inr u)⁻¹, inr μ * (inl u)⁻¹}

/-- The group of `Σ_w` is perfect, since the meridians become commutators. -/
theorem IsQuotientBy.cross_perfect {f : G ∗ G →* H} (quot : IsQuotientBy f (crossRelators μ u))
    (top : Subgroup.normalClosure {μ} = ⊤) (hu : u ∈ commutator G) : Group.IsPerfect H := by
  have copy (i j : G →* G ∗ G) (relator : i μ * (j u)⁻¹ ∈ crossRelators μ u) (g : G) : f (i g) ∈ commutator H := by
    have test : commutator G ≤ (commutator H).comap (f.comp j) := Subgroup.commutator_le.2 fun a _ b _ => by
      rw [Subgroup.mem_comap, map_commutatorElement]
      exact Subgroup.commutator_mem_commutator trivial trivial
    have eq : f (i μ) = f (j u) := by simpa [mul_inv_eq_one] using quot.eq_one relator
    have : Subgroup.normalClosure {μ} ≤ (commutator H).comap (f.comp i) :=
      Subgroup.normalClosure_le_normal (by simpa [eq] using test hu)
    exact this (top.ge trivial)
  refine ⟨(Subgroup.eq_top_iff' _).2 (quot.surjective.forall.2 fun x => ?_)⟩
  exact x.induction_on (copy inl inr (.inl rfl)) (copy inr inl (.inr rfl)) fun _ _ => by simpa using mul_mem

/-- The group of `Σ_w` is an amalgam over a free group. -/
theorem IsQuotientBy.cross_containsFreeGroup {f : G ∗ G →* H} (quot : IsQuotientBy f (crossRelators μ u))
    (free : FreePair u μ) : ContainsFreeGroup H := by
  obtain ⟨E, _, i, j, inj, -, glue⟩ := exists_amalgam (FreeGroup.lift ![u, μ]) (FreeGroup.lift ![μ, u]) fun w =>
    (map_eq_one_iff _ free).trans (map_eq_one_iff _ free.symm).symm
  have hu : i u = j μ := by simpa using glue (.of 0)
  have hμ : i μ = j u := by simpa using glue (.of 1)
  exact quot.containsFreeGroup (Coprod.lift i j) (by simp [crossRelators, hu, hμ]) (a := inl u) (b := inl μ) (free.map inj)

/-! ## One more meridian -/

/-- The group of `K_w` is an HNN extension, in which the new meridian conjugates `u⁻¹ μ` to `u⁻¹`. -/
theorem IsQuotientBy.hnn_containsFreeGroup {f : G ∗ Multiplicative ℤ →* H}
    (quot : IsQuotientBy f {inl μ * ⁅(inl u : G ∗ Multiplicative ℤ), (inr (.ofAdd 1) : G ∗ Multiplicative ℤ)⁆⁻¹})
    (free : FreePair u μ) : ContainsFreeGroup H := by
  have first : orderOf (u⁻¹ * μ) = 0 := by simpa using free.orderOf_eq_zero (w := (.of 0)⁻¹ * .of 1) (by decide)
  have second : orderOf u⁻¹ = 0 := by simpa using free.orderOf_eq_zero (w := (.of 0)⁻¹) (by decide)
  obtain ⟨E, _, i, ν, inj, hν⟩ := exists_conjugator (zpowersHom G (u⁻¹ * μ)) (zpowersHom G u⁻¹) fun _ => by
    simp only [zpowersHom_apply, ← orderOf_dvd_iff_zpow_eq_one, first, second]
  have eq : ((i u)⁻¹ * i μ) ^ᶜ ν = (i u)⁻¹ := by simpa using hν (.ofAdd 1)
  have : ⁅i u, ν⁆ = i μ := by rw [commutatorElement_def, ← eq]; simp [conjBy, mul_assoc]
  exact quot.containsFreeGroup (Coprod.lift i (zpowersHom _ ν))
    (by simp [-commutatorElement_inv, map_commutatorElement, this]) (a := inl u) (b := inl μ) (free.map inj)

end FourSphere
