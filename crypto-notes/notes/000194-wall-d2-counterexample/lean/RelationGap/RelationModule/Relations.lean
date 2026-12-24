import RelationGap.Background.Groups.ExponentSums
import RelationGap.RelationModule.Braids

/-!
# The first four relations, and Lemma 3.2 on the abelianization
-/

namespace RelationGap

open Subgroup

variable {Γ : Type} [Group Γ]

/-- Five elements of a group satisfy the first four relations of G. -/
structure FourRelations (a b u v t : Γ) : Prop where
  ab : Braid a b
  uv : Braid u v
  u_eq : u = a * b⁻¹
  conj_a : t * a * t⁻¹ = (u * v) ^ 3

theorem FourRelations.map {Q : Type} [Group Q] {a b u v t : Γ} (h : FourRelations a b u v t) (f : Γ →* Q) :
    FourRelations (f a) (f b) (f u) (f v) (f t) :=
  ⟨h.ab.map f, h.uv.map f, by simpa using congrArg f h.u_eq, by simpa using congrArg f h.conj_a⟩

theorem fourRelations_iff (f : F →* Γ) :
    FourRelations (f F.a) (f F.b) (f F.u) (f F.v) (f F.t) ↔ ∀ i, f (firstFour i) = 1 := by
  have : (∀ i, f (firstFour i) = 1) ↔
      f (relator 0) = 1 ∧ f (relator 1) = 1 ∧ f (relator 2) = 1 ∧ f (relator 3) = 1 :=
    ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun | h, 0 => h.1 | h, 1 => h.2.1 | h, 2 => h.2.2.1 | h, 3 => h.2.2.2⟩
  simp only [this, relator, map_mul, map_inv, map_pow, mul_inv_eq_one]
  exact ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩, fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩⟩

theorem fourRelations_quotient {M : Subgroup F} [M.Normal] (h : ∀ i, firstFour i ∈ M) :
    FourRelations (Γ := F ⧸ M) F.a F.b F.u F.v F.t :=
  (fourRelations_iff (QuotientGroup.mk' M)).2 fun i => (QuotientGroup.eq_one_iff _).2 (h i)

theorem relator_mem_R (i : Fin 5) : relator i ∈ R := subset_normalClosure ⟨i, rfl⟩

theorem firstFour_mem_R (i : Fin 4) : firstFour i ∈ R := relator_mem_R _

theorem firstFour_mem_N (i : Fin 4) : firstFour i ∈ N := subset_normalClosure ⟨i, rfl⟩

theorem N_le_R : N ≤ R := normalClosure_le_normal (Set.range_subset_iff.2 firstFour_mem_R)

theorem R_le {M : Subgroup F} [M.Normal] (four : ∀ i, firstFour i ∈ M) (fifth : relator 4 ∈ M) : R ≤ M :=
  normalClosure_le_normal (Set.range_subset_iff.2 (Fin.lastCases fifth four))

/-! ## The abelianization -/

/-- The exponent sum of t. -/
def height : F →* Multiplicative ℤ := FreeGroup.lift fun x => if x = .t then .ofAdd 1 else 1

theorem R_le_ker_height : R ≤ height.ker :=
  normalClosure_le_normal (Set.range_subset_iff.2 (by decide : ∀ i, height (relator i) = 1))

/-- As soon as a and b commute, the first four relations kill everything but t. -/
theorem eq_pow_height {f : F →* Γ} (h : FourRelations (f F.a) (f F.b) (f F.u) (f F.v) (f F.t))
    (hc : Commute (f F.a) (f F.b)) (w : F) : f w = f F.t ^ (height w).toAdd := by
  have hab : f F.a = f F.b := h.ab.eq_of_commute hc
  have hu : f F.u = 1 := by rw [h.u_eq, hab, mul_inv_cancel]
  have hv : f F.v = 1 := by simpa [hu] using h.uv.pow_eq_one (n := 1)
  have ha : f F.a = 1 := by simpa [hu, hv] using h.conj_a
  suffices f = (zpowersHom Γ (f F.t)).comp height from DFunLike.congr_fun this w
  refine FreeGroup.ext_hom _ _ fun x => ?_
  cases x <;> simp [height, zpowersHom_apply]
  exacts [ha, hab.symm.trans ha, hu, hv, rfl]

/-- **Lemma 3.2.** For N ≤ M ≤ R, the exponent sum of t identifies the abelianization of F/M with ℤ. -/
theorem mem_commutator_iff_height {M : Subgroup F} [M.Normal] (hN : ∀ i, firstFour i ∈ M) (hR : M ≤ R) (w : F) :
    (w : F ⧸ M) ∈ _root_.commutator (F ⧸ M) ↔ height w = 1 := by
  refine ⟨fun hw => Abelianization.commutator_subset_ker (QuotientGroup.lift M height (hR.trans R_le_ker_height)) hw,
    fun hw => Abelianization.ker_of (F ⧸ M) ▸ ?_⟩
  exact (eq_pow_height (f := Abelianization.of.comp (QuotientGroup.mk' M))
    ((fourRelations_quotient hN).map Abelianization.of) (.all _ _) w).trans (by simp [hw])

theorem abelianization_quotient {M : Subgroup F} [M.Normal] (hN : ∀ i, firstFour i ∈ M) (hR : M ≤ R) :
    Nonempty (Abelianization (F ⧸ M) ≃* Multiplicative ℤ) := by
  let φ := QuotientGroup.lift M height (hR.trans R_le_ker_height)
  have onto : Function.Surjective φ := fun n => ⟨(F.t ^ n.toAdd : F), by simp [φ, height, F.t, ← ofAdd_zsmul]⟩
  have ker : _root_.commutator (F ⧸ M) = φ.ker :=
    Subgroup.ext (QuotientGroup.mk_surjective.forall.2 (mem_commutator_iff_height hN hR))
  exact ⟨(QuotientGroup.quotientMulEquivOfEq ker).trans (QuotientGroup.quotientKerEquivOfSurjective φ onto)⟩

/-- The abelianization of G is infinite cyclic. -/
theorem abelianization_G : Nonempty (Abelianization G ≃* Multiplicative ℤ) :=
  abelianization_quotient firstFour_mem_R le_rfl

/-- So is that of F/N. -/
theorem abelianization_firstFour : Nonempty (Abelianization (F ⧸ N) ≃* Multiplicative ℤ) :=
  abelianization_quotient firstFour_mem_N N_le_R

/-- The exponent sums of the first four relators are a − b, u − v, u − a + b and a − 3u − 3v. They span a, b, u, v. -/
theorem firstFour_independent : IndependentModPrimes firstFour := by
  intro p _ m h
  have ha := h .a; have hb := h .b; have hu := h .u; have hv := h .v
  simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_four, firstFour, relator, F.a, F.b, F.u, F.v,
    F.t, Finsupp.single_apply] at ha hb hu hv
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨u, hu⟩, ⟨v, hv⟩⟩ := And.intro ha (And.intro hb (And.intro hu hv))
  exact fun
    | 0 => ⟨u + v + 6 * a + 5 * b, by linear_combination hu + hv + 6 * ha + 5 * hb⟩
    | 1 => ⟨-v - 3 * a - 3 * b, by linear_combination -hv - 3 * ha - 3 * hb⟩
    | 2 => ⟨u + v + 6 * a + 6 * b, by linear_combination hu + hv + 6 * ha + 6 * hb⟩
    | 3 => ⟨a + b, by linear_combination ha + hb⟩

end RelationGap
