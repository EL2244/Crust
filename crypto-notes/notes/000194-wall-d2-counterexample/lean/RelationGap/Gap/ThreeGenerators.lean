import RelationGap.Gap

/-!
# Remark 7.1: three generators suffice for a gap

The third and fourth relations can be used to define a and b in terms of u, v and t.
-/

noncomputable section

namespace RelationGap

open Subgroup

namespace ThreeGenerators

abbrev F₃ : Type := FreeGroup (Fin 3)

def u : F₃ := .of 0
def v : F₃ := .of 1
def t : F₃ := .of 2
def a : F₃ := t⁻¹ * (u * v) ^ 3 * t
def b : F₃ := u⁻¹ * a

/-- The relators r₁, r₂ and r₅. -/
def relators : Fin 3 → F₃
  | 0 => a * b * a * (b * a * b)⁻¹
  | 1 => u * v * u * (v * u * v)⁻¹
  | 2 => a ^ 2

abbrev R₃ : Subgroup F₃ := normalClosure (Set.range relators)

def firstTwo (i : Fin 2) : R₃ := ⟨relators i.castSucc, subset_normalClosure ⟨_, rfl⟩⟩

theorem relations {M : Subgroup F₃} [M.Normal] (h : ∀ i, ↑(firstTwo i) ∈ M) : FourRelations (Γ := F₃ ⧸ M) a b u v t where
  ab := mul_inv_eq_one.1 ((QuotientGroup.eq_one_iff _).2 (h 0))
  uv := mul_inv_eq_one.1 ((QuotientGroup.eq_one_iff _).2 (h 1))
  u_eq := by simp [b]
  conj_a := by simp [a, mul_assoc]

theorem relations_R₃ : FourRelations (Γ := F₃ ⧸ R₃) a b u v t := relations fun i => (firstTwo i).2

theorem a_sq : (a : F₃ ⧸ R₃) ^ 2 = 1 := (QuotientGroup.eq_one_iff (a ^ 2)).2 (subset_normalClosure ⟨2, rfl⟩)

/-- The Tietze transformations. -/
theorem presents_G : Nonempty (F₃ ⧸ R₃ ≃* G) := by
  let f : F₃ →* G := FreeGroup.lift ![G.u, G.v, G.t]
  have hu : f u = G.u := FreeGroup.lift_apply_of
  have hv : f v = G.v := FreeGroup.lift_apply_of
  have ht : f t = G.t := FreeGroup.lift_apply_of
  have ha : f a = G.a := by simp [a, hu, hv, ht, ← G.relations.conj_a, mul_assoc]
  have hb : f b = G.b := by simp [b, hu, ha, G.relations.u_eq]
  have le : R₃ ≤ f.ker := normalClosure_le_normal <| Set.range_subset_iff.2 fun i => by
    fin_cases i <;> simp only [SetLike.mem_coe, MonoidHom.mem_ker, relators, map_mul, map_inv, map_pow, mul_inv_eq_one,
      ha, hb, hu, hv]
    exacts [G.relations.ab, G.relations.uv, G.a_sq]
  obtain ⟨g, hg⟩ := G.exists_hom relations_R₃ a_sq
  refine ⟨MonoidHom.toMulEquiv (QuotientGroup.lift R₃ f le) g ?_ (by apply G.hom_ext <;> simp [hg, ha, hb, hu, hv, ht])⟩
  exact QuotientGroup.monoidHom_ext _ <| FreeGroup.ext_hom _ _ fun
    | 0 => (congrArg g hu).trans hg.2.2.1
    | 1 => (congrArg g hv).trans hg.2.2.2.1
    | 2 => (congrArg g ht).trans hg.2.2.2.2

/-- The circular proof works as before. -/
theorem two_generate : Submodule.span (MonoidAlgebra ℤ (F₃ ⧸ R₃)) (Set.range fun i => RelationModule.of (firstTwo i)) = ⊤ :=
  RelationModule.span_eq_top _ fun M _ two commutators => by
    have twists := commutators (a ^ 2) ((QuotientGroup.eq_one_iff _).1 a_sq)
      (b ^ 2) ((QuotientGroup.eq_one_iff _).1 (relations_R₃.ab.pow_eq_one a_sq))
    have last : a ^ 2 ∈ M := (QuotientGroup.eq_one_iff _).1 ((relations two).circle ((QuotientGroup.eq_one_iff _).2 twists))
    exact normalClosure_le_normal (Set.range_subset_iff.2 (Fin.lastCases last two))

/-- The exponent sums of r₁ and r₂ are u and u − v. -/
theorem independent : IndependentModPrimes fun i => (firstTwo i).1 := by
  intro p _ m h
  have first : exponentSum (relators 0) = .single 0 1 := by simp [relators, b, u]; abel
  have second : exponentSum (relators 1) = .single 0 1 - .single 1 1 := by simp [relators, u, v]; abel
  have hu := h 0; have hv := h 1
  simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_two, firstTwo, first, second] at hu hv
  exact fun | 0 => (dvd_add_left hv).1 hu | 1 => hv

end ThreeGenerators

open ThreeGenerators in
/-- **Remark 7.1.** -/
theorem gap_with_three_generators : GapWithThreeGenerators :=
  ⟨R₃, inferInstance, presents_G,
    ⟨⟨_, two_generate⟩, fun _ ⟨_, hs⟩ => RelationModule.le_card_generators (fun i => (firstTwo i).2) independent hs⟩,
    ⟨relators, rfl⟩, fun _ ⟨_, h⟩ => card_generators_le ((QuotientGroup.quotientMulEquivOfEq h).trans presents_G.some)⟩

end RelationGap
