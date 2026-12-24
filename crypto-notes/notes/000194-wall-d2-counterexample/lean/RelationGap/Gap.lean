import RelationGap.RelationModule
import RelationGap.Tower.Presentations
import RelationGap.Group

/-!
# Theorem 1.2: the relation gap

A presentation of G with more generators than relators would have an almost acyclic complex, which the tower forbids. Since
the tower was built for presentations, this theorem uses no topology.
-/

noncomputable section

namespace RelationGap

open Subgroup Finsupp

variable {S J : Type} {r : J → FreeGroup S}

/-- **Theorem 1.3, for presentations.** The element a has order two and lies in no finitely generated perfect subgroup. -/
theorem not_independent_of_presents_G (e : PresentedGroup (Set.range r) ≃* G) : ¬ IndependentModPrimes r := fun h => by
  obtain ⟨P, fg, perfect, mem⟩ := howie_for_presentations h (e.symm G.a) (by rw [← map_pow, G.a_sq, map_one])
  have : G.a ∈ P.map e.toMonoidHom := ⟨_, mem, e.apply_symm_apply _⟩
  rw [G.eq_bot_of_perfect _ (fg_map fg _) (.map _), mem_bot] at this
  simpa [this] using G.orderOf_a

/-- The circular proof convinces homology, but it is not a proof, because the complex of the first four relators is almost
acyclic, and so its group is not G. (The paper argues instead that F/N is torsion-free.) -/
theorem circular_proof : CircularProof := by
  have four (i) : firstFour i ∈ N ⊔ ⁅R, R⁆ := mem_sup_left (firstFour_mem_N i)
  refine ⟨(sup_le N_le_R (commutator_le_self R)).antisymm <|
    R_le four (fifth_relator_mem _ four fun x hx y hy => mem_sup_right (commutator_mem_commutator hx hy)), fun h => ?_⟩
  exact not_independent_of_presents_G (QuotientGroup.quotientMulEquivOfEq (N_le_R.antisymm (R_le firstFour_mem_N h)))
    firstFour_independent

/-- A homomorphism from G to an abelian group is determined by its value on t. So a 1-cochain of a presentation of G that
vanishes on the relators and on a word for t is zero. -/
theorem cochain_eq_zero (e : PresentedGroup (Set.range r) ≃* G) {t : FreeGroup S} (ht : PresentedGroup.mk _ t = e.symm G.t)
    {M : Type} [AddCommGroup M] {c : S → M} (relators : ∀ j, linearCombination ℤ c (exponentSum (r j)) = 0)
    (hc : linearCombination ℤ c (exponentSum t) = 0) : c = 0 := by
  have value := toAdd_lift_eq_exponentSum fun s => Multiplicative.ofAdd (c s)
  let θ : PresentedGroup (Set.range r) →* Multiplicative M :=
    PresentedGroup.toGroup (f := fun s => Multiplicative.ofAdd (c s))
      (Set.forall_mem_range.2 fun j => toAdd_eq_zero.1 ((value _).trans (relators j)))
  have θt : θ (e.symm G.t) = 1 := ht ▸ (value t).trans hc
  ext s
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (e (.of s))
  have : θ (e.symm w) = θ (e.symm G.t) ^ (height w).toAdd :=
    let f := θ.comp e.symm.toMonoidHom
    eq_pow_height (f := f.comp (QuotientGroup.mk' R)) (G.relations.map f) (mul_comm _ _) w
  simpa [θt, hw, θ] using this

/-- With fewer relators than generators, counting shows that every 2-cochain modulo p is a coboundary. So there is
no nonzero 2-cycle modulo p. -/
theorem independent_of_few_relators [Fintype S] [Fintype J] (e : PresentedGroup (Set.range r) ≃* G)
    (few : Fintype.card J < Fintype.card S) : IndependentModPrimes r := by
  classical
  intro p prime m cycle j
  have : NeZero p := ⟨prime.ne_zero⟩
  obtain ⟨t, ht⟩ := PresentedGroup.mk_surjective _ (e.symm G.t)
  let δ (c : S → ZMod p) (i : Option J) : ZMod p := linearCombination ℤ c (exponentSum (i.elim t r))
  have injective : δ.Injective := fun c c' same => by
    have (i : Option J) : δ (c - c') i = 0 := by
      simpa [δ, linearCombination_apply, sum_fintype, mul_sub, sub_eq_zero] using congrFun same i
    exact sub_eq_zero.1 (cochain_eq_zero e ht (fun j => this (some j)) (this none))
  have bijective : δ.Bijective := (Fintype.bijective_iff_injective_and_card δ).2
    ⟨injective, (Fintype.card_le_of_injective δ injective).antisymm (by simpa using Nat.pow_le_pow_right prime.pos few)⟩
  obtain ⟨c, hc⟩ := bijective.2 fun i => if i = some j then 1 else 0
  have dual (i) : linearCombination ℤ c (exponentSum (r i)) = if i = j then 1 else 0 := by
    simpa [δ] using congrFun hc (some i)
  have : linearCombination ℤ c (linearCombination ℤ (fun j => exponentSum (r j)) m) = 0 := by
    rw [linearCombination_apply]
    exact Finset.sum_eq_zero fun s _ => by simp [(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 (cycle s)]
  rw [linearCombination_apply (l := m), Finsupp.sum_fintype _ _ (by simp), map_sum] at this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by simpa [dual] using this)

/-- A presentation of G has at least as many relators as generators. -/
theorem card_generators_le [Fintype S] {m : ℕ} {r : Fin m → FreeGroup S} (e : PresentedGroup (Set.range r) ≃* G) :
    Fintype.card S ≤ m :=
  not_lt.1 fun few => not_independent_of_presents_G e (independent_of_few_relators e (by simpa))

instance : Fintype Generator := ⟨{.a, .b, .u, .v, .t}, fun x => by cases x <;> simp⟩

theorem gap_of_one : GapOfOne :=
  ⟨least_module_generators, ⟨relator, rfl⟩, fun _ ⟨_, h⟩ => card_generators_le (QuotientGroup.quotientMulEquivOfEq h)⟩

/-- Numbering the generators does not change the group. -/
theorem hasPresentation [Fintype S] {m : ℕ} (r : Fin m → FreeGroup S) :
    HasPresentation (PresentedGroup (Set.range r)) (Fintype.card S) m := by
  have e := Fintype.equivFin S
  refine ⟨FreeGroup.freeGroupCongr e ∘ r, ?_⟩
  rw [Set.range_comp]
  exact ⟨(PresentedGroup.equivPresentedGroup _ e).symm⟩

theorem deficiency_zero : DeficiencyZero :=
  ⟨⟨5, 5, hasPresentation relator, rfl⟩, by rintro _ ⟨n, m, ⟨r, ⟨e⟩⟩, rfl⟩; simpa using card_generators_le e⟩

end RelationGap
