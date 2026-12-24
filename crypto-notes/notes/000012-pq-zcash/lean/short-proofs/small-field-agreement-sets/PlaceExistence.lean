import CubicLemma
/-! Places exist, on any extension field of an algebraically closed field. -/
open Polynomial
namespace ShortAgreementSets
variable {K E : Type*} [Field K] [Field E] [Algebra K E]

theorem exists_place [IsAlgClosed K] (t : E) (ht : ∀ c, t ≠ algebraMap K E c) (y : K) :
    ∃ P : Place K E, P.Lim t y := by
  let Fn : Subalgebra K (E × K) → Prop := fun G => ∀ c, ((0 : E), c) ∈ G → c = 0
  have h0 : Fn (Algebra.adjoin K {(t, y)}) := fun c hc => by
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hc
    obtain ⟨p, hp⟩ := hc
    have h1 : aeval t p = 0 := by
      simpa using (aeval_algHom_apply (AlgHom.fst K E K) (t, y) p).trans (congrArg Prod.fst hp)
    by_cases h : p = 0
    · simpa [h] using (congrArg Prod.snd hp).symm
    · obtain ⟨d, hd⟩ := minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible K
        (minpoly.irreducible (IsAlgebraic.isIntegral ⟨p, h, h1⟩)))
      exact absurd hd.symm (ht d)
  obtain ⟨G, hG, hmax⟩ := zorn_le_nonempty₀ {G | Fn G} (fun c hc hch z hz => by
    haveI : Nonempty c := ⟨⟨z, hz⟩⟩
    refine ⟨⨆ i : c, i.1, fun a ha => ?_, fun w hw => le_iSup (fun i : c => i.1) ⟨w, hw⟩⟩
    rw [← SetLike.mem_coe, Subalgebra.coe_iSup_of_directed hch.directed] at ha
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ha
    exact hc i.2 a hi) _ h0
  let f : G →+* E := (RingHom.fst E K).comp G.val.toRingHom
  let g : G →+* K := (RingHom.snd E K).comp G.val.toRingHom
  have fg : ∀ a, f a = 0 → g a = 0 := fun a h =>
    hmax.prop _ (by rw [← h]; exact a.2)
  have ext : ∀ x c, (∀ p : G[X], p.eval₂ f x = 0 → p.eval₂ g c = 0) → (x, c) ∈ G := fun x c h => by
    have : Fn ((Algebra.adjoin G {(x, c)}).restrictScalars K) := fun d hd => by
      rw [Subalgebra.mem_restrictScalars, Algebra.adjoin_singleton_eq_range_aeval] at hd
      obtain ⟨p, hp⟩ := hd
      exact ((hom_eval₂ p G.val.toRingHom (RingHom.snd E K) (x, c)).symm.trans
        (congrArg Prod.snd hp)).symm.trans (h p ((hom_eval₂ p G.val.toRingHom (RingHom.fst E K)
          (x, c)).symm.trans (congrArg Prod.fst hp)))
    exact hmax.le_of_ge this (fun a ha => (Algebra.adjoin G {(x, c)}).algebraMap_mem ⟨a, ha⟩)
      (Algebra.subset_adjoin (R := G) rfl)
  have loc : ∀ a : G, g a ≠ 0 → IsUnit a := fun a ha => by
    have hf : f a ≠ 0 := mt (fg a) ha
    have := ext (f a)⁻¹ (g a)⁻¹ fun p hp => by
      letI := invertibleOfNonzero (inv_ne_zero hf)
      letI := invertibleOfNonzero (inv_ne_zero ha)
      rw [← eval₂_reverse_eq_zero_iff, invOf_eq_inv, inv_inv, eval₂_hom] at hp ⊢
      exact fg _ hp
    exact IsUnit.of_mul_eq_one ⟨_, this⟩
      (Subtype.ext (Prod.ext (mul_inv_cancel₀ hf) (mul_inv_cancel₀ ha)))
  refine ⟨⟨fun x c => (x, c) ∈ G, fun c => G.algebraMap_mem c, G.add_mem, G.mul_mem,
    fun h h' => sub_eq_zero.1 (hmax.prop _ (by simpa using G.sub_mem h h')), fun x => ?_⟩,
    hG (Algebra.subset_adjoin rfl)⟩
  by_contra hx
  obtain ⟨h1, h2⟩ := not_or.1 hx
  have x0 : x ≠ 0 := fun e => h1 ⟨0, e ▸ G.zero_mem⟩
  obtain ⟨p, hp⟩ := not_forall.1 (mt (ext _ _) h2)
  rw [Classical.not_imp, eval₂_at_zero] at hp
  obtain ⟨b, hb⟩ := (loc _ hp.2).exists_left_inv
  letI := f.toAlgebra
  have hi : IsIntegral G x := ⟨C b * p.reverse, monic_C_mul_of_mul_leadingCoeff_eq_one (by
    rw [reverse_leadingCoeff, trailingCoeff_eq_coeff_zero fun e => hp.2 (by rw [e, map_zero]), hb]), by
    letI := invertibleOfNonzero (inv_ne_zero x0)
    have := (eval₂_reverse_eq_zero_iff f x⁻¹ p).2 hp.1
    rw [invOf_eq_inv, inv_inv] at this
    rw [eval₂_mul]; exact mul_eq_zero_of_right _ this⟩
  have sg : Function.Surjective g := fun c => ⟨algebraMap K G c, rfl⟩
  haveI := RingHom.ker_isMaximal_of_surjective g sg
  obtain ⟨Q, hQ, hQ'⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := integralClosure G E)
    (RingHom.ker g) fun a ha => fg a (congrArg Subtype.val ha)
  let τ : K →+* integralClosure G E ⧸ Q :=
    (Ideal.Quotient.mk Q).comp ((algebraMap G _).comp (algebraMap K G))
  have key : (Ideal.Quotient.mk Q).comp (algebraMap G _) = τ.comp g := RingHom.ext fun a =>
    Ideal.Quotient.eq.2 (by
      have : a - algebraMap K G (g a) ∈ RingHom.ker g := by
        rw [RingHom.mem_ker, map_sub]; exact sub_self _
      rw [← hQ', Ideal.mem_comap, map_sub] at this
      exact this)
  have hs : ∀ (p : G[X]) (s : integralClosure G E), p.eval₂ (algebraMap G _) s = 0 →
      p.eval₂ (τ.comp g) (Ideal.Quotient.mk Q s) = 0 := fun p s h => by
    rw [← key, ← hom_eval₂, h, map_zero]
  haveI := hQ.isPrime
  have bj := IsAlgClosed.ringHom_bijective_of_isIntegral τ fun s => by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨r, hr, hr'⟩ := integralClosure.isIntegral s
    exact ⟨r.map g, hr.map g, by rw [eval₂_map]; exact hs r s hr'⟩
  obtain ⟨c, hc⟩ := bj.2 (Ideal.Quotient.mk Q ⟨x, hi⟩)
  refine h1 ⟨c, ext x c fun p hp => bj.1 ?_⟩
  rw [map_zero, hom_eval₂, hc]
  exact hs p _ (Subtype.ext ((hom_eval₂ p _ (integralClosure G E).val.toRingHom _).trans hp))
#print axioms exists_place
end ShortAgreementSets
