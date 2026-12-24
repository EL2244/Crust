import Support.SeededPinDefs

/-! Structure lemma over an arbitrary commutative ring A of nodes, with mask coordinates:
a base S0 of E is split, or E is whole. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
variable {F ι R : Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype R]
  {x : ι → F} {κ : ℕ} {S E : Finset ι} {v : ι → R → F}

/-- β = (g p' - g' p)/Z_S -/
noncomputable def beta (x : ι → F) (S : Finset ι) (π π' : PG F R) : R → F[X] :=
  fun i => cross π π' i /ₘ Z x S

section
variable {A : Type} [CommRing A] [Algebra F A] {W : ι → A} {Θ Y : A} {Φ : R → A}
lemma canon_form (hW : ∀ s, W s * (algebraMap F A (x s) - Θ) = ∑ i, v s i • Φ i - Y)
    (hU : ∀ a, IsUnit (algebraMap F A a - Θ)) {π : PG F R} (hπ : Red π) {h0 : F[X]} (hh : h0 ≠ 0)
    (ha : aeval Θ h0 * Dl Θ Φ Y π = 0) (hS : Tr x S) (hA : S ⊆ Ag x v π)
    (hc : κ + nrm κ π + h0.natDegree < S.card) {y} (hy : y ∈ Ag x v π) (hy' : y ∉ S) :
    ∃ μ ∈ dual x κ (insert y S), μ y = 1 ∧ ∑ s, μ s • W s = 0 ∧ ∑ s, μ s • v s = 0 := by
  obtain ⟨h, e, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd h0 hh (x y)
  have hd : h.natDegree ≤ h0.natDegree := natDegree_le_of_dvd (Dvd.intro_left _ e.symm) hh
  have ha' : aeval Θ h * Dl Θ Φ Y π = 0 := by
    rw [e, map_mul, map_pow, mul_assoc] at ha
    refine (IsUnit.mul_right_eq_zero (IsUnit.pow _ ?_)).1 ha
    simpa using (hU (x y)).neg
  have hQ : (h * π.1).eval (x y) ≠ 0 := by
    rw [eval_mul]; exact mul_ne_zero (fun e => hnd (dvd_iff_isRoot.2 e)) (hπ.ne hy)
  obtain ⟨n1, n2⟩ := nrm_le.1 (le_refl (nrm κ π))
  set N : A[X] := h.map (algebraMap F A) *
    (∑ i, C (Φ i) * (π.2 i).map (algebraMap F A) - C Y * π.1.map (algebraMap F A)) with hN
  have N0 : N.IsRoot Θ := by
    simpa [hN, IsRoot, eval_finsetSum, eval_map_algebraMap, Dl] using ha'
  have Nd : N.natDegree ≤ S.card := by
    refine natDegree_mul_le.trans (le_trans (add_le_add natDegree_map_le
      ((natDegree_sub_le _ _).trans (max_le (natDegree_sum_le_of_forall_le _ _ fun i _ =>
        (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (n2 i)))
        ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (by omega)))))) (by omega))
  have Gv : ∀ s ∈ Ag x v π, (N /ₘ (X - C Θ)).eval (algebraMap F A (x s)) =
      (h * π.1).eval (x s) • W s := fun s hs => by
    have := congrArg (eval (algebraMap F A (x s))) (mul_divByMonic_eq_iff_isRoot.2 N0)
    rw [eval_mul, eval_sub, eval_X, eval_C] at this
    refine (hU (x s)).mul_left_cancel (this.trans ?_)
    rw [mul_smul_comm, mul_comm _ (W s), hW]
    simp only [hN, eval_mul, eval_sub, eval_finsetSum, eval_C, eval_map_algebraMap,
      aeval_algebraMap_apply_eq_algebraMap_eval, ← mem_Ag.1 hs, map_mul, Algebra.smul_def, mul_sub,
      mul_sum]
    congr 1
    · exact sum_congr rfl fun i _ => by ring
    · ring
  obtain ⟨c, c1, c2⟩ := interp hS (x y)
  have i1 := interp_poly c2 (N /ₘ (X - C Θ)) fun n hn => by
    rw [coeff_divByMonic_X_sub_C, Icc_eq_empty (by omega), sum_empty]
  set Q := h * π.1 with hQd
  refine ⟨Pi.single y 1 - fun s => (Q.eval (x y))⁻¹ * (c s * Q.eval (x s)),
    ⟨fun s hs => ?_, fun t ht => ?_⟩, by simp [c1 y hy'], ?_, ?_⟩
  · simp only [mem_insert, not_or] at hs
    simp [c1 s hs.2, hs.1]
  · have i2 := interp_poly (A := F) c2 (Q * X ^ t) fun n hn => coeff_eq_zero_of_natDegree_lt (by
      have a := natDegree_mul_le (p := Q) (q := X ^ t)
      have b : Q.natDegree ≤ _ := natDegree_mul_le
      rw [natDegree_X_pow] at a; omega)
    simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, eval_mul, eval_pow, eval_X] at i2
    simp only [Pi.sub_apply, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, i2, Pi.single_apply]
    simp [hQ]
  · have : ∑ s, (c s * Q.eval (x s)) • W s = Q.eval (x y) • W y := by
      rw [← Gv y hy, ← i1]
      refine sum_congr rfl fun s _ => ?_
      by_cases hs : s ∈ S
      · rw [Gv s (hA hs), mul_smul]
      · simp [c1 s hs]
    simp only [Pi.sub_apply, sub_smul, sum_sub_distrib, mul_smul _ (_ * _), ← smul_sum, this,
      Pi.single_apply]
    simp [smul_smul, hQ]
  · funext i
    have i2 := interp_poly (A := F) c2 (h * π.2 i) fun n hn => coeff_eq_zero_of_natDegree_lt (by
      have a := natDegree_mul_le (p := h) (q := π.2 i)
      have := n2 i; omega)
    simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, eval_mul] at i2
    have : ∑ s, c s * Q.eval (x s) * v s i = Q.eval (x y) * v y i := by
      rw [hQd, eval_mul, mul_assoc, mem_Ag.1 hy, ← i2]
      refine sum_congr rfl fun s _ => ?_
      by_cases hs : s ∈ S
      · rw [eval_mul, ← mem_Ag.1 (hA hs)]; ring
      · simp [c1 s hs]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, sub_mul, sum_sub_distrib,
      mul_assoc _ (_ * _), ← mul_sum, this, Pi.single_apply, Pi.zero_apply]
    simp [hQ]

end

theorem split_or_whole {A M : Type} [CommRing A] [Algebra F A] [FiniteDimensional F A]
    [AddCommGroup M] [Module F M] [FiniteDimensional F M] {W0 : ι → A} {Θ Y : A} {Φ : R → A}
    (hWm : ∀ s, W0 s * (algebraMap F A (x s) - Θ) = ∑ i, v s i • Φ i - Y)
    (hU : ∀ a, IsUnit (algebraMap F A a - Θ)) (mk : (R → F) →ₗ[F] M)
    (W : ι → A × M) (hW : ∀ s, W s = (W0 s, mk (v s))) (hE : Tr x E) {ρ : ℕ}
    (hρ : ρ = finrank F (I x κ W E)) (ha : κ + ρ < E.card)
    {S0 : Finset ι} (s1 : S0 ⊆ E) (s3 : S0.card = κ + ρ) (s4 : ρ ≤ finrank F (I x κ W S0)) :
    (∃ s s', s ≠ s' ∧ ∃ π ∈ Fam x v κ S0 s, ∃ π' ∈ Fam x v κ S0 s',
        beta x S0 π π' ≠ 0 ∧ ∑ i, Φ i * aeval Θ (beta x S0 π π' i) = 0) ∨
    (∃ π : PG F R, ∃ U ⊆ E, ∃ h : F[X], h ≠ 0 ∧ Red π ∧ E \ U ⊆ Ag x v π ∧
      aeval Θ h * Dl Θ Φ Y π = 0 ∧ Ker x v κ W E π ∧
      I x κ W (Ag x v π ∪ U) = I x κ W E ∧ nrm κ π + U.card + h.natDegree ≤ ρ) := by
  have LL : ∀ l, Fintype.linearCombination F W l = ∑ s, l s • W s := fun l =>
    Fintype.linearCombination_apply _ _ _
  have hI : I x κ W S0 = I x κ W E := Submodule.eq_of_le_of_finrank_le (I_mono s1) (hρ ▸ s4)
  have T0 := hE.mono s1
  have hl : ∀ s ∈ E \ S0, ∃ l ∈ dual x κ (insert s S0), l s = 1 ∧ ∑ s, l s • W s = 0 := by
    intro s hs
    obtain ⟨a, b⟩ := mem_sdiff.1 hs
    obtain ⟨μ, c, d⟩ := ex_dual (κ := κ) T0 (by omega) b
    obtain ⟨ν, e, f⟩ : Fintype.linearCombination F W μ ∈ I x κ W S0 := by
      rw [hI]; exact ⟨μ, dual_mono (insert_subset a s1) c, rfl⟩
    exact ⟨μ - ν, sub_mem c (dual_mono (subset_insert _ _) e), by simp [d, e.1 s b],
      by rw [← LL, map_sub, f, sub_self]⟩
  choose! l l1 l2 l3 using hl
  set c : ι → F := fun s => (Z x ((insert s S0).erase s)).eval (x s)
  have Ts : ∀ s ∈ E \ S0, Tr x (insert s S0) := fun s hs =>
    hE.mono (insert_subset (mem_sdiff.1 hs).1 s1)
  have c0 : ∀ s ∈ E \ S0, c s ≠ 0 := fun s hs => Z_ne (Ts s hs) (mem_insert_self _ _)
  set π : ι → PG F R := fun s => pg x v (insert s S0) ((c s)⁻¹ • l s) with hπ
  have hn : ∀ s ∈ E \ S0, nrm κ (π s) ≤ ρ := fun s hs => pg_nrm (Submodule.smul_mem _ _ (l1 s hs))
    (by rw [card_insert_of_notMem (mem_sdiff.1 hs).2]; omega)
  have hF : ∀ s ∈ E \ S0, π s ∈ Fam x v κ S0 s := fun s hs =>
    ⟨(mem_sdiff.1 hs).2, Ts s hs, by have := hn s hs; omega, pg_Ag _, by
      refine (P_eval (mem_insert_self _ _) _).trans ?_
      simp only [Pi.smul_apply, l2 s hs, smul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (c0 s hs)⟩
  have hD0 : ∀ s ∈ E \ S0, Dl Θ Φ Y (π s) = 0 := fun s hs => by
    have e := congrArg Prod.fst (l3 s hs)
    simp only [Prod.fst_sum, Prod.smul_fst, hW, Prod.fst_zero] at e
    rw [hπ, Dl_pg hWm (Submodule.smul_mem _ _ (l1 s hs)).1]
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← smul_sum, e, smul_zero, mul_zero]
  by_cases hsp : ∃ s ∈ E \ S0, ∃ s' ∈ E \ S0, ∃ i, cross (π s) (π s') i ≠ 0
  · left
    obtain ⟨s, hs, s', hs', i0, hi⟩ := hsp
    have hb : ∀ i, cross (π s) (π s') i = Z x S0 * beta x S0 (π s) (π s') i := fun i => by
      obtain ⟨b, hb⟩ : Z x S0 ∣ cross (π s) (π s') i := Z_dvd T0 fun u hu => by
        simp only [cross, eval_sub, eval_mul, ← mem_Ag.1 ((hF s hs).2.2.2.1 (mem_insert_of_mem hu)),
          ← mem_Ag.1 ((hF s' hs').2.2.2.1 (mem_insert_of_mem hu))]
        ring
      rw [beta, hb, mul_divByMonic_cancel_left _ Z_monic]
    refine ⟨s, s', ?_, _, hF s hs, _, hF s' hs', fun e => hi (by rw [hb, e]; simp), ?_⟩
    · rintro rfl; simp [cross] at hi
    · have a := fit_col (sub_eq_zero.1 (hD0 s hs)) (sub_eq_zero.1 (hD0 s' hs'))
      refine (Z_unit (x := x) (S := S0) hU).mul_right_eq_zero.1 ?_
      rw [← a, mul_sum]
      exact sum_congr rfl fun i _ => by rw [hb, map_mul]; ring
  right
  push Not at hsp
  have hcr := hsp
  obtain ⟨s0, hs0⟩ : (E \ S0).Nonempty := card_pos.1 (by rw [card_sdiff_of_subset s1]; omega)
  have p0 : (π s0).1 ≠ 0 := fun e => by
    have := (hF s0 hs0).2.2.2.2
    simp [e] at this
  obtain ⟨d, π0, hR, e1, e2⟩ := reduce (π s0) p0
  have d0 : d ≠ 0 := fun e => p0 (by rw [e1, e, zero_mul])
  have hcr0 : ∀ s ∈ E \ S0, ∀ i, cross π0 (π s) i = 0 := fun s hs i => by
    have := hcr s0 hs0 s hs i
    simp only [cross, e1, e2] at this ⊢
    refine (mul_eq_zero.1 ?_).resolve_left d0
    linear_combination this
  have hout : ∀ s ∈ E \ S0, s ∈ Ag x v π0 := fun s hs => mem_Ag.2 fun i => by
    have := congrArg (eval (x s)) (hcr0 s hs i)
    simp only [cross, eval_sub, eval_mul, ← mem_Ag.1 ((hF s hs).2.2.2.1 (mem_insert_self _ _)),
      (hF s hs).2.2.2.2, eval_zero] at this
    linear_combination -this
  set U := E \ Ag x v π0 with hUd
  have hUE : U ⊆ E := sdiff_subset
  have hEU : E \ U ⊆ Ag x v π0 := fun s hs => by
    by_contra h; exact (mem_sdiff.1 hs).2 (mem_sdiff.2 ⟨(mem_sdiff.1 hs).1, h⟩)
  obtain ⟨h, eh⟩ : Z x U ∣ d := Z_dvd (hE.mono hUE) fun s hs => by
    obtain ⟨a, b⟩ := mem_sdiff.1 hs
    have hs0' : s ∈ S0 := by by_contra h; exact b (hout s (mem_sdiff.2 ⟨a, h⟩))
    by_contra hne
    refine b (mem_Ag.2 fun i => mul_left_cancel₀ hne ?_)
    have := mem_Ag.1 ((hF s0 hs0).2.2.2.1 (mem_insert_of_mem hs0')) i
    rwa [e1, e2, eval_mul, eval_mul, mul_assoc] at this
  have h0 : h ≠ 0 := fun e => d0 (by rw [eh, e, mul_zero])
  have dd : d.natDegree = U.card + h.natDegree := by
    rw [eh, natDegree_mul Z_monic.ne_zero h0, Z_deg]
  have hnn : nrm κ π0 + d.natDegree ≤ ρ := by
    obtain ⟨n1, n2⟩ := nrm_le.1 (hn s0 hs0)
    rw [e1, natDegree_mul d0 hR.1.ne_zero] at n1
    have : nrm κ π0 ≤ ρ - d.natDegree := nrm_le.2 ⟨by omega, fun i => by
      by_cases g0 : π0.2 i = 0
      · simp [g0]
      · have := n2 i
        rw [e2, natDegree_mul d0 g0] at this; omega⟩
    omega
  have hann : aeval Θ h * Dl Θ Φ Y π0 = 0 := by
    refine (Z_unit (x := x) (S := U) hU).mul_right_eq_zero.1 ?_
    rw [← hD0 s0 hs0, ← mul_assoc, ← map_mul, ← eh]
    simp only [Dl, e1, e2, map_mul, mul_sub, mul_sum, mul_left_comm]
  refine ⟨π0, U, hUE, h, h0, hR, hEU, hann, ⟨⟨l s0, dual_mono (insert_subset
      (mem_sdiff.1 hs0).1 s1) (l1 s0 hs0), fun e => by simpa [e] using l2 s0 hs0, l3 s0 hs0⟩,
      fun m m1 m2 => ?_⟩, le_antisymm (extend fun s hs => ?_) (I_mono fun s hs => ?_), by omega⟩
  · have z := ker_zero (W := W) T0 s3.le s4 (decomp l (fun s hs => ⟨l1 s hs, l2 s hs⟩) m1) (by
      rw [map_sub, map_sum, LL, m2, sum_eq_zero, sub_zero]
      intro s hs; rw [map_smul, LL, l3 s hs, smul_zero])
    funext i
    let Ψ : (ι → F) →ₗ[F] F[X] := LinearMap.mulLeft F (π0.2 i) ∘ₗ P x E -
      LinearMap.mulRight F π0.1 ∘ₗ P x E ∘ₗ LinearMap.mulRight F fun s => v s i
    show Ψ m = 0
    rw [sub_eq_zero.1 z, map_sum]
    refine sum_eq_zero fun s hs => ?_
    have sub := insert_subset (mem_sdiff.1 hs).1 s1
    have k1 := (Submodule.smul_mem _ (c s)⁻¹ (l1 s hs)).1
    have : Ψ ((c s)⁻¹ • l s) = Z x (E \ insert s S0) * cross π0 (π s) i := by
      show π0.2 i * P x E _ - P x E (fun u => ((c s)⁻¹ • l s) u * v u i) * π0.1 = _
      rw [P_sub sub k1, P_sub sub fun u hu => by rw [k1 u hu, zero_mul]]
      simp only [cross, hπ, pg_eq]; ring
    rw [hcr0 s hs, mul_zero, map_smul, smul_eq_zero] at this
    rw [map_smul, this.resolve_left (inv_ne_zero (c0 s hs)), smul_zero]
  · obtain ⟨a, b⟩ := mem_sdiff.1 hs
    obtain ⟨μ, m1, m2, m3, m4⟩ := canon_form (κ := κ) hWm hU hR h0 hann (hE.mono sdiff_subset) hEU
      (by have := card_le_card hUE; rw [card_sdiff_of_subset hUE]; omega)
      ((mem_union.1 a).resolve_right fun h => b (hUE h)) fun h => b (mem_sdiff.1 h).1
    exact ⟨μ, dual_mono (insert_subset_insert _ sdiff_subset) m1, m2, by
      have : ∑ s, μ s • W s = 0 := by
        ext
        · simpa [Prod.fst_sum, hW] using m3
        · simpa [Prod.snd_sum, hW] using congrArg mk m4
      rw [LL, this]; simp⟩
  · by_cases h : s ∈ Ag x v π0
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.2 ⟨hs, h⟩)
end SampledLists
