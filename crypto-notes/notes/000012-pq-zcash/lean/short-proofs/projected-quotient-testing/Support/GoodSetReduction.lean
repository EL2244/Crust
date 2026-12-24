import Support.TransversalLevelDefs

/-! The reduction: good sets, their count, and good ⟹ `SpT`. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
variable {F ι R : Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype R]
  {x : ι → F} {κ : ℕ} {S E : Finset ι} {v : ι → R → F}

open Classical in
lemma up_aux (P : Finset ι → Prop) (N0 k : ℕ) (E0 : Finset ι)
    (up : ∀ S T, S ⊆ T → T ⊆ E0 → P S → P T)
    (ex : ∀ E ⊆ E0, P E → N0 + k ≤ E.card → ∀ C ⊆ E, C.card = N0 →
      ∃ T ⊆ E, C ⊆ T ∧ T.card ≤ N0 + k ∧ P T) :
    ∀ (N : ℕ) (C E : Finset ι), (E \ C).card = N → E ⊆ E0 → C ⊆ E → C.card ≤ N0 →
    N0 + k ≤ E.card → P E → (E.card - C.card - k).choose (N0 - C.card) ≤
      ((powersetCard (N0 + k) E).filter fun T => C ⊆ T ∧ P T).card := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro C E hN hE hC hc ha hr
  obtain ⟨S, s1, s2, s3⟩ := exists_subsuperset_card_eq (n := N0) hC hc (by omega)
  obtain ⟨T1, u1, u2, u3, u4⟩ := ex E hE hr ha S s2 s3
  obtain ⟨T0, u5, t1, t3⟩ := exists_subsuperset_card_eq (n := N0 + k) u1 u3 ha
  have t2 := u2.trans u5
  have t4 := up _ _ u5 (t1.trans hE) u4
  have one : 1 ≤ ((powersetCard (N0 + k) E).filter fun T => C ⊆ T ∧ P T).card :=
    card_pos.2 ⟨T0, mem_filter.2 ⟨mem_powersetCard.2 ⟨t1, t3⟩, s1.trans t2, t4⟩⟩
  by_cases h1 : C.card = N0
  · rw [h1, Nat.sub_self, Nat.choose_zero_right]; exact one
  by_cases h2 : E.card = N0 + k
  · rw [show E.card - C.card - k = N0 - C.card by omega, Nat.choose_self]; exact one
  obtain ⟨e, he, he'⟩ := exists_mem_notMem_of_card_lt_card (s := T0) (t := E) (by omega)
  have eC : e ∉ C := fun h => he' (t2 (s1 h))
  have hcE := card_le_card hC
  rw [card_sdiff_of_subset hC] at hN
  have ce := card_erase_of_mem he
  have ci := card_insert_of_notMem eC
  have sub : T0 ⊆ E.erase e := subset_erase.2 ⟨t1, he'⟩
  have a := ih (N - 1) (by omega) C (E.erase e)
    (by rw [card_sdiff_of_subset (subset_erase.2 ⟨hC, eC⟩)]; omega) ((erase_subset _ _).trans hE)
    (subset_erase.2 ⟨hC, eC⟩) hc (by omega) (up _ _ sub ((erase_subset _ _).trans hE) t4)
  have b := ih (N - 1) (by omega) (insert e C) E
    (by rw [card_sdiff_of_subset (insert_subset he hC)]; omega) hE (insert_subset he hC)
    (by omega) ha hr
  rw [show E.card - C.card - k = (E.card - (insert e C).card - k) + 1 by omega,
    show N0 - C.card = (N0 - (insert e C).card) + 1 by omega, Nat.choose_succ_succ']
  rw [show (E.erase e).card - C.card - k = E.card - (insert e C).card - k by omega,
    show N0 - C.card = (N0 - (insert e C).card) + 1 by omega] at a
  refine (add_le_add b a).trans ?_
  rw [← card_union_of_disjoint]
  · refine card_le_card fun T hT => ?_
    simp only [mem_union, mem_filter, mem_powersetCard] at hT ⊢
    rcases hT with ⟨h, h', h''⟩ | ⟨h, h', h''⟩
    · exact ⟨h, (subset_insert _ _).trans h', h''⟩
    · exact ⟨⟨h.1.trans (erase_subset _ _), h.2⟩, h', h''⟩
  · refine disjoint_left.2 fun T h h' => ?_
    simp only [mem_filter, mem_powersetCard] at h h'
    exact notMem_erase e E (h'.1.1 (h.2.1 (mem_insert_self _ _)))

section
variable {A : Type} [AddCommGroup A] [Module F A] {W : ι → A}
/-- N(T) has rank ≥ 2 -/
def RankTwoOn (x : ι → F) (v : ι → R → F) (κ : ℕ) (W : ι → A) (T : Finset ι) : Prop :=
  ∃ l ∈ dual x κ T, ∃ l' ∈ dual x κ T, ∑ s, l s • W s = 0 ∧ ∑ s, l' s • W s = 0 ∧
    cross (pg x v T l) (pg x v T l') ≠ 0

lemma rank_two_of {S' T : Finset ι} (h : S ⊆ T) (h' : S' ⊆ T) {l l'} (a : l ∈ dual x κ S)
    (a' : l' ∈ dual x κ S') (b : ∑ s, l s • W s = 0) (b' : ∑ s, l' s • W s = 0)
    (c : cross (pg x v S l) (pg x v S' l') ≠ 0) : RankTwoOn x v κ W T := by
  refine ⟨l, dual_mono h a, l', dual_mono h' a', b, b', fun e => c (funext fun i => ?_)⟩
  have := congrFun e i
  simp only [cross, pg_eq] at this ⊢
  rw [P_sub h a.1, P_sub h' a'.1, P_sub h (l := fun s => l s * v s i) fun u hu => by rw [a.1 u hu, zero_mul],
    P_sub h' (l := fun s => l' s * v s i) fun u hu => by rw [a'.1 u hu, zero_mul]] at this
  refine mul_left_cancel₀ (mul_ne_zero (Z_monic (x := x) (S := T \ S)).ne_zero
    (Z_monic (x := x) (S := T \ S')).ne_zero) ?_
  simp only [Pi.zero_apply] at this ⊢
  linear_combination this

lemma RankTwoOn.mono (h : S ⊆ E) (k : RankTwoOn x v κ W S) : RankTwoOn x v κ W E := by
  obtain ⟨l, a, l', a', b, b', c⟩ := k
  exact rank_two_of h h a a' b b' c

lemma RankTwoOn.not_ker (k : RankTwoOn x v κ W E) {π : PG F R} (hr : Red π) : ¬ Ker x v κ W E π := fun h => by
  obtain ⟨l, a, l', a', b, b', c⟩ := k
  refine c (funext fun i => mul_left_cancel₀ hr.1.ne_zero ?_)
  have e := congrFun (h.2 l a b) i
  have e' := congrFun (h.2 l' a' b') i
  simp only [cross, Pi.zero_apply] at e e' ⊢
  linear_combination (pg x v E l).1 * e' - (pg x v E l').1 * e

lemma dual_ge {m : ℕ} (hc : S.card = κ + m) : m ≤ finrank F (dual x κ S) := by
  let f : (ι → F) →ₗ[F] ({s // s ∉ S} → F) × (Fin κ → F) :=
    (LinearMap.pi fun s => LinearMap.proj s.1).prod
      (LinearMap.pi fun t => Fintype.linearCombination F fun s => x s ^ (t : ℕ))
  have k : LinearMap.ker f ≤ dual x κ S := fun l hl => by
    have hl : f l = 0 := hl
    refine ⟨fun s hs => congrFun (congrArg Prod.fst hl) ⟨s, hs⟩, fun t ht => ?_⟩
    simpa [f, Fintype.linearCombination_apply] using congrFun (congrArg Prod.snd hl) ⟨t, ht⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := Submodule.finrank_le (LinearMap.range f)
  have h3 := Submodule.finrank_mono k
  have h4 := card_le_univ S
  simp only [finrank_prod, finrank_pi, Fintype.card_fin, Fintype.card_subtype_compl,
    Fintype.card_coe] at h1 h2
  omega

variable {J K : Type} [Fintype J] [Field K] [Algebra F K] {ξ : J → K} {φ : J → R → K}
lemma RankTwoOn.spT [FiniteDimensional F A] (hS : Tr x S) {m ρ : ℕ} (hc : S.card = κ + m)
    (hr : finrank F (I x κ W S) ≤ ρ) (k : RankTwoOn x v κ W S) {y : J → K}
    (hf : ∀ l ∈ dual x κ S, ∑ s, l s • W s = 0 → ∀ j, Fit (ξ j) (φ j) (y j) (pg x v S l)) :
    SpT x v κ S m ρ ξ φ := by
  have mem : ∀ l ∈ dual x κ S, ∑ s, l s • W s = 0 → pg x v S l ∈ Lv x v κ S (KK ⊤ ξ φ y) m :=
    fun l a b => ⟨⟨fun n hn => P_coeff a (by omega), fun i n hn => P_coeff (κ := 0)
      (l := fun s => l s * v s i) ⟨fun s hs => by simp [a.1 s hs], by simp⟩ (by omega),
      fun s hs => mem_Ag.1 (pg_Ag l hs)⟩, mem_KK.2 ⟨trivial, hf l a b⟩⟩
  obtain ⟨l, a, l', a', b, b', c⟩ := k
  refine ⟨y, ⟨_, mem l a b, _, mem l' a' b', c⟩, ?_⟩
  let L := Fintype.linearCombination F W ∘ₗ (dual x κ S).subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_comp, Submodule.range_subtype] at h1
  have h2 := dual_ge (x := x) hc
  let g : (ι → F) →ₗ[F] PG F R := (P x S).prod
    (LinearMap.pi fun i => P x S ∘ₗ LinearMap.mulRight F fun s => v s i)
  have := (Vs_top (v := v) hS hc.ge).1
  have : FiniteDimensional F (Lv x v κ S (KK ⊤ ξ φ y) m) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have h3 := LinearMap.finrank_le_finrank_of_injective (f := LinearMap.codRestrict
    (Lv x v κ S (KK ⊤ ξ φ y) m) (g ∘ₗ (dual x κ S).subtype ∘ₗ (LinearMap.ker L).subtype) fun l =>
      mem l.1.1 l.1.2 ((Fintype.linearCombination_apply _ _ _).symm.trans l.2)) (by
    rw [injective_iff_map_eq_zero]
    intro l h
    have h0 : P x S l.1.1 = 0 := congrArg Prod.fst (congrArg Subtype.val h)
    refine Subtype.ext (Subtype.ext (funext fun s => ?_))
    by_cases hs : s ∈ S
    · have := P_eval (x := x) hs l.1.1
      rw [h0, eval_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (Z_ne hS hs)
    · exact l.1.2.1 s hs)
  unfold I at hr
  unfold dl
  omega
end

theorem split_or_whole2 {A M : Type} [CommRing A] [Algebra F A] [FiniteDimensional F A]
    [AddCommGroup M] [Module F M] [FiniteDimensional F M] {W0 : ι → A} {Θ Y : A} {Φ : R → A}
    (hWm : ∀ s, W0 s * (algebraMap F A (x s) - Θ) = ∑ i, v s i • Φ i - Y)
    (hU : ∀ a, IsUnit (algebraMap F A a - Θ)) (mk : (R → F) →ₗ[F] M)
    (W : ι → A × M) (hW : ∀ s, W s = (W0 s, mk (v s))) (hE : Tr x E) {ρ : ℕ}
    (hρ : ρ = finrank F (I x κ W E)) (ha : κ + ρ < E.card)
    {S0 : Finset ι} (s1 : S0 ⊆ E) (s3 : S0.card = κ + ρ) (s4 : ρ ≤ finrank F (I x κ W S0)) :
    (∃ s ∈ E \ S0, ∃ s' ∈ E \ S0, RankTwoOn x v κ W (insert s (insert s' S0)) ∧ s ≠ s' ∧ ∃ π ∈ Fam x v κ S0 s, ∃ π' ∈ Fam x v κ S0 s',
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
    have kz : ∀ s ∈ E \ S0, ∑ u, ((c s)⁻¹ • l s) u • W u = 0 := fun s hs => by
      rw [← LL, map_smul, LL, l3 s hs, smul_zero]
    refine ⟨s, hs, s', hs', rank_two_of (insert_subset_insert _ (subset_insert _ _)) (subset_insert _ _)
      (Submodule.smul_mem _ _ (l1 s hs)) (Submodule.smul_mem _ _ (l1 s' hs')) (kz s hs) (kz s' hs')
      (fun e => hi (congrFun e i0)), ?_, _, hF s hs, _, hF s' hs', fun e => hi (by rw [hb, e]; simp), ?_⟩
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

open Classical in
/-- a split E holds at least C(|E|-ρ-2, |E|-κ-m) good sets of size κ+m -/
theorem good_count {A M : Type} [CommRing A] [Algebra F A] [FiniteDimensional F A]
    [AddCommGroup M] [Module F M] [FiniteDimensional F M] {W0 : ι → A} {Θ Y : A} {Φ : R → A}
    (hWm : ∀ s, W0 s * (algebraMap F A (x s) - Θ) = ∑ i, v s i • Φ i - Y)
    (hU : ∀ a, IsUnit (algebraMap F A a - Θ)) (mk : (R → F) →ₗ[F] M)
    (W : ι → A × M) (hW : ∀ s, W s = (W0 s, mk (v s))) (hE : Tr x E) {ρ m : ℕ}
    (hρ : ρ = finrank F (I x κ W E)) (h1 : ρ + 2 ≤ m) (h2 : κ + m ≤ E.card) (k : RankTwoOn x v κ W E) :
    (E.card - ρ - 2).choose (E.card - κ - m) ≤ ((powersetCard (κ + m) E).filter fun T =>
      ρ ≤ finrank F (I x κ W T) ∧ RankTwoOn x v κ W T).card := by
  have := up_aux (fun T => ρ ≤ finrank F (I x κ W T) ∧ RankTwoOn x v κ W T) (κ + m - (ρ + 2)) (ρ + 2) E
    (fun S T a _ c => ⟨c.1.trans (Submodule.finrank_mono (I_mono a)), c.2.mono a⟩)
    (fun E' e1 e2 e3 C c1 c2 => by
      obtain ⟨S, a1, a2⟩ := exists_subset_card_eq (s := C) (n := κ) (by omega)
      obtain ⟨S0, b1, b2, b3, b4⟩ := greedy (W := W) (hE.mono e1) (a1.trans c1) a2 ρ e2.1
      rcases split_or_whole2 hWm hU mk W hW (hE.mono e1) (le_antisymm e2.1
        (hρ ▸ Submodule.finrank_mono (I_mono e1))) (by omega) b1 b3 b4 with
        ⟨s, hs, s', hs', kk, -⟩ | ⟨π, U, -, h, -, r, -, -, kk, -⟩
      · have sub : insert s (insert s' S0) ⊆ insert s (insert s' (C ∪ S0)) :=
          insert_subset_insert _ (insert_subset_insert _ subset_union_right)
        refine ⟨insert s (insert s' (C ∪ S0)), insert_subset (mem_sdiff.1 hs).1
          (insert_subset (mem_sdiff.1 hs').1 (union_subset c1 b1)),
          subset_union_left.trans ((subset_insert _ _).trans (subset_insert _ _)), ?_,
          b4.trans (Submodule.finrank_mono (I_mono (((subset_insert _ _).trans
            (subset_insert _ _)).trans sub))), kk.mono sub⟩
        have i1 := card_insert_le s (insert s' (C ∪ S0))
        have i2 := card_insert_le s' (C ∪ S0)
        have i3 := card_union_add_card_inter C S0
        have i4 := card_le_card (subset_inter a1 b2)
        omega
      · exact absurd kk (e2.2.not_ker r)) _ ∅ E rfl Subset.rfl (empty_subset _) (by simp) (by omega)
    ⟨hρ.le, k⟩
  rw [show κ + m - (ρ + 2) + (ρ + 2) = κ + m by omega] at this
  rw [← Nat.choose_symm (by omega), show E.card - ρ - 2 - (E.card - κ - m) = κ + m - (ρ + 2) by omega,
    Nat.sub_sub]
  simpa using this
end SampledLists
