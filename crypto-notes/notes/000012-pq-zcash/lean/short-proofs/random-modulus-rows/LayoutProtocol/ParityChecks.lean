import LayoutProtocol.UniformProbability
/-! Parity checks of Reed-Solomon codes, greedy bases, deletion. -/
open Polynomial Finset Module
namespace DualParityCount
variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]
/-- transversal: distinct x -/
def Tr (x : ι → F) (S : Finset ι) : Prop := Set.InjOn x S

/-- vectors supported on S and orthogonal to RS_κ -/
def dual (x : ι → F) (κ : ℕ) (S : Finset ι) : Submodule F (ι → F) where
  carrier := {l | (∀ s, s ∉ S → l s = 0) ∧ ∀ t < κ, ∑ s, l s * x s ^ t = 0}
  zero_mem' := by simp
  add_mem' := fun ha hb => ⟨fun s h => by simp [ha.1 s h, hb.1 s h], fun t h => by
    simp [add_mul, sum_add_distrib, ha.2 t h, hb.2 t h]⟩
  smul_mem' := fun c a ha => ⟨fun s h => by simp [ha.1 s h], fun t h => by
    simp [mul_assoc, ← mul_sum, ha.2 t h]⟩

/-- I(S) -/
def I {A : Type} [AddCommGroup A] [Module F A] (x : ι → F) (κ : ℕ) (W : ι → A) (S : Finset ι) :
    Submodule F A := (dual x κ S).map (Fintype.linearCombination F W)

noncomputable def Z (x : ι → F) (S : Finset ι) : F[X] := ∏ s ∈ S, (X - C (x s))
noncomputable def P (x : ι → F) (S : Finset ι) : (ι → F) →ₗ[F] F[X] where
  toFun l := ∑ s ∈ S, C (l s) * Z x (S.erase s)
  map_add' a b := by simp [add_mul, sum_add_distrib]
  map_smul' c a := by simp [smul_eq_C_mul, mul_sum, mul_assoc]

variable {x : ι → F} {κ : ℕ} {S E : Finset ι}
lemma Tr.mono (h : Tr x E) (hs : S ⊆ E) : Tr x S := Set.InjOn.mono (coe_subset.2 hs) h
lemma Z_monic : (Z x S).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
lemma Z_deg : (Z x S).natDegree = S.card := by
  unfold Z; rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]; simp
lemma Z_erase {s} (h : s ∈ S) : Z x S = (X - C (x s)) * Z x (S.erase s) :=
  (mul_prod_erase _ (fun s => X - C (x s)) h).symm
lemma Z_root {s} (h : s ∈ S) : (Z x S).eval (x s) = 0 := by simp [Z_erase h]
lemma Z_ne (hS : Tr x S) {s} (h : s ∈ S) : (Z x (S.erase s)).eval (x s) ≠ 0 := by
  unfold Z; rw [eval_prod]
  refine prod_ne_zero_iff.2 fun a ha => ?_
  simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
  exact fun e => (mem_erase.1 ha).1 (hS h (mem_erase.1 ha).2 e).symm
lemma Z_dvd (hS : Tr x S) {b : F[X]} (h : ∀ s ∈ S, b.eval (x s) = 0) : Z x S ∣ b :=
  Finset.prod_dvd_of_coprime (fun _ ha _ hb e => isCoprime_X_sub_C_of_isUnit_sub
    (sub_ne_zero_of_ne fun h => e (hS ha hb h)).isUnit) fun s hs => dvd_iff_isRoot.2 (h s hs)

lemma P_eval {s} (h : s ∈ S) (l : ι → F) :
    (P x S l).eval (x s) = l s * (Z x (S.erase s)).eval (x s) := by
  show eval _ (∑ s ∈ S, _) = _
  rw [eval_finsetSum, sum_eq_single s]
  · simp
  · intro b _ e
    rw [eval_mul, Z_root (mem_erase.2 ⟨e.symm, h⟩), mul_zero]
  · exact fun h' => absurd h h'

lemma P_coeff {l} (hl : l ∈ dual x κ S) {n} (hn : S.card ≤ n + κ) : (P x S l).coeff n = 0 := by
  show coeff (∑ s ∈ S, _) _ = _
  have e : ∀ s ∈ S, (C (l s) * Z x (S.erase s)).coeff n =
      ∑ i ∈ Icc (n+1) S.card, l s * x s ^ (i - (n+1)) * (Z x S).coeff i := fun s hs => by
    have : Z x (S.erase s) = Z x S /ₘ (X - C (x s)) := by
      rw [Z_erase hs, mul_divByMonic_cancel_left _ (monic_X_sub_C _)]
    rw [coeff_C_mul, this, coeff_divByMonic_X_sub_C, Z_deg, mul_sum]
    simp only [mul_assoc]
  rw [finsetSum_coeff, sum_congr rfl e, sum_comm]
  refine sum_eq_zero fun i hi => ?_
  have h := hl.2 (i - (n+1)) (by have := mem_Icc.1 hi; omega)
  rw [← sum_subset (subset_univ S) fun s _ hs => by simp [hl.1 s hs]] at h
  rw [← sum_mul, h, zero_mul]

lemma P_deg {l} (hl : l ∈ dual x κ S) {m} (hm : S.card ≤ κ + m + 1) : (P x S l).natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.2 fun _ h => P_coeff hl (by omega)

lemma P_sub (h : S ⊆ E) {l : ι → F} (hl : ∀ s, s ∉ S → l s = 0) :
    P x E l = Z x (E \ S) * P x S l := by
  show (∑ s ∈ E, _) = _ * (∑ s ∈ S, _)
  rw [← sum_subset h fun s _ hs => by simp [hl s hs], mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have : Z x (E.erase s) = Z x (E \ S) * Z x (S.erase s) := by
    unfold Z
    rw [← prod_sdiff (erase_subset_erase s h)]
    congr 2
    ext a; simp only [mem_sdiff, mem_erase]
    constructor
    · tauto
    · exact fun h => ⟨⟨fun e => h.2 (e ▸ hs), h.1⟩, fun h' => h.2 h'.2⟩
  rw [this]; ring

lemma dual_rank (hS : Tr x S) {m} (hm : S.card ≤ κ + m) : finrank F (dual x κ S) ≤ m := by
  let f : dual x κ S →ₗ[F] (Fin m → F) :=
    LinearMap.pi fun i => lcoeff F i ∘ₗ P x S ∘ₗ (dual x κ S).subtype
  have : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro l h
    have h0 : P x S l = 0 := by
      ext n
      by_cases hn : n < m
      · exact congrFun h ⟨n, hn⟩
      · exact P_coeff l.2 (by omega)
    ext s
    by_cases hs : s ∈ S
    · have := P_eval (x := x) hs l
      rw [h0, eval_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (Z_ne hS hs)
    · exact l.2.1 s hs
  simpa using LinearMap.finrank_le_finrank_of_injective this

lemma interp (hS : Tr x S) (a : F) : ∃ c : ι → F, (∀ s, s ∉ S → c s = 0) ∧
    ∀ t < S.card, ∑ s, c s * x s ^ t = a ^ t := by
  refine ⟨fun s => if s ∈ S then (Lagrange.basis S x s).eval a else 0, fun s h => by simp [h],
    fun t ht => ?_⟩
  have := congrArg (eval a) (Lagrange.eq_interpolate (f := X ^ t) hS
    (by rw [degree_X_pow]; exact_mod_cast ht))
  simp only [Lagrange.interpolate_apply, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] at this
  simp only [ite_mul, zero_mul, sum_ite_mem, univ_inter, this]
  simp only [mul_comm]

lemma dual_mono (h : S ⊆ E) : dual x κ S ≤ dual x κ E :=
  fun _ hl => ⟨fun s hs => hl.1 s fun h' => hs (h h'), hl.2⟩

lemma ex_dual (hS : Tr x S) (hκ : κ ≤ S.card) {y} (hy : y ∉ S) :
    ∃ μ ∈ dual x κ (insert y S), μ y = 1 := by
  obtain ⟨c, h1, h2⟩ := interp hS (x y)
  refine ⟨Pi.single y 1 - c, ⟨fun s hs => ?_, fun t ht => ?_⟩, by simp [h1 y hy]⟩
  · simp only [mem_insert, not_or] at hs
    simp [h1 s hs.2, hs.1]
  · simp [sub_mul, h2 t (by omega), Pi.single_apply]

lemma decomp (μ : ι → ι → F) (hμ : ∀ y ∈ E \ S, μ y ∈ dual x κ (insert y S) ∧ μ y y = 1) {l}
    (hl : l ∈ dual x κ E) : l - ∑ y ∈ E \ S, l y • μ y ∈ dual x κ S := by
  have h : l - ∑ y ∈ E \ S, l y • μ y ∈ dual x κ univ :=
    sub_mem (dual_mono (subset_univ _) hl) (Submodule.sum_mem _ fun y hy =>
      Submodule.smul_mem _ _ (dual_mono (subset_univ _) (hμ y hy).1))
  refine ⟨fun s hs => ?_, h.2⟩
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_eq_single s]
  · by_cases h : s ∈ E
    · simp [(hμ s (mem_sdiff.2 ⟨h, hs⟩)).2]
    · simp [hl.1 s h]
  · intro b hb e
    rw [(hμ b hb).1.1 s (by simp [hs, e.symm]), mul_zero]
  · intro h
    rw [hl.1 s fun h' => h (mem_sdiff.2 ⟨h', hs⟩), zero_mul]

section
variable {A : Type} [AddCommGroup A] [Module F A] {W : ι → A}
local notation "L" => Fintype.linearCombination F W
lemma I_mono (h : S ⊆ E) : I x κ W S ≤ I x κ W E := Submodule.map_mono (dual_mono h)

lemma extend (h : ∀ y ∈ E \ S, ∃ μ ∈ dual x κ (insert y S), μ y = 1 ∧ L μ ∈ I x κ W S) :
    I x κ W E ≤ I x κ W S := by
  choose! μ h1 h2 h3 using h
  rintro _ ⟨l, hl, rfl⟩
  have := decomp μ (fun y hy => ⟨h1 y hy, h2 y hy⟩) hl
  rw [← sub_add_cancel l (∑ y ∈ E \ S, l y • μ y), map_add, map_sum]
  refine add_mem ⟨_, this, rfl⟩ (Submodule.sum_mem _ fun y hy => ?_)
  rw [map_smul]; exact Submodule.smul_mem _ _ (h3 y hy)

lemma I_rank (hS : Tr x S) {m} (hm : S.card ≤ κ + m) : finrank F (I x κ W S) ≤ m :=
  (Submodule.finrank_map_le _ _).trans (dual_rank hS hm)

lemma greedy [FiniteDimensional F A] (hE : Tr x E) (hS : S ⊆ E) (hc : S.card = κ) :
    ∀ m ≤ finrank F (I x κ W E), ∃ T ⊆ E, S ⊆ T ∧ T.card = κ + m ∧ m ≤ finrank F (I x κ W T)
  | 0, _ => ⟨S, hS, Subset.rfl, hc, Nat.zero_le _⟩
  | m+1, hm => by
    obtain ⟨T, h1, h2, h3, h4⟩ := greedy hE hS hc m (by omega)
    by_contra hno
    have : I x κ W E ≤ I x κ W T := extend fun y hy => by
      obtain ⟨hy1, hy2⟩ := mem_sdiff.1 hy
      obtain ⟨μ, a, b⟩ := ex_dual (κ := κ) (hE.mono h1) (by omega) hy2
      refine ⟨μ, a, b, ?_⟩
      have e : I x κ W T = I x κ W (insert y T) :=
        Submodule.eq_of_le_of_finrank_le (I_mono (subset_insert _ _)) (by
          by_contra h
          exact hno ⟨insert y T, insert_subset hy1 h1, h2.trans (subset_insert _ _),
            by rw [card_insert_of_notMem hy2]; omega, by omega⟩)
      rw [e]; exact ⟨μ, a, rfl⟩
    have a := Submodule.finrank_mono this
    have b := I_rank (W := W) (hE.mono h1) h3.le
    omega

lemma ker_zero (hS : Tr x S) {m} (hm : S.card ≤ κ + m) (h : m ≤ finrank F (I x κ W S)) {l}
    (hl : l ∈ dual x κ S) (h0 : L l = 0) : l = 0 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (L ∘ₗ (dual x κ S).subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype] at h1
  have h2 := dual_rank hS hm
  have h3 : LinearMap.ker (L ∘ₗ (dual x κ S).subtype) = ⊥ :=
    Submodule.finrank_eq_zero.1 (by unfold I at h; omega)
  have : (⟨l, hl⟩ : dual x κ S) ∈ LinearMap.ker (L ∘ₗ (dual x κ S).subtype) := h0
  rw [h3, Submodule.mem_bot] at this
  exact congrArg Subtype.val this
end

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

lemma rank_null {V V' : Type} [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']
    (f : V →ₗ[F] V') (U : Submodule F V) [FiniteDimensional F U] :
    finrank F (U.map f) + finrank F (U ⊓ LinearMap.ker f : Submodule F V) = finrank F U := by
  have e := LinearMap.finrank_range_add_finrank_ker (f ∘ₗ U.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, show LinearMap.ker (f ∘ₗ U.subtype) =
    (U ⊓ LinearMap.ker f).comap U.subtype from Submodule.ext fun a => by simp,
    (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq] at e
  exact e

end DualParityCount
