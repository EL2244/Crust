import PolyMultipliers.ShortMultipleIndependence
/-! Lemma 3: mutual correlated agreement within half the distance for words `∑ θ^j u_j`, by root counting. -/
open Polynomial Finset Module Submodule
open scoped Classical
namespace PolyMultLevels
variable {B F : Type} [Field B] [Field F] [Algebra B F] {Dom : Finset B} {M : Type} {δ k : ℕ}
  (u : Fin (δ + 1) → M → Dom → F)

lemma roots_bad {p : F[X]} (hp : p ≠ 0) {n : ℕ} (hn : p.natDegree ≤ n) :
    ∃ bad : Finset F, #bad ≤ n ∧ ∀ ξ, p.eval ξ = 0 → ξ ∈ bad :=
  ⟨p.roots.toFinset, (Multiset.toFinset_card_le _).trans ((card_roots' p).trans hn),
    fun ξ h => by simpa [hp] using h⟩

lemma curve_deg (a : Fin (δ + 1) → F) : (∑ l : Fin (δ + 1), C (a l) * X ^ (l : ℕ)).natDegree ≤ δ :=
  natDegree_sum_le_of_forall_le _ _ fun l _ => (natDegree_C_mul_X_pow_le _ _).trans l.is_le

lemma curve_fit {N : Submodule F (M → Dom → F)} (h : ¬ ∀ l, u l ∈ N) :
    ∃ bad : Finset F, #bad ≤ δ ∧ ∀ ξ : F, ∑ l : Fin (δ + 1), ξ ^ (l : ℕ) • u l ∈ N → ξ ∈ bad := by
  obtain ⟨l, hl⟩ := not_forall.1 h
  obtain ⟨f, hf, hN⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hl inferInstance
  obtain ⟨bad, h1, h2⟩ := roots_bad (fun e => hf (by
    simpa [coeff_X_pow, Fin.val_inj] using congrArg (coeff · l) e)) (curve_deg fun l => f (u l))
  refine ⟨bad, h1, fun ξ hξ => h2 ξ ?_⟩
  have := (mem_bot F).1 (hN ▸ Submodule.mem_map_of_mem hξ)
  simpa only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, map_sum, map_smul, smul_eq_mul,
    mul_comm] using this

lemma curve_denom {j : ℕ} {S : Finset Dom}
    (h : ¬ ∀ ξ : F, ∃ D, Denom k j S (∑ l : Fin (δ + 1), ξ ^ (l : ℕ) • u l) D) :
    ∃ bad : Finset F, #bad ≤ (j + 1) * δ ∧
      ∀ ξ : F, (∃ D, Denom k j S (∑ l : Fin (δ + 1), ξ ^ (l : ℕ) • u l) D) → ξ ∈ bad := by
  obtain ⟨ξ₀, h0⟩ := not_forall.1 h
  obtain ⟨π, hπ, hr⟩ := exists_proj (RS (k + j) S) (fun t : Fin (j + 1) =>
    pm (X ^ (t : ℕ)) (∑ l : Fin (δ + 1), ξ₀ ^ (l : ℕ) • u l)) _ (fun t => subset_span ⟨t, rfl⟩)
    (no_denom_iff.1 h0)
  let A : Matrix (Fin (j + 1)) (Fin (j + 1)) F[X] :=
    Matrix.of fun t t' => ∑ l : Fin (δ + 1), C (π (pm (X ^ (t' : ℕ)) (u l)) t) * X ^ (l : ℕ)
  have hA : ∀ ξ : F, A.det.eval ξ = (Matrix.of fun t (t' : Fin (j + 1)) =>
      π (pm (X ^ (t' : ℕ)) (∑ l : Fin (δ + 1), ξ ^ (l : ℕ) • u l)) t).det := fun ξ => by
    rw [← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext t t'
    simp only [A, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sum, map_smul,
      coe_evalRingHom, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm]
  obtain ⟨bad, h1, h2⟩ := roots_bad (p := A.det) (n := (j + 1) * δ) (fun e => by
    have := hA ξ₀
    rw [e, eval_zero, eq_comm, ← Matrix.exists_mulVec_eq_zero_iff] at this
    obtain ⟨c, hc, h3⟩ := this
    have h4 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (Matrix.of fun t
      (t' : Fin (j + 1)) => π (pm (X ^ (t' : ℕ)) (∑ l : Fin (δ + 1), ξ₀ ^ (l : ℕ) • u l)) t))
    rw [← Matrix.rank, hr, finrank_fin_fun, add_eq_left, Submodule.finrank_eq_zero] at h4
    exact hc ((Submodule.eq_bot_iff _).1 h4 c h3)) (by
      rw [Matrix.det_apply]
      refine natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_smul_le _ _).trans
        ((natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ δ fun i _ => curve_deg _).trans ?_))
      simp)
  refine ⟨bad, h1, fun ξ hξ => h2 ξ ?_⟩
  have := mt no_denom_iff.2 (not_not.2 hξ)
  push Not at this
  obtain ⟨c, h3, hc⟩ := this
  rw [hA, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨c, hc, funext fun t => ?_⟩
  rw [← hπ _ h3, map_sum, Finset.sum_apply]
  simp only [map_smul, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
    mul_comm]

variable {V : M → Dom → F} {S T : Finset Dom}
/-- the polynomial that vanishes off `T` is a denominator -/
lemma denom_of_fit {j : ℕ} (h : V ∈ RS k T) (hj : #(S \ T) ≤ j) : ∃ D, Denom k j S V D := by
  obtain ⟨P, hP⟩ := h
  have hd : (∏ x ∈ S \ T, (X - C (algebraMap B F x))).natDegree ≤ j :=
    (natDegree_finsetProd_X_sub_C_eq_card _ _).trans_le hj
  refine ⟨_, fun c => _ * P c, prod_ne_zero_iff.2 fun x _ => X_sub_C_ne_zero _, hd,
    fun c => deg_mul_lt hd (hP c).1 le_rfl, fun c x hx => ?_⟩
  rw [ev_mul]
  by_cases hT : x ∈ T
  · rw [(hP c).2 x hT]
  · rw [ev_prod, prod_eq_zero (mem_sdiff.2 ⟨hx, hT⟩) (by simp [ev_X]), zero_mul, zero_mul]

/-- a root of the denominator can be divided out -/
lemma Frac.erase {j : ℕ} {D : F[X]} {P : M → F[X]} (h : Frac k (j + 1) S V D P) {x : Dom}
    (hx : x ∈ S) (h0 : ev D x = 0) : ∃ D, Denom k j (S.erase x) V D := by
  obtain ⟨D', rfl⟩ := dvd_iff_isRoot.2 h0
  choose P' hP using fun c => dvd_iff_isRoot.2
    (show ev (P c) x = 0 by rw [← h.eq c x hx, h0, zero_mul])
  refine ⟨D', P', right_ne_zero_of_mul h.ne, ?_, fun c => ?_, fun c y hy => ?_⟩
  · have := h.degD
    rw [natDegree_mul (X_sub_C_ne_zero _) (right_ne_zero_of_mul h.ne), natDegree_X_sub_C] at this
    omega
  · have := h.degP c
    rw [hP, degree_mul, degree_X_sub_C, add_comm, ← add_assoc, Nat.cast_add, Nat.cast_one] at this
    exact lt_of_add_lt_add_right this
  · have := h.eq c y (mem_of_mem_erase hy)
    rw [hP, ev_mul, ev_mul, mul_assoc] at this
    refine mul_left_cancel₀ (fun e => ne_of_mem_erase hy ?_) this
    rw [ev_sub, ev_X, ev_C, sub_eq_zero] at e
    exact Subtype.ext ((algebraMap B F).injective e)

lemma fit_eq {P Q : M → F[X]} (hP : ∀ c, (P c).degree < k ∧ ∀ x ∈ S, V c x = ev (P c) x)
    (hQ : ∀ c, (Q c).degree < k ∧ ∀ x ∈ T, V c x = ev (Q c) x) (h : k ≤ #(S ∩ T)) : P = Q :=
  funext fun c => sub_eq_zero.1 (eq_zero_of_ev (deg_lt_mono (deg_sub_lt (hP c).1 (hQ c).1) h)
    fun x hx => by
      rw [ev_sub, ← (hP c).2 x (mem_inter.1 hx).1, ← (hQ c).2 x (mem_inter.1 hx).2, sub_self])

/-- Agreement for curves within half the distance, for one variable. -/
theorem curves {e : ℕ} (hS : k + 2 * e ≤ #S) : ∃ bad : Finset F, #bad ≤ #S * δ ∧ ∀ ξ ∉ bad, ∀ T ⊆ S,
    #S ≤ #T + e → ∑ l : Fin (δ + 1), ξ ^ (l : ℕ) • u l ∈ RS k T → ∀ l, u l ∈ RS k T := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp, fun _ _ T hT _ _ l => ⟨0, by simp [subset_empty.1 hT]⟩⟩
  have ha := hne.card_pos
  have inter : ∀ S' ⊆ S, ∀ T ⊆ S, #S' + #T ≤ #S + #(S' ∩ T) := fun S' h T h' => by
    have := card_union_add_card_inter S' T
    have := card_le_card (union_subset h h')
    omega
  by_cases hex : ∃ j, ∃ S' ⊆ S, #S + j ≤ #S' + e ∧
    ∀ ξ : F, ∃ D, Denom k j S' (∑ l : Fin (δ + 1), ξ ^ (l : ℕ) • u l) D
  swap
  · obtain ⟨bad, h1, h2⟩ := curve_denom u fun h => hex ⟨e, S, Subset.rfl, le_rfl, h⟩
    refine ⟨bad, h1.trans (Nat.mul_le_mul_right _ (by omega)), fun ξ hξ T hT hc h =>
      absurd (h2 ξ (denom_of_fit h ?_)) hξ⟩
    rw [card_sdiff_of_subset hT]; omega
  obtain ⟨S', hS', hc', hall⟩ := Nat.find_spec hex
  have hmin := fun j => Nat.find_min hex (m := j)
  have hle := card_le_card hS'
  generalize Nat.find hex = j at hc' hall hmin
  cases j with
  | zero =>
    have hfit : ∀ ξ : F, ∑ l : Fin (δ + 1), ξ ^ (l : ℕ) • u l ∈ RS k S' := fun ξ => by
      have := mt no_denom_iff.2 (not_not.2 (hall ξ))
      push Not at this
      obtain ⟨c, h1, h2⟩ := this
      rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_zero,
        smul_mem_iff _ fun e => h2 (funext fun t => by rw [Fin.eq_zero t, e]; rfl)] at h1
      simpa only [Fin.val_zero, pow_zero, map_one, Module.End.one_apply, add_zero] using h1
    by_cases h0 : ∀ l, u l ∈ RS k S'
    swap
    · obtain ⟨bad, h1, h2⟩ := curve_fit u h0
      exact ⟨bad, h1.trans (Nat.le_mul_of_pos_left _ ha), fun ξ hξ => absurd (h2 ξ (hfit ξ)) hξ⟩
    have : ∀ x : Dom, ∃ bad : Finset F, #bad ≤ δ ∧ ∀ ξ ∉ bad,
        ∑ l : Fin (δ + 1), ξ ^ (l : ℕ) • u l ∈ RS k (insert x S') → ∀ l, u l ∈ RS k (insert x S') :=
      fun x => by
        by_cases h : ∀ l, u l ∈ RS k (insert x S')
        · exact ⟨∅, by simp, fun _ _ _ => h⟩
        · obtain ⟨bad, h1, h2⟩ := curve_fit u h
          exact ⟨bad, h1, fun ξ hξ q => absurd (h2 ξ q) hξ⟩
    choose bad h1 h2 using this
    refine ⟨S.biUnion bad, card_biUnion_le_card_mul _ _ _ fun x _ => h1 x,
      fun ξ hξ T hT hc ⟨Q, hQ⟩ l => ?_⟩
    obtain ⟨P, hP⟩ := h0 l
    obtain ⟨Q', hQ'⟩ := hfit ξ
    obtain rfl := fit_eq hQ' hQ (by have := inter _ hS' _ hT; omega)
    refine ⟨P, fun c => ⟨(hP c).1, fun x hx => ?_⟩⟩
    obtain ⟨P', hP'⟩ := h2 x ξ (fun q => hξ (mem_biUnion.2 ⟨x, hT hx, q⟩)) ⟨Q', fun c =>
      ⟨(hQ c).1, fun y hy => (mem_insert.1 hy).elim (· ▸ (hQ c).2 x hx) ((hQ' c).2 y)⟩⟩ l
    rw [fit_eq hP hP' (by rw [inter_eq_left.2 (subset_insert _ _)]; omega)]
    exact (hP' c).2 x (mem_insert_self _ _)
  | succ j =>
    choose! bad h1 h2 using fun x (hx : x ∈ S') => curve_denom u fun h => hmin j (Nat.lt_succ_self _)
      ⟨S'.erase x, (erase_subset _ _).trans hS', by rw [card_erase_of_mem hx]; omega, h⟩
    refine ⟨{ξ ∈ S'.biUnion bad | j + 1 ≤ #{x ∈ S' | ξ ∈ bad x}}, ?_,
      fun ξ hξ T hT hc ⟨Q, hQ⟩ => absurd ?_ hξ⟩
    · refine Nat.le_of_mul_le_mul_right ((card_mul_le_card_mul (fun ξ x => ξ ∈ bad x) (t := S')
        (n := (j + 1) * δ) (fun ξ hξ => (mem_filter.1 hξ).2) fun x hx => (card_le_card fun ξ hξ =>
          (mem_filter.1 hξ).2).trans (h1 x hx)).trans ?_) (Nat.succ_pos j)
      rw [mul_assoc, mul_comm δ]
      exact Nat.mul_le_mul_right _ hle
    · let T' : Finset Dom := {x | ∀ c, (∑ l : Fin (δ + 1), ξ ^ (l : ℕ) • u l) c x = ev (Q c) x}
      have key : j + 1 ≤ #{x ∈ S' | ξ ∈ bad x} := by
        by_cases hE : #(S' \ T') ≤ j
        · rw [filter_true_of_mem fun x hx => h2 x hx ξ (denom_of_fit (T := T')
            ⟨Q, fun c => ⟨(hQ c).1, fun y hy => (mem_filter.1 hy).2 c⟩⟩
            ((card_le_card (sdiff_subset_sdiff (erase_subset _ _) Subset.rfl)).trans hE))]
          omega
        · obtain ⟨D, P, h⟩ := hall ξ
          have hP := fit_eq (V := pm D _) (fun c => ⟨h.degP c, h.eq c⟩) (Q := fun c => D * Q c)
            (T := T) (fun c => ⟨deg_mul_lt h.degD (hQ c).1 le_rfl, fun x hx => by
              rw [pm_apply, (hQ c).2 x hx, ev_mul]⟩) (by have := inter _ hS' _ hT; omega)
          refine (not_le.1 hE).trans_le (card_le_card fun x hx => ?_)
          obtain ⟨hx, hx'⟩ := mem_sdiff.1 hx
          refine mem_filter.2 ⟨hx, h2 x hx ξ (h.erase hx (by_contra fun h0 => hx' ?_))⟩
          exact mem_filter.2 ⟨mem_univ _, fun c => mul_left_cancel₀ h0 (by
            rw [h.eq c x hx, hP, ev_mul])⟩
      obtain ⟨x, hx⟩ := card_pos.1 ((Nat.succ_pos j).trans_le key)
      exact mem_filter.2 ⟨mem_biUnion.2 ⟨x, mem_filter.1 hx⟩, key⟩
end PolyMultLevels
