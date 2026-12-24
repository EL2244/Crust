import PolyMultipliers.ProductSpaces
/-! Light tuples: a fixed tuple of fractions rarely survives. -/
open Polynomial Finset Module
open scoped Classical
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {B W : Type} [Field B] [Fintype W] {Dom : Finset B} {e : ℕ}

lemma poly_coeffs {p : B[X]} (hp : p.degree < e) : poly (fun j : Fin e => p.coeff j) = p :=
  (sum_fin (fun n a => C a * X ^ n) (by simp) hp).trans (sum_C_mul_X_pow_eq _)

/-- a common denominator without a common root -/
lemma lowest_terms (φ : W → RatFunc B) : ∃ (D : B[X]) (P : W → B[X]), D ≠ 0 ∧
    (∀ a, φ a = rat (P a) / rat D) ∧
    ∀ α : AlgebraicClosure B, aeval α D = 0 → (fun a => aeval α (P a)) ≠ 0 := by
  have ex : ∃ n, ∃ (D : B[X]) (P : W → B[X]), D.natDegree = n ∧ D ≠ 0 ∧
      ∀ i, φ i = rat (P i) / rat D :=
    let ⟨D, P, h1, h2⟩ := common_denom φ; ⟨_, D, P, rfl, h1.ne_zero, h2⟩
  obtain ⟨D, P, hn, hD, hP⟩ := Nat.find_spec ex
  refine ⟨D, P, hD, hP, fun α h0 h1 => ?_⟩
  have hi : IsIntegral B α := Algebra.IsIntegral.isIntegral α
  obtain ⟨D', e⟩ := minpoly.dvd B α h0
  choose P' hP' using fun a => minpoly.dvd B α (congrFun h1 a)
  have hD' : D' ≠ 0 := fun h0 => hD (by rw [e, h0, mul_zero])
  refine Nat.find_min ex (m := D'.natDegree) ?_ ⟨D', P', rfl, hD', fun i => ?_⟩
  · rw [← hn, e, natDegree_mul (minpoly.ne_zero hi) hD']
    exact Nat.lt_add_of_pos_left (minpoly.natDegree_pos hi)
  · rw [hP i, hP' i, e, rat, rat, map_mul, map_mul, mul_div_mul_left _ _ (rat_ne (minpoly.ne_zero hi))]

variable [Fintype B]

lemma Pr_poly_onto {A : Type} [AddCommGroup A] [Fintype A] (f : (W → B[X]) → A)
    (hf : ∀ q q', f (q + q') = f q + f q') (onto : ∀ v, ∃ q : W → B[X], (∀ a, (q a).degree < e) ∧ f q = v)
    (v : A) : Pr (fun z : W → Fin e → B => f (fun a => poly (z a)) = v) = 1 / Fintype.card A := by
  refine Pr_onto (AddMonoidHom.mk' (fun z : W → Fin e → B => f fun a => poly (z a)) fun z z' => ?_)
    (fun v => ?_) v
  · rw [← hf]
    exact congrArg f (_root_.funext fun a => poly_add _ _)
  · obtain ⟨q, h1, h2⟩ := onto v
    exact ⟨fun a j => (q a).coeff j, (congrArg f (_root_.funext fun a => poly_coeffs (h1 a))).trans h2⟩

/-- the events "`ψ(x)·w_x = 0`" are `e`-wise independent -/
theorem accidental {J : ℕ} (heJ : e ≤ J + 1) (M : W → B[X]) {m : B[X]} (hm : ∀ x : Dom, ev m x ≠ 0)
    (w : Dom → W → B) :
    Pr (fun z : W → Fin e → B =>
      J < #{x : Dom | w x ≠ 0 ∧ ∑ a, ev (lateMult M m z a) x * w x a = 0}) ≤
      (#Dom).choose e * (1 / Fintype.card B) ^ e / (J + 1).choose e := by
  refine (Pr_count (powersetCard e univ) (fun (T : Finset Dom) (z : W → Fin e → B) =>
    ∀ x ∈ T, w x ≠ 0 ∧ ∑ a, ev (lateMult M m z a) x * w x a = 0) (Nat.choose_pos heJ)
    fun z hz => ?_).trans ?_
  · refine (Nat.choose_le_choose e hz).trans ?_
    rw [← card_powersetCard]
    refine card_le_card fun T hT => ?_
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hT ⊢
    exact ⟨hT.2, fun x hx => by simpa using hT.1 hx⟩
  gcongr
  refine (sum_le_card_nsmul _ _ ((1 / Fintype.card B : ℝ) ^ e) fun T hT => ?_).trans_eq (by simp)
  have hT := (mem_powersetCard.1 hT).2
  by_cases h : ∀ x ∈ T, w x ≠ 0
  swap
  · exact (Pr_false fun z hz => h fun x hx => (hz x hx).1).trans_le (by positivity)
  choose a ha using fun x : T => Function.ne_iff.1 (h x x.2)
  have hi : Set.InjOn (fun x : T => (x.1 : B)) (univ : Finset T) :=
    (Subtype.val_injective.comp Subtype.val_injective).injOn
  have := Pr_poly_onto (e := e) (fun (q : W → B[X]) (x : T) => ∑ a, ev m x.1 * ev (q a) x.1 * w x a)
    (fun q q' => by funext x; simp [mul_add, add_mul, sum_add_distrib]) (fun v => ⟨fun b =>
      Lagrange.interpolate univ (fun x : T => (x.1 : B))
        fun x => if b = a x then v x / (ev m x.1 * w x (a x)) else 0, fun b => by
          simpa [hT] using Lagrange.degree_interpolate_lt _ hi, by
      funext x
      have h1 := hm x.1
      have h2 : w x (a x) ≠ 0 := ha x
      have h3 : ∀ r : T → B, ev (Lagrange.interpolate univ (fun x : T => (x.1 : B)) r) x.1 = r x :=
        fun r => Lagrange.eval_interpolate_at_node r hi (mem_univ x)
      simp only [h3, mul_ite, ite_mul, mul_zero, zero_mul, sum_ite_eq', mem_univ, ite_true]
      field_simp⟩) fun x => -∑ a, ev (M a) x.1 * w x a
  rw [Fintype.card_fun, Fintype.card_coe, hT, Nat.cast_pow, ← one_div_pow] at this
  refine le_trans ?_ this.le
  apply Pr_mono
  intro z hz
  funext x
  have := (hz x x.2).2
  simp only [lateMult, ev_add, ev_mul, add_mul, sum_add_distrib] at this
  exact eq_neg_of_add_eq_zero_right this

lemma avoid_vectors {Ω : Type} [Field Ω] [Algebra B Ω] (Vs : Finset (W → Ω)) (h0 : ∀ v ∈ Vs, v ≠ 0)
    (h : #Vs < Fintype.card B) : ∃ l : W → B, ∀ v ∈ Vs, ∑ a, l a • v a ≠ 0 := by
  have := Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt (univ : Finset Vs)
    (fun v => LinearMap.ker (Fintype.linearCombination B v.1)) (fun v e => h0 v v.2 (by
      funext a
      have : Pi.single a 1 ∈ LinearMap.ker (Fintype.linearCombination B v.1) := e ▸ Submodule.mem_top
      simpa using this)) (by simpa using h)
  obtain ⟨l, -, hl⟩ := Set.exists_of_ssubset this
  simp only [mem_univ, Set.iUnion_true, Set.mem_iUnion, not_exists] at hl
  exact ⟨l, fun v hv e => hl ⟨v, hv⟩ e⟩

/-- a tuple of weight at least `c` gives a polynomial of low degree with probability `Q^(-c)` -/
lemma heavy {c k' : ℕ} (h0 : 0 < c) (he : c ≤ e) (hQ : c < Fintype.card B) (M : W → B[X]) {m D : B[X]}
    {P : W → B[X]} (m0 : m ≠ 0) (hD : D ≠ 0)
    (hco : ∀ α : AlgebraicClosure B, aeval α D = 0 → (fun a => aeval α (P a)) ≠ 0)
    (h : ¬ (D.natDegree ≤ c - 1 ∧ ∀ a, (P a).degree < (k' + (c - 1) : ℕ))) :
    Pr (fun z : W → Fin e → B => ∃ G : B[X], G.degree < (k' + e - 1 : ℕ) ∧
      m * D * G = ∑ a, lateMult M m z a * P a) ≤ (1 / Fintype.card B) ^ c := by
  let φ := algebraMap B (AlgebraicClosure B)
  have hr : (D.map φ).roots.card = D.natDegree :=
    (IsAlgClosed.splits _).natDegree_eq_card_roots.symm.trans (natDegree_map _)
  obtain ⟨l, s, s1, s2, s3, s4⟩ : ∃ (l : W → B) (s : Multiset (AlgebraicClosure B)), s.card ≤ c ∧
      s ≤ (D.map φ).roots ∧ (∀ α ∈ s, aeval α (∑ a, l a • P a) ≠ 0) ∧ (s.card < c →
        s.card = D.natDegree ∧ ∃ n, k' + (c - 1) ≤ n ∧ (∑ a, l a • P a).coeff n ≠ 0) := by
    have hv : ∀ s ≤ (D.map φ).roots, ∀ v ∈ s.toFinset.image fun α a => aeval α (P a), v ≠ 0 := by
      intro s hs v hv
      obtain ⟨α, hα, rfl⟩ := mem_image.1 hv
      have := (mem_roots (map_ne_zero hD)).1 (Multiset.mem_of_le hs (Multiset.mem_toFinset.1 hα))
      exact hco α (by rwa [IsRoot, eval_map_algebraMap] at this)
    by_cases hc : c ≤ D.natDegree
    · obtain ⟨s, hs⟩ := Multiset.card_pos_iff_exists_mem.1 (show 0 < (Multiset.powersetCard c
        (D.map φ).roots).card by rw [Multiset.card_powersetCard, hr]; exact Nat.choose_pos hc)
      obtain ⟨a1, a2⟩ := Multiset.mem_powersetCard.1 hs
      obtain ⟨l, hl⟩ := avoid_vectors (B := B) _ (hv s a1)
        ((card_image_le.trans (Multiset.toFinset_card_le _)).trans_lt (by omega))
      exact ⟨l, s, a2.le, a1, fun α hα => by
        simpa using hl _ (mem_image_of_mem _ (Multiset.mem_toFinset.2 hα)), by omega⟩
    · obtain ⟨a, n, hn, ha⟩ : ∃ a n, k' + (c - 1) ≤ n ∧ (P a).coeff n ≠ 0 := by
        by_contra hn
        push Not at hn
        exact h ⟨by omega, fun a => (degree_lt_iff_coeff_zero _ _).2 (hn a)⟩
      obtain ⟨l, hl⟩ := avoid_vectors (B := B) (insert (fun a => φ ((P a).coeff n))
        ((D.map φ).roots.toFinset.image fun α a => aeval α (P a))) (fun v h =>
          (mem_insert.1 h).elim (fun e e' => ha (by simpa [e] using congrFun e' a)) (hv _ le_rfl v))
        ((card_insert_le _ _).trans_lt (by
          have := (card_image_le (f := fun α a => aeval α (P a))).trans
            (Multiset.toFinset_card_le (D.map φ).roots)
          omega))
      refine ⟨l, _, by omega, le_rfl, fun α hα => by simpa using hl _ (mem_insert_of_mem
        (mem_image_of_mem _ (Multiset.mem_toFinset.2 hα))), fun _ => ⟨hr, n, hn, fun e => ?_⟩⟩
      refine hl _ (mem_insert_self _ _) ?_
      have := congrArg φ e
      simpa [φ, Algebra.smul_def] using this
  generalize hV : ∑ a, l a • P a = V at s3 s4
  let ex : Fin c → ℕ := fun i => if i < s.card then i else e - c + i
  have hex : ex.Injective := fun i j h => Fin.ext (by simp only [ex] at h; split_ifs at h <;> omega)
  let q : (Fin c → B) → B[X] := fun p => ∑ i, monomial (ex i) (p i)
  have hq : ∀ p, (q p).degree < e := fun p => deg_sum_lt _ fun i _ =>
    (degree_monomial_le _ _).trans_lt (by
      have := i.2
      exact_mod_cast (by simp only [ex]; split_ifs <;> omega : ex i < e))
  have h1 := Pr_dir (fun (p : Fin c → B) a (j : Fin e) => (l a • q p).coeff j) (fun p p' => by
      funext a j; simp [q, sum_add_distrib])
    (fun z : W → Fin e → B => ∑ a, m * poly (z a) * P a) (fun z z' => by
      simp [poly_add, mul_add, add_mul, sum_add_distrib])
    ((degreeLT B (k' + e - 1)).map (LinearMap.mulLeft B (m * D))) (∑ a, M a * P a)
  refine le_trans ?_ (h1.trans ((Pr_le_of_card (n := 1) (card_le_one_iff_subset_singleton.2
    ⟨0, fun p hp => mem_singleton.2 (by_contra fun hp0 => ?_)⟩)).trans_eq (by simp)))
  · apply Pr_mono
    rintro z ⟨G, g1, g2⟩
    exact ⟨G, mem_degreeLT.2 g1, g2.trans (by simp only [lateMult, add_mul, sum_add_distrib])⟩
  simp only [mem_filter, mem_univ, true_and] at hp
  obtain ⟨G, g1, g2⟩ := hp
  have e1 : D * G = q p * V := by
    refine mul_left_cancel₀ m0 ?_
    rw [← mul_assoc, ← hV, mul_sum, mul_sum]
    refine Eq.trans g2 (sum_congr rfl fun a _ => ?_)
    rw [poly_coeffs ((degree_smul_le _ _).trans_lt (hq p))]
    simp [mul_assoc]
  have hq0 : q p ≠ 0 := fun e => hp0 (_root_.funext fun i => by
    simpa [q, coeff_monomial, hex.eq_iff] using congrArg (coeff · (ex i)) e)
  have hV0 : V ≠ 0 := by
    rintro rfl
    rcases s1.eq_or_lt with h | h
    · obtain ⟨α, hα⟩ := Multiset.card_pos_iff_exists_mem.1 (h ▸ h0)
      exact s3 α hα (map_zero _)
    · obtain ⟨-, n, -, hn⟩ := s4 h
      exact hn (coeff_zero _)
  have hG : G ≠ 0 := right_ne_zero_of_mul (e1 ▸ mul_ne_zero hq0 hV0)
  have h2 : s.card ≤ (q p).natDegree := by
    refine (Multiset.card_le_card (t := ((q p).map φ).roots) (Multiset.le_iff_count.2 fun α => ?_)).trans
      ((card_roots' _).trans natDegree_map_le)
    by_cases hα : α ∈ s
    swap
    · simp [hα]
    have hne := mul_ne_zero (map_ne_zero (f := φ) hq0) (map_ne_zero (f := φ) hV0)
    have := rootMultiplicity_le_rootMultiplicity_of_dvd (p := D.map φ) hne
      ⟨G.map φ, by rw [← Polynomial.map_mul, ← e1, Polynomial.map_mul]⟩ α
    rw [rootMultiplicity_mul hne, rootMultiplicity_eq_zero (p := V.map φ) (by
      rw [IsRoot, eval_map_algebraMap]; exact s3 α hα), add_zero] at this
    rw [count_roots]
    exact (Multiset.le_iff_count.1 s2 α).trans ((count_roots _).trans_le this)
  obtain ⟨i, hi⟩ : ∃ i, ex i = (q p).natDegree := by
    by_contra hn
    push Not at hn
    refine leadingCoeff_ne_zero.2 hq0 ?_
    rw [leadingCoeff]
    generalize (q p).natDegree = n at hn
    simp [q, coeff_monomial, hn]
  have h3 := i.2
  have h4 := ((deg_lt_iff _ _).1 (mem_degreeLT.1 g1)).resolve_left hG
  have h5 := congrArg natDegree e1
  rw [natDegree_mul hD hG, natDegree_mul hq0 hV0] at h5
  simp only [ex] at hi
  split_ifs at hi with h6
  · omega
  obtain ⟨h7, n, h8, h9⟩ := s4 (by omega)
  have := le_natDegree_of_ne_zero h9
  omega

theorem light {F T : Type} [Field F] [Fintype F] [Algebra B F] {c k' As J : ℕ} (hc : finrank B F = c)
    (he : c ≤ e) (hQ : c < Fintype.card B) (heJ : e ≤ J + 1)
    (hJ : ((#Dom).choose e * (1 / Fintype.card B) ^ e / (J + 1).choose e : ℝ) ≤ 1 / Fintype.card F)
    (U : W → Dom → B) {χ : T → F} (hχ : ∀ j, IsGenerator B (χ j)) (υ : W → T → F) (M : W → B[X])
    {m : B[X]} (m0 : m ≠ 0) (hm : ∀ x : Dom, ev m x ≠ 0) (hmχ : ∀ j, aeval (χ j) m ≠ 0)
    (φ : W → RatFunc B) (hφ : ¬ ∃ S D P, As - J ≤ #S ∧
      Frac k' (c - 1) S (fun a x => ev m x * U a x) D P ∧ (∀ a, φ a = rat (P a) / rat (m * D)) ∧
      ∀ a j, aeval (χ j) (P a) = υ a j * aeval (χ j) (m * D)) :
    Pr (fun z : W → Fin e → B => ∃ G, rat G = ∑ a, rat (lateMult M m z a) * φ a ∧
      Survives U (k' + e - 1) As χ υ (lateMult M m z) G) ≤ 1 / Fintype.card F := by
  obtain ⟨D, P, hD, h1, hco⟩ := lowest_terms fun a => rat m * φ a
  have h2 : ∀ a, φ a = rat (P a) / rat (m * D) := fun a => by
    rw [show rat (m * D) = rat D * rat m from (map_mul _ _ _).trans (mul_comm _ _), ← div_div, ← h1 a,
      mul_div_cancel_left₀ _ (rat_ne m0)]
  simp only [h2, rat_eq_iff (mul_ne_zero m0 hD)]
  by_cases h3 : D.natDegree ≤ c - 1 ∧ ∀ a, (P a).degree < (k' + (c - 1) : ℕ)
  swap
  · refine le_trans ?_ ((heavy (hc ▸ finrank_pos) he hQ M m0 hD hco h3).trans_eq (by
      rw [Module.card_eq_pow_finrank (K := B) (V := F), hc, Nat.cast_pow, one_div_pow]))
    apply Pr_mono
    exact fun z ⟨G, g1, g2⟩ => ⟨G, g2.1, g1⟩
  let w : Dom → W → B := fun x a => ev (P a) x - ev D x * (ev m x * U a x)
  let Fit : Finset Dom := {x | w x = 0}
  by_cases h4 : As - J ≤ #Fit
  swap
  · refine le_trans ?_ ((accidental heJ M hm w).trans hJ)
    apply Pr_mono
    rintro z ⟨G, g1, -, -, g2⟩
    have h5 := le_card_sdiff Fit (passing univ U (lateMult M m z) G)
    refine lt_of_lt_of_le (by omega)
      (card_le_card (s := passing univ U (lateMult M m z) G \ Fit) fun x hx => ?_)
    simp only [Fit, passing, mem_sdiff, mem_filter, mem_univ, true_and] at hx ⊢
    refine ⟨hx.2, ?_⟩
    have := congrArg (ev · x) g1
    simp only [ev_mul, ev_sum, hx.1, mul_sum] at this
    simp only [w, mul_sub, sum_sub_distrib, ← this, sub_eq_zero]
    exact sum_congr rfl fun a _ => by ring
  obtain ⟨a, j, h5⟩ : ∃ a j, aeval (χ j) (P a) - υ a j * aeval (χ j) (m * D) ≠ 0 := by
    by_contra hn
    push Not at hn
    refine hφ ⟨_, D, P, h4, ⟨hD, h3.1, h3.2, fun a x hx => ?_⟩, h2, fun a j => sub_eq_zero.1 (hn a j)⟩
    simp only [Fit, mem_filter, mem_univ, true_and] at hx
    exact (sub_eq_zero.1 (congrFun hx a)).symm
  have := Pr_poly_onto (e := e) (fun q : W → B[X] => ∑ a, aeval (χ j) m * aeval (χ j) (q a) *
      (aeval (χ j) (P a) - υ a j * aeval (χ j) (m * D)))
    (fun q q' => by simp only [Pi.add_apply, map_add, mul_add, add_mul, sum_add_distrib])
    (fun v => ⟨fun b => if b = a then rep B (χ j)
      (v / (aeval (χ j) m * (aeval (χ j) (P a) - υ a j * aeval (χ j) (m * D)))) else 0, fun b => by
        dsimp only
        split_ifs
        · exact deg_lt_mono (rep_spec (hχ j) _).1 (by omega)
        · simp, by
      have := hmχ j
      simp only [apply_ite (aeval (χ j)), map_zero, (rep_spec (hχ j) _).2, mul_ite, ite_mul, mul_zero,
        zero_mul, sum_ite_eq', mem_univ, ite_true]
      field_simp⟩)
    (-∑ a, aeval (χ j) (M a) * (aeval (χ j) (P a) - υ a j * aeval (χ j) (m * D)))
  refine le_trans ?_ this.le
  apply Pr_mono
  rintro z ⟨G, g1, -, g2, -⟩
  have := congrArg (aeval (χ j)) g1
  rw [map_mul, g2 j, map_sum, mul_sum, eq_comm, ← sub_eq_zero, ← sum_sub_distrib] at this
  rw [eq_neg_iff_add_eq_zero, ← sum_add_distrib, ← this]
  exact sum_congr rfl fun a _ => by simp only [lateMult, map_add, map_mul]; ring
end PolyMultLevels
