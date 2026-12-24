import PolyMultipliers.SeedLemmaRado
/-! Words modulo Reed-Solomon codes: many witnesses, relations, descent. -/
open Polynomial Finset Module Submodule
open scoped Classical
namespace PolyMultLevels
variable {B E : Type} [Field B] [Field E] [Algebra B E] {Dom : Finset B} {M W : Type}

/-- `C_N(T)`: words that agree on `T` with a vector of polynomials of degree below `N` -/
def RS (N : ℕ) (T : Finset Dom) : Submodule E (M → Dom → E) where
  carrier := {V | ∃ P : M → E[X], ∀ c, (P c).degree < N ∧ ∀ x ∈ T, V c x = ev (P c) x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro f g ⟨P, hP⟩ ⟨Q, hQ⟩
    exact ⟨P + Q, fun c => ⟨deg_add_lt (hP c).1 (hQ c).1, fun x hx => by
      simp [(hP c).2 x hx, (hQ c).2 x hx]⟩⟩
  smul_mem' := by
    rintro a f ⟨P, hP⟩
    exact ⟨a • P, fun c => ⟨(degree_smul_le _ _).trans_lt (hP c).1, fun x hx => by
      simp [(hP c).2 x hx]⟩⟩

/-- multiplication of a word by a polynomial -/
noncomputable def pm : E[X] →ₐ[E] Module.End E (M → Dom → E) where
  toFun D :=
    { toFun := fun V c x => ev D x * V c x
      map_add' := fun _ _ => by funext c x; simp [mul_add]
      map_smul' := fun _ _ => by funext c x; simp [mul_left_comm] }
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_assoc]
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [add_mul]
  commutes' _ := by ext; simp

@[simp] lemma pm_apply (D : E[X]) (V : M → Dom → E) (c : M) (x : Dom) :
    pm D V c x = ev D x * V c x := rfl
lemma pm_pm (D D' : E[X]) (V : M → Dom → E) : pm D (pm D' V) = pm (D * D') V := by
  rw [map_mul]; rfl

variable {N N' : ℕ} {S T : Finset Dom}
lemma RS_anti (h : T ⊆ S) : (RS N S : Submodule E (M → Dom → E)) ≤ RS N T :=
  fun _ ⟨P, hP⟩ => ⟨P, fun c => ⟨(hP c).1, fun x hx => (hP c).2 x (h hx)⟩⟩
lemma RS_mono (h : N ≤ N') : (RS N S : Submodule E (M → Dom → E)) ≤ RS N' S :=
  fun _ ⟨P, hP⟩ => ⟨P, fun c => ⟨deg_lt_mono (hP c).1 h, (hP c).2⟩⟩
lemma pm_mem {D : E[X]} {d : ℕ} {V : M → Dom → E} (hV : V ∈ RS N S) (hD : D.natDegree ≤ d)
    (h : N + d ≤ N') : pm D V ∈ RS N' S :=
  let ⟨P, hP⟩ := hV
  ⟨fun c => D * P c, fun c => ⟨deg_mul_lt hD (hP c).1 h, fun x hx => by simp [(hP c).2 x hx]⟩⟩
lemma denom_iff {k r : ℕ} {V : M → Dom → E} {D : E[X]} :
    Denom k r S V D ↔ D ≠ 0 ∧ D.natDegree ≤ r ∧ pm D V ∈ RS (k + r) S :=
  ⟨fun ⟨P, h⟩ => ⟨h.ne, h.degD, P, fun c => ⟨h.degP c, h.eq c⟩⟩,
   fun ⟨a, b, P, h⟩ => ⟨P, a, b, fun c => (h c).1, fun c => (h c).2⟩⟩

section Many
variable {P : Type} [AddCommGroup P] [Module E P] [FiniteDimensional E P]
  (Lv : P →ₗ[E] (M → Dom → E))

lemma extend_aux (m : ℕ) : ∀ T ⊆ S, N ≤ #T →
    finrank E ((RS N T).comap Lv) ≤ finrank E ((RS N S).comap Lv) + m →
    ∃ T', T ⊆ T' ∧ T' ⊆ S ∧ #T' ≤ #T + m ∧ (RS N T').comap Lv ≤ (RS N S).comap Lv := by
  induction m with
  | zero =>
    exact fun T hT _ h => ⟨T, Subset.rfl, hT, le_rfl,
      (eq_of_le_of_finrank_le (comap_mono (RS_anti hT)) h).ge⟩
  | succ m ih =>
    intro T hT hK h
    by_cases h0 : (RS N T).comap Lv ≤ (RS N S).comap Lv
    · exact ⟨T, Subset.rfl, hT, by omega, h0⟩
    obtain ⟨d, hd, hd0⟩ := SetLike.not_le_iff_exists.1 h0
    obtain ⟨P, hP⟩ := id hd
    obtain ⟨c, x, hx, hne⟩ : ∃ c, ∃ x ∈ S, Lv d c x ≠ ev (P c) x := by
      by_contra hc
      push Not at hc
      exact hd0 ⟨P, fun c => ⟨(hP c).1, hc c⟩⟩
    have hlt : (RS N (insert x T)).comap Lv < (RS N T).comap Lv := by
      refine lt_of_le_of_ne (comap_mono (RS_anti (subset_insert _ _))) fun e => ?_
      rw [← e] at hd
      obtain ⟨Q, hQ⟩ := hd
      have : P c = Q c := by
        rw [← sub_eq_zero]
        refine eq_zero_of_ev (deg_lt_mono (deg_sub_lt (hP c).1 (hQ c).1) hK) fun y hy => ?_
        rw [ev_sub, ← (hP c).2 y hy, ← (hQ c).2 y (mem_insert_of_mem hy), sub_self]
      exact hne (this ▸ (hQ c).2 x (mem_insert_self _ _))
    have hr := finrank_lt_finrank_of_lt hlt
    obtain ⟨T', h1, h2, h3, h4⟩ := ih (insert x T) (insert_subset hx hT)
      (hK.trans (card_le_card (subset_insert _ _))) (by omega)
    have := card_insert_le x T
    exact ⟨T', (subset_insert _ _).trans h1, h2, by omega, h4⟩

lemma count_rigid {ι : Type} {K ρ : ℕ} (Rg : Finset ι → Prop)
    (up : ∀ T T' S, T ⊆ T' → T' ⊆ S → Rg T → Rg S → Rg T')
    (ext : ∀ S, Rg S → K + ρ ≤ #S → ∀ R ⊆ S, #R = K → ∃ T, R ⊆ T ∧ T ⊆ S ∧ #T = K + ρ ∧ Rg T) :
    ∀ (j m : ℕ) (S R : Finset ι), Rg S → #S = K + ρ + j → R ⊆ S → #R + m = K →
      (j + m).choose m ≤ #{T ∈ powersetCard (K + ρ) S | R ⊆ T ∧ Rg T} := by
  intro j
  induction j with
  | zero =>
    intro m S R hS hc hR _
    rw [zero_add, Nat.choose_self]
    exact card_pos.2 ⟨S, mem_filter.2 ⟨mem_powersetCard.2 ⟨Subset.rfl, hc⟩, hR, hS⟩⟩
  | succ j ihj =>
    intro m
    induction m with
    | zero =>
      intro S R hS hc hR hK
      obtain ⟨T, t1, t2, t3, t4⟩ := ext S hS (by omega) R hR hK
      rw [Nat.choose_zero_right]
      exact card_pos.2 ⟨T, mem_filter.2 ⟨mem_powersetCard.2 ⟨t2, t3⟩, t1, t4⟩⟩
    | succ m ihm =>
      intro S R hS hc hR hK
      obtain ⟨R', r1, r2, r3⟩ := exists_subsuperset_card_eq (n := K) hR (by omega) (by omega)
      obtain ⟨T, t1, t2, t3, t4⟩ := ext S hS (by omega) R' r2 r3
      obtain ⟨e, he, heT⟩ := exists_mem_notMem_of_card_lt_card (s := T) (t := S) (by omega)
      have heR : e ∉ R := fun h => heT (t1 (r1 h))
      have hT : T ⊆ S.erase e := subset_erase.2 ⟨t2, heT⟩
      have h1 := ihj (m + 1) (S.erase e) R (up _ _ _ hT (erase_subset _ _) t4 hS)
        (by rw [card_erase_of_mem he]; omega) (r1.trans (t1.trans hT)) hK
      have h2 := ihm S (insert e R) hS hc (insert_subset he hR)
        (by rw [card_insert_of_notMem heR]; omega)
      rw [show j + 1 + (m + 1) = (j + 1 + m) + 1 by omega, Nat.choose_succ_succ']
      rw [show j + (m + 1) = j + 1 + m by omega] at h1
      refine (add_le_add h2 h1).trans ?_
      rw [← card_union_of_disjoint]
      · refine card_le_card fun U hU => ?_
        simp only [mem_union, mem_filter, mem_powersetCard] at hU ⊢
        rcases hU with ⟨a, b, c⟩ | ⟨⟨a, a'⟩, b, c⟩
        · exact ⟨a, (subset_insert _ _).trans b, c⟩
        · exact ⟨⟨a.trans (erase_subset _ _), a'⟩, b, c⟩
      · rw [Finset.disjoint_left]
        intro U h h'
        simp only [mem_filter, mem_powersetCard] at h h'
        exact notMem_erase e S (h'.1.1 (h.2.1 (mem_insert_self _ _)))

/-- **Many witnesses.** Relations of codimension at most `ν` on `S` are the same on many small subsets. -/
theorem many {ν : ℕ} (h : finrank E P ≤ finrank E ((RS N S).comap Lv) + ν) (hS : N + ν ≤ #S) :
    (#S - ν).choose N ≤
      #{T ∈ powersetCard (N + ν) S | (RS N T).comap Lv = (RS N S).comap Lv} := by
  have up : ∀ T T' S' : Finset Dom, T ⊆ T' → T' ⊆ S' → (RS N T).comap Lv = (RS N S).comap Lv →
      (RS N S').comap Lv = (RS N S).comap Lv → (RS N T').comap Lv = (RS N S).comap Lv :=
    fun T T' S' a b c d => le_antisymm (c ▸ comap_mono (RS_anti a)) (d ▸ comap_mono (RS_anti b))
  have := count_rigid (K := N) (ρ := ν) (fun T => (RS N T).comap Lv = (RS N S).comap Lv) up
    (fun S' hS' hc R hR hK => by
      obtain ⟨T', h1, h2, h3, h4⟩ := extend_aux Lv ν R hR hK.ge
        ((finrank_le _).trans (by rwa [hS']))
      obtain ⟨T, h5, h6, h7⟩ := exists_subsuperset_card_eq h2 (hK ▸ h3) hc
      exact ⟨T, h1.trans h5, h6, h7, up _ _ _ h5 h6
        ((le_antisymm h4 (comap_mono (RS_anti h2))).trans hS') hS'⟩)
    (#S - (N + ν)) N S ∅ rfl (by omega) (empty_subset _) (by simp)
  rw [show #S - ν = #S - (N + ν) + N by omega]
  simpa using this
end Many

lemma lower {n t : ℕ} {u : M → Dom → E} (h : ∀ j ≤ t, pm (X ^ j) u ∈ RS (n + t) S)
    (hS : n + t < #S) : u ∈ RS n S := by
  obtain ⟨P, hP⟩ := h 0 (Nat.zero_le _)
  refine ⟨P, fun c => ⟨?_, by simpa using (hP c).2⟩⟩
  have h1 := (hP c).1
  rw [deg_lt_iff] at h1 ⊢
  by_contra hc
  push Not at hc
  have h2 := h1.resolve_left hc.1
  obtain ⟨Q, hQ⟩ := h (n + t - (P c).natDegree) (by omega)
  have h3 : (X ^ (n + t - (P c).natDegree) * P c).natDegree = n + t := by
    rw [natDegree_X_pow_mul _ hc.1]; omega
  have h4 : X ^ (n + t - (P c).natDegree) * P c - Q c = 0 := by
    refine eq_zero_of_ev (S := S) (deg_sub_lt ((deg_lt_iff _ _).2 (Or.inr (by omega)))
      (deg_lt_mono (hQ c).1 hS.le)) fun x hx => ?_
    have := (hP c).2 x hx
    simp only [pow_zero, pm_apply, ev_one, one_mul] at this
    rw [ev_sub, ← (hQ c).2 x hx, ev_mul, ← this, pm_apply, sub_self]
  rw [sub_eq_zero.1 h4] at h3
  rcases (deg_lt_iff _ _).1 (hQ c).1 with h5 | h5
  · rw [h5, natDegree_zero] at h3; omega
  · omega

variable [Fintype M]
/-- the Cayley-Hamilton step -/
lemma cayley {ν : ℕ} {α : E} (F : Submodule E (M → Dom → E)) (hN : RS N S ≤ F)
    (hr : finrank E F ≤ finrank E (RS N S : Submodule E (M → Dom → E)) + ν)
    (hF : F ≤ RS (N + 1) S ⊔ F.map (pm (X - C α))) :
    ∃ D : E[X], D ≠ 0 ∧ D.natDegree ≤ ν ∧ ∀ v ∈ F, pm D v ∈ RS (N + ν) S := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (RS N S : Submodule E (M → Dom → E))
  set G := q ⊓ F with hG
  have h1 : RS N S ⊔ G = F := by rw [hG, ← sup_inf_assoc_of_le _ hN, hq.sup_eq_top, top_inf_eq]
  have h2 := finrank_sup_add_finrank_inf_eq (RS N S) G
  rw [h1, hG, ← inf_assoc, hq.inf_eq_bot, bot_inf_eq, finrank_bot, ← hG] at h2
  have hl : ∀ a, ((X - C α) ^ a).natDegree ≤ a := fun a => by simp [natDegree_pow]
  have h3 : ∀ g : G, ∃ g' : G, g.1 - pm (X - C α) g'.1 ∈ RS (N + 1) S := fun g => by
    obtain ⟨y, hy, _, ⟨v, hv, rfl⟩, e⟩ := Submodule.mem_sup.1 (hF g.2.2)
    rw [← h1] at hv
    obtain ⟨c, hc, g', hg', rfl⟩ := Submodule.mem_sup.1 hv
    refine ⟨⟨g', hg'⟩, ?_⟩
    rw [← e, map_add, ← add_assoc, add_sub_cancel_right]
    exact add_mem hy (pm_mem hc (natDegree_X_sub_C α).le le_rfl)
  choose θ hθ using h3
  let b := Module.finBasis E G
  let Θ : G →ₗ[E] G := b.constr E fun i => θ (b i)
  have h4 : ∀ g : G, g.1 - pm (X - C α) (Θ g).1 ∈ RS (N + 1) S := fun g => by
    have : (⊤ : Submodule E G) ≤
        (RS (N + 1) S).comap (G.subtype - pm (X - C α) ∘ₗ G.subtype ∘ₗ Θ) := by
      rw [← b.span_eq, span_le, Set.range_subset_iff]
      intro i
      simpa [Θ] using hθ (b i)
    exact this mem_top
  have h5 : ∀ (a : ℕ) (g : G), g.1 - pm ((X - C α) ^ a) ((Θ ^ a) g).1 ∈ RS (N + a) S := by
    intro a g
    induction a with
    | zero => simp
    | succ a ih =>
      have := add_mem (RS_mono (Nat.le_succ _) ih) (pm_mem (h4 ((Θ ^ a) g)) (hl a) (by omega))
      rwa [map_sub, pm_pm, sub_add_sub_cancel, ← pow_succ, ← Module.End.mul_apply, ← pow_succ'] at this
  set h := finrank E G
  have hχ : Θ.charpoly.natDegree = h := Θ.charpoly_natDegree
  let D : E[X] := ∑ a ∈ range (h + 1), Θ.charpoly.coeff a • (X - C α) ^ (h - a)
  have hD : D.natDegree ≤ h := natDegree_sum_le_of_forall_le _ _ fun a _ =>
    (natDegree_smul_le _ _).trans ((hl _).trans (Nat.sub_le _ _))
  refine ⟨D, fun e => ?_, by omega, fun v hv => ?_⟩
  · have := congrArg (eval α) e
    rw [eval_finsetSum, sum_range_succ, sum_eq_zero fun a ha => by
      simp [Nat.sub_ne_zero_of_lt (mem_range.1 ha)], ← hχ] at this
    simp [Θ.charpoly_monic.leadingCoeff] at this
  · rw [← h1] at hv
    obtain ⟨c, hc, g, hg, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]
    refine add_mem (pm_mem hc hD (by omega)) ?_
    have h6 := congrArg (fun f : G →ₗ[E] G => pm ((X - C α) ^ h) (f ⟨g, hg⟩).1) Θ.aeval_self_charpoly
    simp only [aeval_eq_sum_range, hχ, LinearMap.sum_apply, LinearMap.smul_apply,
      Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, LinearMap.zero_apply, Submodule.coe_zero, map_zero] at h6
    rw [← sub_zero (pm D g), ← h6]
    simp only [D, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, ← sum_sub_distrib,
      ← smul_sub]
    refine Submodule.sum_mem _ fun a ha => smul_mem _ _ ?_
    have ha := mem_range.1 ha
    have := pm_mem (N' := N + ν) (h5 a ⟨g, hg⟩) (hl (h - a)) (by omega)
    rwa [map_sub, pm_pm, ← pow_add, Nat.sub_add_cancel (by omega)] at this

/-- `C_N(S)` plus the span of the words `p V_i` with `deg p < e` -/
noncomputable def Gn (N : ℕ) (S : Finset Dom) (e : ℕ) (V : W → M → Dom → E) :
    Submodule E (M → Dom → E) :=
  RS N S ⊔ span E {v | ∃ i, ∃ p : E[X], p.degree < e ∧ v = pm p (V i)}

omit [Fintype M] in
lemma mem_Gn {e : ℕ} {V : W → M → Dom → E} (i : W) {p : E[X]} (h : p.degree < e) :
    pm p (V i) ∈ Gn N S e V := mem_sup_right (subset_span ⟨i, p, h, rfl⟩)

omit [Fintype M] in
lemma pm_split (p : E[X]) (α : E) (v : M → Dom → E) :
    pm p v = p.eval α • v + pm (X - C α) (pm (p /ₘ (X - C α)) v) := by
  conv_lhs => rw [← modByMonic_add_div p (X - C α), modByMonic_X_sub_C_eq_C_eval]
  funext c x; simp

/-- **Relations**, from relations whose values at `α` span everything -/
lemma rel {κ t ν : ℕ} {α : E} {V : W → M → Dom → E} (hS : κ + t + ν < #S)
    (hr : finrank E (Gn (κ + t) S (t + 1) V) ≤
      finrank E (RS (κ + t) S : Submodule E (M → Dom → E)) + ν)
    (hα : ∀ i, V i ∈ RS (κ + t + 1) S ⊔ (Gn (κ + t) S (t + 1) V).map (pm (X - C α))) :
    ∃ D : E[X], D ≠ 0 ∧ D.natDegree ≤ ν ∧ ∀ i, pm D (V i) ∈ RS (κ + ν) S := by
  obtain ⟨D, h0, h1, h2⟩ := cayley (α := α) _ le_sup_left hr (_root_.sup_le
    ((RS_mono (Nat.le_succ _)).trans le_sup_left) (span_le.2 (by
      rintro _ ⟨i, p, hp, rfl⟩
      rw [pm_split p α]
      exact add_mem (smul_mem _ _ (hα i)) (mem_sup_right (mem_map_of_mem
        (mem_Gn i ((degree_divByMonic_le _ _).trans_lt hp)))))))
  refine ⟨D, h0, h1, fun i => lower (t := t) (fun j hj => ?_) (by omega)⟩
  rw [pm_pm, mul_comm, ← pm_pm, add_right_comm]
  exact h2 _ (mem_Gn i (by rw [degree_X_pow]; exact_mod_cast Nat.lt_succ_of_le hj))

/-- **Relations** for rank `ν ≤ t`: a common denominator of degree at most `ν` -/
theorem rel_small [Infinite E] [Fintype W] {κ t ν : ℕ} {V : W → M → Dom → E} (hν : ν ≤ t)
    (hS : κ + t + ν < #S) (hr : finrank E (Gn (κ + t) S (t + 1) V) ≤
      finrank E (RS (κ + t) S : Submodule E (M → Dom → E)) + ν) :
    ∃ D : E[X], D ≠ 0 ∧ D.natDegree ≤ ν ∧ ∀ i, pm D (V i) ∈ RS (κ + ν) S := by
  have h1 : ∀ i, ∃ p : E[X], p ≠ 0 ∧ p.degree < (t + 1 : ℕ) ∧ pm p (V i) ∈ RS (κ + t) S := fun i => by
    by_contra hc
    push Not at hc
    have := rank_of_indep (fun j : ℕ => pm (X ^ j) (V i)) (RS (κ + t) S) (range (t + 1))
      (fun c h j hj => by
        by_contra hne
        refine hc (∑ j ∈ range (t + 1), c j • X ^ j) (fun e => hne ?_) (deg_sum_lt _ fun j hj =>
          (degree_smul_le _ _).trans_lt ?_) (by simpa only [map_sum, map_smul, LinearMap.sum_apply,
            LinearMap.smul_apply] using h)
        · simpa [coeff_X_pow, hj] using congrArg (coeff · j) e
        · rw [degree_X_pow]; exact_mod_cast mem_range.1 hj)
      (Gn (κ + t) S (t + 1) V) le_sup_left fun j hj =>
        mem_Gn i (by rw [degree_X_pow]; exact_mod_cast mem_range.1 hj)
    rw [card_range] at this
    omega
  choose p h0 hp h2 using h1
  obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset (∏ i, p i).roots.toFinset
  rw [Multiset.mem_toFinset, mem_roots (prod_ne_zero_iff.2 fun i _ => h0 i), IsRoot, eval_prod,
    ← Ne, prod_ne_zero_iff] at hα
  refine rel (α := α) hS hr fun i => (smul_mem_iff _ (hα i (mem_univ _))).1 ?_
  rw [eq_sub_of_add_eq (pm_split (p i) α (V i)).symm]
  exact sub_mem (mem_sup_left (RS_mono (Nat.le_succ _) (h2 i))) (mem_sup_right (mem_map_of_mem
    (mem_Gn i ((degree_divByMonic_le _ _).trans_lt (hp i)))))

section Desc
variable {E' : Type} [Field E'] [Algebra B E']
noncomputable def desc (f : E →ₗ[B] E') (P : E[X]) : E'[X] := P.sum fun n a => monomial n (f a)

lemma desc_coeff (f : E →ₗ[B] E') (P : E[X]) (n : ℕ) : (desc f P).coeff n = f (P.coeff n) := by
  simp only [desc, sum_def, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

lemma desc_deg (f : E →ₗ[B] E') (P : E[X]) : (desc f P).degree ≤ P.degree := by
  rw [degree_le_iff_coeff_zero]
  intro m hm
  rw [desc_coeff, coeff_eq_zero_of_degree_lt hm, map_zero]

lemma desc_ev (f : E →ₗ[B] E') (P : E[X]) (x : Dom) : ev (desc f P) x = f (ev P x) := by
  rw [ev, ev, eval_eq_sum (p := P)]
  simp only [desc, sum_def, eval_finsetSum, eval_monomial, map_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [← map_pow, ← map_pow, mul_comm (P.coeff n), mul_comm, ← Algebra.smul_def, ← Algebra.smul_def,
    map_smul]

omit [Fintype M] in
lemma RS_map (f : E →ₗ[B] E') {V : M → Dom → E} (h : V ∈ RS N S) : (fun c x => f (V c x)) ∈ RS N S :=
  let ⟨P, hP⟩ := h
  ⟨fun c => desc f (P c), fun c => ⟨(desc_deg f _).trans_lt (hP c).1, fun x hx => by
    rw [desc_ev, ← (hP c).2 x hx]⟩⟩

omit [Fintype M] in
/-- **Descent**: a common denominator over an extension gives one over the base field -/
lemma descend {k r : ℕ} {U : W → M → Dom → B} {D : E[X]}
    (h : ∀ i, Denom k r S (fun c x => algebraMap B E (U i c x)) D) : CommonDenom k r U S := by
  by_cases hD : D = 0
  · exact ⟨0, fun i => let ⟨_, hs⟩ := h i; absurd hD hs.ne⟩
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero B (leadingCoeff_ne_zero.2 hD)
  refine ⟨desc f D, fun i => ?_⟩
  obtain ⟨P, h⟩ := h i
  refine ⟨fun c => desc f (P c), fun e => hf ?_,
    (natDegree_le_natDegree (desc_deg f D)).trans h.degD,
    fun c => (desc_deg f _).trans_lt (h.degP c), fun c x hx => ?_⟩
  · rw [leadingCoeff, ← desc_coeff, e, coeff_zero]
  · rw [desc_ev, desc_ev, ← h.eq c x hx, mul_comm (ev D x), ← Algebra.smul_def, map_smul,
      smul_eq_mul, mul_comm]
end Desc
end PolyMultLevels
