import Support.DeepPinDefs

/-! Probability and counting lemmas for the deep pin. -/
open Polynomial Finset Module
namespace PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
set_option linter.unusedSectionVars false

section Prob
variable {Ω β : Type*} [Fintype Ω]
open Classical in
lemma markov (J : Finset β) (w : β → ℚ) (hw : ∀ j ∈ J, 0 ≤ w j) (ev : β → Ω → Prop) {c : ℚ}
    (hc : 0 < c) (p : Ω → Prop) (hp : ∀ ω, p ω → c ≤ ∑ j ∈ J, if ev j ω then w j else 0) :
    Pr p ≤ (∑ j ∈ J, w j * Pr (ev j)) / c := by
  rw [le_div_iff₀ hc]
  unfold Pr
  simp only [← mul_div_assoc, ← sum_div]
  rw [div_mul_eq_mul_div]
  gcongr
  calc ((univ.filter p).card : ℚ) * c = ∑ ω ∈ univ.filter p, c := by simp
    _ ≤ ∑ ω ∈ univ.filter p, ∑ j ∈ J, if ev j ω then w j else 0 :=
      sum_le_sum fun ω h => hp ω (mem_filter.1 h).2
    _ ≤ ∑ ω, ∑ j ∈ J, if ev j ω then w j else 0 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ω _ _ => sum_nonneg fun j hj => by
        split_ifs; exacts [hw j hj, le_rfl]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_filter]; simp [mul_comm]

lemma union (J : Finset β) (ev : β → Ω → Prop) (b : β → ℚ) (hb : ∀ j ∈ J, Pr (ev j) ≤ b j)
    (p : Ω → Prop) (hp : ∀ ω, p ω → ∃ j ∈ J, ev j ω) : Pr p ≤ ∑ j ∈ J, b j := by
  classical
  refine (markov J (fun _ => 1) (by simp) ev one_pos p fun ω h => ?_).trans ?_
  · obtain ⟨j, hj, e⟩ := hp ω h
    refine le_trans ?_ (single_le_sum (fun i _ => ?_) hj)
    · simp [e]
    · split_ifs <;> norm_num
  · simpa using sum_le_sum hb

lemma Pr_or {p p' : Ω → Prop} {a b : ℚ} (h : Pr p ≤ a) (h' : Pr p' ≤ b) :
    Pr (fun ω => p ω ∨ p' ω) ≤ a + b := by
  have := union (univ : Finset Bool) (fun j => cond j p p') (fun j => cond j a b)
    (by rintro (_ | _) <;> simpa) (fun ω => p ω ∨ p' ω) (by
      rintro ω (h | h)
      exacts [⟨true, by simp, h⟩, ⟨false, by simp, h⟩])
  simpa using this

lemma pair_union (H : Finset β) (ev : β → β → Ω → Prop) (hs : ∀ a b ω, ev a b ω → ev b a ω) {c : ℚ}
    (hc : 0 ≤ c) (hb : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → Pr (ev a b) ≤ c) :
    Pr (fun ω => ∃ a ∈ H, ∃ b ∈ H, a ≠ b ∧ ev a b ω) ≤ (H.card : ℚ) ^ 2 / 2 * c := by
  classical
  refine (markov (H ×ˢ H) (fun _ => 1) (by simp) (fun j ω => j.1 ≠ j.2 ∧ ev j.1 j.2 ω) two_pos _
    ?_).trans ?_
  · rintro ω ⟨a, ha, b, hb, hab, e⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := {(a, b), (b, a)}) ?_ fun i _ _ => ?_)
    · rw [sum_pair (by simp [hab]), ite_eq_left ⟨hab, e⟩, ite_eq_left ⟨hab.symm, hs _ _ _ e⟩]; norm_num
    · intro j; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl) <;> simp [ha, hb]
    · split_ifs <;> norm_num
  · rw [div_mul_eq_mul_div]
    gcongr
    refine (sum_le_card_nsmul _ _ c fun j hj => ?_).trans (by simp [sq])
    rw [one_mul]
    by_cases h : j.1 = j.2
    · rw [Pr_false fun ω e => e.1 h]; exact hc
    · exact (Pr_mono fun ω e => e.2).trans (hb _ (mem_product.1 hj).1 _ (mem_product.1 hj).2 h)
end Prob

variable {F ι R : Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype R]
section Elim
variable {A G : Type} [AddCommGroup A] [Module F A] [Finite A] [AddCommGroup G] [Module F G]
  [Fintype G]

lemma Pr_kill (V : Submodule F A) {ρ : ℕ} (h : ρ ≤ finrank F V) :
    Pr (fun γ : A →ₗ[F] G => ∀ a ∈ V, γ a = 0) ≤ 1 / (Fintype.card G : ℚ) ^ ρ := by
  classical
  have : Module.Finite F V := Module.Finite.of_finite
  let r : (A →ₗ[F] G) →+ (V →ₗ[F] G) := (LinearMap.lcomp F G V.subtype).toAddMonoidHom
  have hr : Function.Surjective r := fun f => LinearMap.exists_extend f
  have c1 : Nat.card (V →ₗ[F] G) = Fintype.card G ^ finrank F V := by
    rw [← Nat.card_congr ((finBasis F V).constr F (M' := G)).toEquiv]; simp
  have c2 := AddSubgroup.card_mul_index r.ker
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hr, AddSubgroup.card_top, c1] at c2
  have c3 : Nat.card r.ker = (univ.filter fun γ : A →ₗ[F] G => ∀ a ∈ V, γ a = 0).card := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun γ => ?_)
    simp [r, LinearMap.ext_iff]
  have hG : 0 < Fintype.card G := Fintype.card_pos
  unfold Pr
  rw [div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by positivity), one_mul]
  norm_cast
  rw [← Nat.card_eq_fintype_card (α := A →ₗ[F] G), ← c2, c3]
  exact Nat.mul_le_mul (by convert le_rfl) (Nat.pow_le_pow_right hG h)

lemma I_mono' (x : ι → F) (κ : ℕ) (W : ι → A) {S E : Finset ι} (h : S ⊆ E) :
    I x κ W S ≤ I x κ W E :=
  Submodule.map_mono fun _ hl => ⟨fun s hs => hl.1 s fun e => hs (h e), hl.2⟩

lemma chk_kill {κ : ℕ} {x : ι → F} {W : ι → A} {γ : A →ₗ[F] G} {z : Fin κ → G} {E : Finset ι}
    (h : ∀ s ∈ E, Chk x W γ z s) : ∀ a ∈ I x κ W E, γ a = 0 := by
  rintro _ ⟨l, hl, rfl⟩
  rw [Fintype.linearCombination_apply, map_sum]
  have : ∀ s, γ (l s • W s) = ∑ t : Fin κ, (l s * x s ^ (t : ℕ)) • z t := fun s => by
    by_cases hs : s ∈ E
    · rw [map_smul, ← h s hs, smul_sum]; simp [smul_smul]
    · simp [hl.1 s hs]
  simp only [this]
  rw [sum_comm]
  exact sum_eq_zero fun t _ => by rw [← sum_smul, hl.2 t t.2, zero_smul]
end Elim

lemma nrm_le' {κ N : ℕ} {π : PG F R} :
    nrm κ π ≤ N ↔ π.1.natDegree ≤ N ∧ ∀ i, (π.2 i).natDegree ≤ κ + N := by
  simp only [nrm, max_le_iff, Finset.sup_le_iff, mem_univ, true_imp_iff]
  exact and_congr_right fun _ => forall_congr' fun i => by omega

lemma cross_deg {κ N : ℕ} {π π' : PG F R} (h : nrm κ π ≤ N) (h' : nrm κ π' ≤ N) (i : R) :
    (cross π π' i).natDegree ≤ κ + 2 * N := by
  obtain ⟨a, b⟩ := nrm_le'.1 h
  obtain ⟨c, d⟩ := nrm_le'.1 h'
  have := b i; have := d i
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_) <;>
    exact natDegree_mul_le.trans (by omega)

lemma cross_swap (π π' : PG F R) (i : R) : cross π' π i = - cross π π' i := by simp [cross]

lemma red_dvd {π π' : PG F R} (h : Red π) (e : cross π π' = 0) : π.1 ∣ π'.1 := by
  obtain ⟨-, a, b, h⟩ := h
  have e' : ∀ i, π.2 i * π'.1 = π'.2 i * π.1 := fun i => sub_eq_zero.1 (congrFun e i)
  have : π'.1 = (a * π.1 + ∑ i, b i * π.2 i) * π'.1 := by rw [h, one_mul]
  rw [this, add_mul, sum_mul]
  refine dvd_add ⟨a * π'.1, by ring⟩ (dvd_sum fun i _ => ⟨b i * π'.2 i, ?_⟩)
  rw [mul_assoc, e']; ring

lemma red_eq {π π' : PG F R} (h : Red π) (h' : Red π') (e : cross π π' = 0) : π = π' := by
  have e1 : π.1 = π'.1 := eq_of_monic_of_associated h.1 h'.1 (associated_of_dvd_dvd (red_dvd h e)
    (red_dvd h' (funext fun i => by rw [cross_swap, e]; simp)))
  refine Prod.ext e1 (funext fun i => ?_)
  have := sub_eq_zero.1 (congrFun e i)
  rw [e1] at this
  exact mul_right_cancel₀ h'.1.ne_zero this

lemma fit_col {B : Type} [CommRing B] [Algebra F B] {θ y : B} {ψ : R → B} {π π' : PG F R}
    (h : Fit θ ψ y π) (h' : Fit θ ψ y π') : ∑ i, ψ i * aeval θ (cross π π' i) = 0 := by
  unfold Fit at h h'
  simp only [cross, map_sub, map_mul, mul_sub, ← mul_assoc, sum_sub_distrib, ← sum_mul, h, h']
  ring

lemma mem_Ag' {x : ι → F} {v : ι → R → F} {π : PG F R} {s : ι} :
    s ∈ Ag x v π ↔ ∀ i, π.1.eval (x s) * v s i = (π.2 i).eval (x s) := by simp [Ag]

lemma g_det {x : ι → F} {v : ι → R → F} {κ N : ℕ} {π π' : PG F R} {S : Finset ι} (hS : Tr x S)
    (hc : κ + N < S.card) (h : nrm κ π ≤ N) (h' : nrm κ π' ≤ N) (a : S ⊆ Ag x v π)
    (a' : S ⊆ Ag x v π') (e : π.1 = π'.1) : π = π' := by
  classical
  refine Prod.ext e (funext fun i => sub_eq_zero.1 ?_)
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (S.image x) (fun y hy => ?_) ?_
  · obtain ⟨s, hs, rfl⟩ := mem_image.1 hy
    rw [eval_sub, ← mem_Ag'.1 (a hs), ← mem_Ag'.1 (a' hs), e, sub_self]
  · rw [card_image_of_injOn hS]
    exact lt_of_le_of_lt ((natDegree_sub_le _ _).trans
      (max_le ((nrm_le'.1 h).2 i) ((nrm_le'.1 h').2 i))) hc

variable [Fintype F]
lemma poly_card {β : Type*} (P : Finset β) (f : β → F[X]) (hf : Set.InjOn f P) (m : ℕ)
    (h : ∀ p ∈ P, (f p).degree < m) : P.card ≤ Fintype.card F ^ m := by
  classical
  refine (card_le_card_of_injOn (t := (univ : Finset (Fin m → F))) (fun p i => (f p).coeff i)
    (by simp) fun p hp p' hp' e => hf hp hp' ?_).trans (by simp)
  ext n
  by_cases hn : n < m
  · exact congrFun e ⟨n, hn⟩
  · have : (m : WithBot ℕ) ≤ n := by exact_mod_cast not_lt.1 hn
    rw [coeff_eq_zero_of_degree_lt ((h p hp).trans_le this),
      coeff_eq_zero_of_degree_lt ((h p' hp').trans_le this)]

lemma fin_deg (N : ℕ) : {p : F[X] | p.natDegree ≤ N}.Finite := by
  refine Set.Finite.of_injOn (f := fun p (i : Fin (N+1)) => p.coeff i) (Set.mapsTo_univ _ _)
    (fun p hp p' hp' e => ?_) Set.finite_univ
  ext n
  by_cases hn : n < N + 1
  · exact congrFun e ⟨n, hn⟩
  · have h1 : p.natDegree ≤ N := hp
    have h2 : p'.natDegree ≤ N := hp'
    rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

lemma fin_nrm (κ N : ℕ) : {π : PG F R | nrm κ π ≤ N}.Finite :=
  ((fin_deg N).prod (Set.Finite.pi' fun _ : R => fin_deg (F := F) (κ + N))).subset
    fun _ h => nrm_le'.1 h

lemma fam_fin (x : ι → F) (v : ι → R → F) (κ : ℕ) (S0 : Finset ι) (s : ι) :
    (Fam x v κ S0 s).Finite := (fin_nrm κ S0.card).subset fun π h => by
  have := h.2.2.1
  show nrm κ π ≤ _
  omega

lemma fam_card (x : ι → F) (v : ι → R → F) {κ ρ : ℕ} {S0 : Finset ι} (hS : S0.card = κ + ρ) (s : ι) :
    (fam_fin x v κ S0 s).toFinset.card ≤ Fintype.card F ^ ρ := by
  refine poly_card _ (fun π => π.1 /ₘ (X - C (x s))) (fun π h π' h' e => ?_) ρ fun π h => ?_
  · simp only [Set.Finite.coe_toFinset] at h h'
    obtain ⟨a1, a2, a3, a4, a5⟩ := h
    obtain ⟨-, -, b3, b4, b5⟩ := h'
    refine g_det (κ := κ) (N := ρ) a2 (by rw [card_insert_of_notMem a1]; omega) (by omega) (by omega)
      a4 b4 ?_
    have e' : π.1 /ₘ (X - C (x s)) = π'.1 /ₘ (X - C (x s)) := e
    rw [← modByMonic_add_div π.1 (X - C (x s)), ← modByMonic_add_div π'.1 (X - C (x s)),
      modByMonic_X_sub_C_eq_C_eval, modByMonic_X_sub_C_eq_C_eval, a5, b5, e']
  · simp only [Set.Finite.mem_toFinset] at h
    obtain ⟨-, -, a3, -, a5⟩ := h
    have h0 : π.1 ≠ 0 := by intro h; simp [h] at a5
    refine (degree_divByMonic_lt _ _ h0 (by simp)).trans_le ?_
    exact degree_le_of_natDegree_le (nrm_le'.1 (show nrm κ π ≤ ρ by omega)).1

lemma monic_card (P : Finset F[X]) (σ : ℕ) (h : ∀ p ∈ P, p.Monic ∧ p.natDegree ≤ σ) :
    P.card ≤ ∑ d ∈ range (σ + 1), Fintype.card F ^ d := by
  rw [card_eq_sum_card_fiberwise (f := natDegree) (t := range (σ + 1))
    (fun p hp => by simpa [Nat.lt_succ_iff] using (h p hp).2)]
  refine sum_le_sum fun d _ => poly_card _ (fun p => p - X ^ d) (fun _ _ _ _ e => by simpa using e) d
    fun p hp => ?_
  obtain ⟨h1, rfl⟩ := mem_filter.1 hp
  have m := (h p h1).1
  rw [← degree_eq_natDegree m.ne_zero]
  exact degree_sub_lt_left (by simp [degree_eq_natDegree m.ne_zero]) m.ne_zero (by simp [m.leadingCoeff])

open Classical in
/-- u_π = (a - α(π))⁺, α = number of distinct x among the agreement points -/
noncomputable def uu (x : ι → F) (v : ι → R → F) (a : ℕ) (π : PG F R) : ℕ :=
  a - ((Ag x v π).image x).card

/-- N(σ,u) -/
def Nc (q n κ a σ u : ℕ) : ℚ :=
  ((∑ d ∈ range (σ + 1), q ^ d : ℕ) : ℚ) * n.choose (κ + 1 + σ) / (a - u).choose (κ + 1 + σ)

lemma class_card (x : ι → F) (v : ι → R → F) {κ a σ u : ℕ} (ha : κ + 1 + σ + u ≤ a)
    (P : Finset (PG F R)) (h : ∀ π ∈ P, π.1.Monic ∧ nrm κ π ≤ σ ∧ uu x v a π ≤ u) :
    (P.card : ℚ) ≤ Nc (Fintype.card F) (Fintype.card ι) κ a σ u := by
  classical
  have H : ∀ π : PG F R, ∃ T ⊆ Ag x v π, Tr x T ∧ T.card = ((Ag x v π).image x).card := fun π => by
    obtain ⟨T, h1, h2, h3⟩ := exists_subset_injOn_image_eq_of_surjOn (f := x) (Ag x v π : Set ι)
      ((Ag x v π).image x) (by simpa using Set.surjOn_image _ _)
    exact ⟨T, by exact_mod_cast h1, h2, by rw [← h3, card_image_of_injOn h2]⟩
  choose T t1 t2 t3 using H
  have k := card_le_card_of_injOn (s := P.sigma fun π => powersetCard (κ + 1 + σ) (T π))
    (t := (P.image Prod.fst) ×ˢ powersetCard (κ + 1 + σ) (univ : Finset ι)) (fun j => (j.1.1, j.2))
    (fun j hj => by
      obtain ⟨a, b⟩ := mem_sigma.1 hj
      exact mem_coe.2 (mem_product.2 ⟨mem_image_of_mem _ a,
        mem_powersetCard.2 ⟨subset_univ _, (mem_powersetCard.1 b).2⟩⟩))
    (by
      rintro ⟨π, S⟩ hj ⟨π', S'⟩ hj' e
      obtain ⟨a, b⟩ := mem_sigma.1 hj
      obtain ⟨a', b'⟩ := mem_sigma.1 hj'
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      dsimp only at *
      subst e2
      rw [mem_powersetCard] at b b'
      obtain rfl := g_det (κ := κ) (N := σ) (Set.InjOn.mono (coe_subset.2 b.1) (t2 π)) (by omega)
        (h π a).2.1 (h π' a').2.1 (b.1.trans (t1 _)) (b'.1.trans (t1 _)) e1
      rfl)
  rw [card_sigma, card_product, card_powersetCard, card_univ] at k
  have m := monic_card (P.image Prod.fst) σ fun p hp => by
    obtain ⟨π, a, rfl⟩ := mem_image.1 hp
    exact ⟨(h π a).1, (nrm_le'.1 (h π a).2.1).1⟩
  have l := card_nsmul_le_sum P (fun π => (powersetCard (κ + 1 + σ) (T π)).card)
    ((a - u).choose (κ + 1 + σ)) fun π hπ => by
      rw [card_powersetCard, t3]
      refine Nat.choose_le_choose _ ?_
      have := (h π hπ).2.2
      unfold uu at this
      omega
  unfold Nc
  rw [le_div_iff₀ (by exact_mod_cast Nat.choose_pos (by omega))]
  exact_mod_cast (l.trans k).trans (Nat.mul_le_mul_right _ m)

lemma red_det {x : ι → F} {v : ι → R → F} {κ N : ℕ} {π π' : PG F R} {S : Finset ι} (hS : Tr x S)
    (hc : κ + 2 * N < S.card) (h : nrm κ π ≤ N) (h' : nrm κ π' ≤ N) (a : S ⊆ Ag x v π)
    (a' : S ⊆ Ag x v π') (r : Red π) (r' : Red π') : π = π' := by
  classical
  refine red_eq r r' (funext fun i => ?_)
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (S.image x) (fun y hy => ?_) ?_
  · obtain ⟨s, hs, rfl⟩ := mem_image.1 hy
    simp only [cross, eval_sub, eval_mul, ← mem_Ag'.1 (a hs) i, ← mem_Ag'.1 (a' hs) i]; ring
  · rw [card_image_of_injOn hS]
    exact (cross_deg h h' i).trans_lt hc

lemma class_card_bound (x : ι → F) (v : ι → R → F) {κ a σ u : ℕ} (ha : κ + 1 + 2 * σ + u ≤ a)
    (P : Finset (PG F R)) (h : ∀ π ∈ P, Red π ∧ nrm κ π ≤ σ ∧ uu x v a π ≤ u) :
    (P.card : ℚ) ≤ ((Fintype.card ι).choose (κ + 1 + 2 * σ) : ℚ) / (a - u).choose (κ + 1 + 2 * σ) := by
  classical
  have H : ∀ π : PG F R, ∃ T ⊆ Ag x v π, Tr x T ∧ T.card = ((Ag x v π).image x).card := fun π => by
    obtain ⟨T, h1, h2, h3⟩ := exists_subset_injOn_image_eq_of_surjOn (f := x) (Ag x v π : Set ι)
      ((Ag x v π).image x) (by simpa using Set.surjOn_image _ _)
    exact ⟨T, by exact_mod_cast h1, h2, by rw [← h3, card_image_of_injOn h2]⟩
  choose T t1 t2 t3 using H
  have k := card_le_card_of_injOn (s := P.sigma fun π => powersetCard (κ + 1 + 2 * σ) (T π))
    (t := powersetCard (κ + 1 + 2 * σ) (univ : Finset ι)) (fun j => j.2)
    (fun j hj => by
      obtain ⟨a, b⟩ := mem_sigma.1 hj
      exact mem_coe.2 (mem_powersetCard.2 ⟨subset_univ _, (mem_powersetCard.1 b).2⟩))
    (by
      rintro ⟨π, S⟩ hj ⟨π', S'⟩ hj' e
      obtain ⟨a, b⟩ := mem_sigma.1 hj
      obtain ⟨a', b'⟩ := mem_sigma.1 hj'
      dsimp only at *
      subst e
      rw [mem_powersetCard] at b b'
      obtain rfl := red_det (κ := κ) (N := σ) (Set.InjOn.mono (coe_subset.2 b.1) (t2 π)) (by omega)
        (h π a).2.1 (h π' a').2.1 (b.1.trans (t1 _)) (b'.1.trans (t1 _)) (h π a).1 (h π' a').1
      rfl)
  rw [card_sigma, card_powersetCard, card_univ] at k
  have l := card_nsmul_le_sum P (fun π => (powersetCard (κ + 1 + 2 * σ) (T π)).card)
    ((a - u).choose (κ + 1 + 2 * σ)) fun π hπ => by
      rw [card_powersetCard, t3]
      refine Nat.choose_le_choose _ ?_
      have := (h π hπ).2.2
      unfold uu at this
      omega
  rw [le_div_iff₀ (by exact_mod_cast Nat.choose_pos (by omega))]
  exact_mod_cast l.trans k

/-- the better of the two counts -/
def Nm (q n κ a σ u : ℕ) : ℚ :=
  if κ + 1 + 2 * σ + u ≤ a then
    min (Nc q n κ a σ u) ((n.choose (κ + 1 + 2 * σ) : ℚ) / (a - u).choose (κ + 1 + 2 * σ))
  else Nc q n κ a σ u

lemma Nm_le (q n κ a σ u : ℕ) : Nm q n κ a σ u ≤ Nc q n κ a σ u := by
  unfold Nm; split_ifs; exacts [min_le_left _ _, le_rfl]

lemma class_cardm (x : ι → F) (v : ι → R → F) {κ a σ u : ℕ} (ha : κ + 1 + σ + u ≤ a)
    (P : Finset (PG F R)) (h : ∀ π ∈ P, Red π ∧ nrm κ π ≤ σ ∧ uu x v a π ≤ u) :
    (P.card : ℚ) ≤ Nm (Fintype.card F) (Fintype.card ι) κ a σ u := by
  have := class_card x v ha P fun π e => ⟨(h π e).1.1, (h π e).2⟩
  unfold Nm; split_ifs with c; exacts [le_min this (class_card_bound x v c P h), this]
end PinProtocolCounts
