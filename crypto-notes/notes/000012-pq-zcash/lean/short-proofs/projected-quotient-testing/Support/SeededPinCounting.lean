import Support.SeededPinDefs

/-! Counting lemmas for the seeded deep pin. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
variable {F ι R : Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype R]

section Bases
variable {A : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A] {x : ι → F} {κ ρ : ℕ}
  (W : ι → A)
open Classical in
lemma bases_aux : ∀ (N : ℕ) (C E : Finset ι), (E \ C).card = N → Tr x E → C ⊆ E → C.card ≤ κ →
    κ + ρ ≤ E.card → ρ ≤ finrank F (I x κ W E) →
    (E.card - C.card - ρ).choose (κ - C.card) ≤
      ((powersetCard (κ + ρ) E).filter fun T => C ⊆ T ∧ ρ ≤ finrank F (I x κ W T)).card := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro C E hN hE hC hc ha hr
  obtain ⟨S, s1, s2, s3⟩ := exists_subsuperset_card_eq (n := κ) hC hc (by omega)
  obtain ⟨T0, t1, t2, t3, t4⟩ := greedy (W := W) hE s2 s3 ρ hr
  have one : 1 ≤ ((powersetCard (κ + ρ) E).filter
      fun T => C ⊆ T ∧ ρ ≤ finrank F (I x κ W T)).card :=
    card_pos.2 ⟨T0, mem_filter.2 ⟨mem_powersetCard.2 ⟨t1, t3⟩, s1.trans t2, t4⟩⟩
  by_cases h1 : C.card = κ
  · rw [h1, Nat.sub_self, Nat.choose_zero_right]; exact one
  by_cases h2 : E.card = κ + ρ
  · rw [show E.card - C.card - ρ = κ - C.card by omega, Nat.choose_self]; exact one
  obtain ⟨e, he, he'⟩ := exists_mem_notMem_of_card_lt_card (s := T0) (t := E) (by omega)
  have eC : e ∉ C := fun h => he' (t2 (s1 h))
  have hcE := card_le_card hC
  rw [card_sdiff_of_subset hC] at hN
  have ce := card_erase_of_mem he
  have ci := card_insert_of_notMem eC
  have sub : T0 ⊆ E.erase e := subset_erase.2 ⟨t1, he'⟩
  have a := ih (N - 1) (by omega) C (E.erase e)
    (by rw [card_sdiff_of_subset (subset_erase.2 ⟨hC, eC⟩)]; omega) (hE.mono (erase_subset _ _))
    (subset_erase.2 ⟨hC, eC⟩) hc (by omega) (t4.trans (Submodule.finrank_mono (I_mono sub)))
  have b := ih (N - 1) (by omega) (insert e C) E
    (by rw [card_sdiff_of_subset (insert_subset he hC)]; omega) hE (insert_subset he hC)
    (by omega) ha hr
  rw [show E.card - C.card - ρ = (E.card - (insert e C).card - ρ) + 1 by omega,
    show κ - C.card = (κ - (insert e C).card) + 1 by omega, Nat.choose_succ_succ']
  rw [show (E.erase e).card - C.card - ρ = E.card - (insert e C).card - ρ by omega,
    show κ - C.card = (κ - (insert e C).card) + 1 by omega] at a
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

open Classical in
/-- A transversal E of rank ≥ ρ has at least C(|E|-ρ, κ) subsets of size κ+ρ and rank ≥ ρ. -/
theorem bases_count {E : Finset ι} (hE : Tr x E) (ha : κ + ρ ≤ E.card)
    (hr : ρ ≤ finrank F (I x κ W E)) : (E.card - ρ).choose κ ≤
      ((powersetCard (κ + ρ) E).filter fun T => ρ ≤ finrank F (I x κ W T)).card := by
  simpa using bases_aux W _ ∅ E rfl hE (empty_subset _) (by simp) ha hr
end Bases

theorem pair_union_pairs {Ω β : Type*} [Fintype Ω] (H : Finset β) (ev : β → β → Ω → Prop)
    (hs : ∀ a b ω, ev a b ω → ev b a ω) {c : ℚ}
    (hb : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → Pr (ev a b) ≤ c) :
    Pr (fun ω => ∃ a ∈ H, ∃ b ∈ H, a ≠ b ∧ ev a b ω) ≤ (H.card.choose 2 : ℚ) * c := by
  classical
  refine (union (powersetCard 2 H) (fun T ω => ∃ a b, T = {a, b} ∧ ev a b ω) (fun _ => c) ?_ _ ?_).trans
    (by simp)
  · intro T hT
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 hT
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h2
    refine le_trans (Pr_mono ?_) (hb a (h1 (by simp)) b (h1 (by simp)) hab)
    rintro ω ⟨a', b', e, h⟩
    have ha : a ∈ ({a', b'} : Finset β) := e ▸ (by simp)
    have hb : b ∈ ({a', b'} : Finset β) := e ▸ (by simp)
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [absurd rfl hab, h, hs _ _ _ h, absurd rfl hab]
  · rintro ω ⟨a, ha, b, hb, hab, e⟩
    exact ⟨{a, b}, mem_powersetCard.2 ⟨by simp [insert_subset_iff, ha, hb], card_pair hab⟩, a, b, rfl, e⟩

section
variable (x : ι → F) (v : ι → R → F) (κ : ℕ) (T : Finset ι)
/-- pairs of norm < j fitting T -/
def Vs (j : ℕ) : Submodule F (PG F R) where
  carrier := {π | (∀ n, j ≤ n → π.1.coeff n = 0) ∧ (∀ i n, κ + j ≤ n → (π.2 i).coeff n = 0) ∧
    ∀ s ∈ T, ∀ i, π.1.eval (x s) * v s i = (π.2 i).eval (x s)}
  zero_mem' := by simp
  add_mem' := fun ha hb => ⟨fun n h => by simp [ha.1 n h, hb.1 n h],
    fun i n h => by simp [ha.2.1 i n h, hb.2.1 i n h],
    fun s h i => by simp [add_mul, ha.2.2 s h i, hb.2.2 s h i]⟩
  smul_mem' := fun c a ha => ⟨fun n h => by simp [ha.1 n h], fun i n h => by simp [ha.2.1 i n h],
    fun s h i => by simp [mul_assoc, ha.2.2 s h i]⟩

def lead (j : ℕ) : PG F R →ₗ[F] F × (R → F) where
  toFun π := (π.1.coeff j, fun i => (π.2 i).coeff (κ + j))
  map_add' a b := by ext <;> simp
  map_smul' c a := by ext <;> simp

noncomputable def sh (k : ℕ) (π : PG F R) : PG F R := (X ^ k * π.1, fun i => X ^ k * π.2 i)

variable {x v κ T}
lemma Vs_mono {i j : ℕ} (h : i ≤ j) : Vs x v κ T i ≤ Vs x v κ T j := fun _ a =>
  ⟨fun n e => a.1 n (by omega), fun r n e => a.2.1 r n (by omega), a.2.2⟩

lemma lead_zero {j : ℕ} {π : PG F R} (h : π ∈ Vs x v κ T (j + 1)) :
    lead κ j π = 0 ↔ π ∈ Vs x v κ T j := by
  constructor
  · intro e
    have e1 : π.1.coeff j = 0 := congrArg Prod.fst e
    have e2 : ∀ i, (π.2 i).coeff (κ + j) = 0 := congrFun (congrArg Prod.snd e)
    refine ⟨fun n hn => ?_, fun i n hn => ?_, h.2.2⟩
    · rcases hn.eq_or_lt with rfl | hn; exacts [e1, h.1 n hn]
    · rcases hn.eq_or_lt with rfl | hn; exacts [e2 i, h.2.1 i n hn]
  · exact fun e => Prod.ext (e.1 j le_rfl) (funext fun i => e.2.1 i _ le_rfl)

lemma sh_mem {j l : ℕ} {π : PG F R} (h : π ∈ Vs x v κ T j) (hl : j ≤ l) :
    sh (l - j) π ∈ Vs x v κ T l := by
  refine ⟨fun n hn => ?_, fun i n hn => ?_, fun s hs i => ?_⟩
  · simp only [sh]; rw [coeff_X_pow_mul', h.1 _ (by omega), ite_self]
  · simp only [sh]; rw [coeff_X_pow_mul', h.2.1 _ _ (by omega), ite_self]
  · simp only [sh, eval_mul, mul_assoc, h.2.2 s hs i]

lemma lead_sh {j l : ℕ} (π : PG F R) (hl : j ≤ l) : lead κ l (sh (l + 1 - (j + 1)) π) = lead κ j π := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [show j + k + 1 - (j + 1) = k by omega]
  refine Prod.ext (coeff_X_pow_mul _ _ _) (funext fun i => ?_)
  show (X ^ k * π.2 i).coeff (κ + (j + k)) = _
  rw [← add_assoc]; exact coeff_X_pow_mul _ _ _

lemma Vs_det (hT : Tr x T) {j : ℕ} (hc : κ + j ≤ T.card) {π : PG F R} (h : π ∈ Vs x v κ T j)
    (e : π.1 = 0) : π = 0 := by
  refine Prod.ext e (funext fun i => ?_)
  refine eq_zero_of_degree_lt_of_eval_index_eq_zero T hT ?_ fun s hs => ?_
  · exact (degree_lt_iff_coeff_zero _ _).2 fun n hn => h.2.1 i n (by omega)
  · rw [← h.2.2 s hs i, e]; simp

lemma rank_one (hT : Tr x T) (hc : κ ≤ T.card) {l : ℕ}
    (H : ∀ a ∈ Vs x v κ T (l + 1), ∀ b ∈ Vs x v κ T (l + 1), lead κ l b ≠ 0 →
      ∃ c : F, lead κ l a = c • lead κ l b) :
    ∀ N i j, i + j ≤ N → i ≤ l + 1 → j ≤ l + 1 → ∀ a ∈ Vs x v κ T i, ∀ b ∈ Vs x v κ T j,
      cross a b = 0 := by
  have z : ∀ a b, b ∈ Vs x v κ T 0 → cross a b = 0 := fun a b hb => by
    rw [Vs_det hT (j := 0) hc hb (Polynomial.ext fun n => hb.1 n n.zero_le)]
    funext i; simp [cross]
  intro N
  induction N with
  | zero => intro i j h _ _ a _ b hb; obtain rfl : j = 0 := by omega
            exact z a b hb
  | succ N ih =>
    have key : ∀ i j, j ≤ i → i + j ≤ N + 1 → i ≤ l + 1 → ∀ a ∈ Vs x v κ T i, ∀ b ∈ Vs x v κ T j,
        cross a b = 0 := by
      intro i j hji h hi a ha b hb
      rcases j with _ | j
      · exact z a b hb
      rcases i with _ | i
      · omega
      by_cases e : lead κ j b = 0
      · exact ih (i + 1) j (by omega) hi (by omega) a ha b ((lead_zero hb).1 e)
      obtain ⟨c, hc⟩ := H _ (sh_mem ha hi) _ (sh_mem hb (hji.trans hi))
        (by rwa [lead_sh b (by omega)])
      rw [lead_sh a (by omega), lead_sh b (by omega)] at hc
      have m := (lead_zero (sub_mem ha (Submodule.smul_mem _ c (sh_mem hb hji)))).1
        (by rw [map_sub, map_smul, lead_sh b (by omega), hc, sub_self])
      rw [← ih i (j + 1) (by omega) (by omega) (by omega) _ m b hb]
      funext r
      simp only [cross, sh, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, Pi.sub_apply,
        Pi.smul_apply, smul_eq_C_mul]
      ring
    intro i j h hi hj a ha b hb
    rcases le_total j i with e | e
    · exact key i j e h hi a ha b hb
    · funext r; rw [cross_swap, key j i e (by omega) hj b hb a ha]; simp

lemma Vs_top (hT : Tr x T) {m : ℕ} (hc : κ + m ≤ T.card) :
    FiniteDimensional F (Vs x v κ T m) ∧ finrank F (Vs x v κ T m) ≤ m := by
  let f : Vs x v κ T m →ₗ[F] (Fin m → F) :=
    LinearMap.pi fun i => lcoeff F i ∘ₗ LinearMap.fst F _ _ ∘ₗ (Vs x v κ T m).subtype
  have : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro π h
    refine Subtype.ext (Vs_det hT hc π.2 (Polynomial.ext fun n => ?_))
    by_cases hn : n < m
    · exact congrFun h ⟨n, hn⟩
    · exact π.2.1 n (by omega)
  exact ⟨FiniteDimensional.of_injective f this, by
    simpa using LinearMap.finrank_le_finrank_of_injective this⟩

lemma Vs_step (hT : Tr x T) {l j : ℕ} (hc : κ + (l + 1) ≤ T.card) (hj : j ≤ l + 1) {a b : PG F R}
    (ha : a ∈ Vs x v κ T j) (hb : b ∈ Vs x v κ T j) (h : cross a b ≠ 0) :
    finrank F (Vs x v κ T l) + 2 ≤ finrank F (Vs x v κ T (l + 1)) := by
  have := (Vs_top (v := v) hT hc).1
  let f := lead κ l ∘ₗ (Vs x v κ T (l + 1)).subtype
  have e := LinearMap.finrank_range_add_finrank_ker f
  have k : LinearMap.ker f = (Vs x v κ T l).comap (Vs x v κ T (l + 1)).subtype :=
    Submodule.ext fun π => lead_zero π.2
  rw [k, (Submodule.comapSubtypeEquivOfLe (Vs_mono l.le_succ)).finrank_eq] at e
  by_contra hn
  obtain ⟨w, hw⟩ := finrank_le_one_iff.1 (show finrank F (LinearMap.range f) ≤ 1 by omega)
  refine h (rank_one hT (by omega) (l := l) (fun a ha b hb e0 => ?_) _ j j le_rfl hj hj a ha b hb)
  obtain ⟨c, hc⟩ := hw ⟨_, ⟨a, ha⟩, rfl⟩
  obtain ⟨d, hd⟩ := hw ⟨_, ⟨b, hb⟩, rfl⟩
  have hc' : c • w.1 = lead κ l a := congrArg Subtype.val hc
  have hd' : d • w.1 = lead κ l b := congrArg Subtype.val hd
  have d0 : d ≠ 0 := by rintro rfl; exact e0 (by rw [← hd', zero_smul])
  exact ⟨c / d, by rw [← hc', ← hd', smul_smul, div_mul_cancel₀ _ d0]⟩

/-- the dimension bound -/
theorem Vs_dim (hT : Tr x T) {m j : ℕ} (hc : κ + m ≤ T.card) (hj : j ≤ m) {a b : PG F R}
    (ha : a ∈ Vs x v κ T j) (hb : b ∈ Vs x v κ T j) (h : cross a b ≠ 0) :
    finrank F (Vs x v κ T j) + m ≤ 2 * j := by
  have : ∀ k, j + k ≤ m → finrank F (Vs x v κ T j) + 2 * k ≤ finrank F (Vs x v κ T (j + k)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro e
      have := Vs_step hT (l := j + k) (by omega) (by omega) ha hb h
      have := ih (by omega)
      rw [← add_assoc]; omega
  have h1 := this (m - j) (by omega)
  rw [show j + (m - j) = m by omega] at h1
  have := (Vs_top (v := v) hT hc).2
  omega

variable [Fintype F]
lemma fit_card (hT : Tr x T) {m σ : ℕ} (hc : κ + m ≤ T.card) (h1 : σ < m) (h2 : m ≤ 2 * σ + 1)
    (P : Finset (PG F R)) (h : ∀ π ∈ P, Red π ∧ nrm κ π ≤ σ ∧ T ⊆ Ag x v π) :
    (Fintype.card F - 1) * P.card + 1 ≤ Fintype.card F ^ (2 * σ + 2 - m) := by
  classical
  have q1 := Fintype.one_lt_card (α := F)
  by_cases hP : P.card ≤ 1
  · have := Nat.le_self_pow (n := 2 * σ + 2 - m) (by omega) (Fintype.card F)
    have := Nat.mul_le_mul_left (Fintype.card F - 1) hP
    omega
  have mem : ∀ π ∈ P, π ∈ Vs x v κ T (σ + 1) := fun π hπ => by
    obtain ⟨-, a, b⟩ := h π hπ
    obtain ⟨a1, a2⟩ := nrm_le'.1 a
    exact ⟨fun n hn => coeff_eq_zero_of_natDegree_lt (by omega),
      fun i n hn => coeff_eq_zero_of_natDegree_lt (by have := a2 i; omega),
      fun s hs => mem_Ag'.1 (b hs)⟩
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (not_le.1 hP)
  have d := Vs_dim (j := σ + 1) hT hc h1 (mem a ha) (mem b hb) fun e => hab (red_eq (h a ha).1 (h b hb).1 e)
  have := (Vs_top (v := v) (κ := κ) (m := σ + 1) hT (by omega)).1
  have : Finite (Vs x v κ T (σ + 1)) := Module.finite_of_finite F
  have := Fintype.ofFinite (Vs x v κ T (σ + 1))
  have k := card_le_card_of_injOn (s := ((univ : Finset F).erase 0) ×ˢ P)
    (t := ((univ : Finset (Vs x v κ T (σ + 1))).image Subtype.val).erase 0) (fun j => j.1 • j.2)
    (fun j hj => by
      obtain ⟨c1, c2⟩ := mem_product.1 hj
      refine mem_coe.2 (mem_erase.2 ⟨smul_ne_zero (mem_erase.1 c1).1 fun e => ?_,
        mem_image.2 ⟨⟨_, Submodule.smul_mem _ _ (mem _ c2)⟩, mem_univ _, rfl⟩⟩)
      exact (h _ c2).1.1.ne_zero (by rw [e]; rfl))
    (by
      rintro ⟨c, π⟩ hj ⟨c', π'⟩ hj' e
      obtain ⟨c1, c2⟩ := mem_product.1 hj
      obtain ⟨-, c2'⟩ := mem_product.1 hj'
      dsimp only at *
      have e1 := congrArg (fun π : PG F R => π.1.leadingCoeff) e
      simp only [Prod.smul_fst, smul_eq_C_mul, leadingCoeff_mul, leadingCoeff_C,
        (h _ c2).1.1.leadingCoeff, (h _ c2').1.1.leadingCoeff, mul_one] at e1
      subst e1
      rw [smul_right_injective _ (mem_erase.1 c1).1 e])
  rw [card_product, card_erase_of_mem (mem_univ _), card_erase_of_mem (a := (0 : PG F R))
    (by exact mem_image.2 ⟨0, mem_univ _, rfl⟩), card_image_of_injective _ Subtype.val_injective, card_univ,
    card_univ, Module.card_eq_pow_finrank (K := F) (V := Vs x v κ T (σ + 1))] at k
  have p1 := Nat.pow_le_pow_right q1.le (show finrank F (Vs x v κ T (σ + 1)) ≤ 2 * σ + 2 - m by omega)
  have p2 := pow_pos (show 0 < Fintype.card F by omega) (finrank F (Vs x v κ T (σ + 1)))
  omega
end

variable [Fintype F]
/-- **The class count.** -/
theorem class_card3 (x : ι → F) (v : ι → R → F) {κ a σ u m : ℕ} (h1 : σ < m) (h2 : m ≤ 2 * σ + 1)
    (ha : κ + m + u ≤ a) (P : Finset (PG F R))
    (h : ∀ π ∈ P, Red π ∧ nrm κ π ≤ σ ∧ uu x v a π ≤ u) :
    (P.card : ℚ) ≤ LaFitted (Fintype.card F) (Fintype.card ι) κ a σ u m := by
  classical
  have H : ∀ π : PG F R, ∃ T ⊆ Ag x v π, Tr x T ∧ T.card = ((Ag x v π).image x).card := fun π => by
    obtain ⟨T, h1, h2, h3⟩ := exists_subset_injOn_image_eq_of_surjOn (f := x) (Ag x v π : Set ι)
      ((Ag x v π).image x) (by simpa using Set.surjOn_image _ _)
    exact ⟨T, by exact_mod_cast h1, h2, by rw [← h3, card_image_of_injOn h2]⟩
  choose T t1 t2 t3 using H
  have q1 : (1 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have k := card_nsmul_le_card_nsmul (s := P) (t := powersetCard (κ + m) (univ : Finset ι))
    (fun π S => S ⊆ T π) (m := (((a - u).choose (κ + m) : ℕ) : ℚ))
    (n := ((Fintype.card F : ℚ) ^ (2 * σ + 2 - m) - 1) / (Fintype.card F - 1))
    (fun π hπ => by
      have : bipartiteAbove (fun π S => S ⊆ T π) (powersetCard (κ + m) univ) π =
          powersetCard (κ + m) (T π) := by
        ext S; simp [mem_bipartiteAbove, mem_powersetCard, and_comm]
      rw [this, card_powersetCard, t3, Nat.cast_le]
      refine Nat.choose_le_choose _ ?_
      have := (h π hπ).2.2
      unfold uu at this
      omega)
    (fun S hS => by
      rw [le_div_iff₀ (by linarith), le_sub_iff_add_le, mul_comm]
      rcases (bipartiteBelow (fun π S => S ⊆ T π) P S).eq_empty_or_nonempty with e | ⟨π, e⟩
      · rw [e]; simpa using one_le_pow₀ q1.le
      have := fit_card (v := v) ((t2 π).mono ((mem_bipartiteBelow _).1 e).2) (mem_powersetCard.1 hS).2.ge
        h1 h2 (bipartiteBelow (fun π S => S ⊆ T π) P S) fun π' e' =>
          have e2 := (mem_bipartiteBelow _).1 e'
          ⟨(h _ e2.1).1, (h _ e2.1).2.1, e2.2.trans (t1 _)⟩
      have c := (Nat.cast_le (α := ℚ)).2 this
      rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_pred Fintype.card_pos, Nat.cast_pow, Nat.cast_one] at c)
  rw [card_powersetCard, card_univ, nsmul_eq_mul, nsmul_eq_mul] at k
  unfold LaFitted
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast Nat.choose_pos (by omega))]
  exact k

variable (x : ι → F) (v : ι → R → F) {κ a t0 : ℕ}
/-- any admissible choice m(σ,u) -/
theorem classBound_mm (mm : ℕ → ℕ → ℕ)
    (hm : ∀ σ u, σ + u < t0 → σ < mm σ u ∧ mm σ u ≤ 2 * σ + 1 ∧ κ + mm σ u + u ≤ a) :
    ClassBound x v κ a t0 fun σ u => LaFitted (Fintype.card F) (Fintype.card ι) κ a σ u (mm σ u) :=
  fun σ u e P h => class_card3 x v (hm σ u e).1 (hm σ u e).2.1 (hm σ u e).2.2 P h

theorem classBound_LaFitted (ha : κ + t0 ≤ a) : ClassBound x v κ a t0 fun σ u =>
    LaFitted (Fintype.card F) (Fintype.card ι) κ a σ u (min (2 * σ + 1) (a - κ - u)) :=
  classBound_mm x v _ fun σ u e => by omega

theorem classBound_Nm (ha : κ + t0 ≤ a) :
    ClassBound x v κ a t0 (Nm (Fintype.card F) (Fintype.card ι) κ a) :=
  fun _ _ e P h => class_cardm x v (by omega) P h

variable {x v}
theorem classBound_min {L L' : ℕ → ℕ → ℚ} (h : ClassBound x v κ a t0 L)
    (h' : ClassBound x v κ a t0 L') : ClassBound x v κ a t0 fun σ u => min (L σ u) (L' σ u) :=
  fun σ u e P p => le_min (h σ u e P p) (h' σ u e P p)

theorem ClassBound.mono {L L' : ℕ → ℕ → ℚ} (h : ClassBound x v κ a t0 L)
    (hl : ∀ σ u, σ + u < t0 → L σ u ≤ L' σ u) : ClassBound x v κ a t0 L' :=
  fun σ u e P p => (h σ u e P p).trans (hl σ u e)
end SampledLists
