import PolyMultipliers.LateMultipliers
import PolyMultipliers.LightTuples
import PolyMultipliers.NonzeroDeterminants
/-! The projection. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {B F I O : Type} [Field B] [Field F] [Algebra B F] [Fintype I] {Dom : Finset B} {μ : ℕ}

lemma gen_ne [FiniteDimensional B F] {χ : F} (h : IsGenerator B χ) {D : B[X]} (hD : D ≠ 0)
    (hd : D.natDegree < finrank B F) : aeval χ D ≠ 0 := fun e => by
  have := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero B χ hD e)
  rw [(Field.primitive_element_iff_minpoly_natDegree_eq B χ).1 h] at this
  omega

lemma conj_few [FiniteDimensional B F] (α : F) :
    ∃ T : Finset F, #T ≤ finrank B F ∧ ∀ ζ : F, aeval α (minpoly B ζ) = 0 → ζ ∈ T :=
  ⟨((minpoly B α).aroots F).toFinset, (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
    (natDegree_map_le.trans (minpoly.natDegree_le _))), fun ζ h => by
    have hi := IsIntegral.of_finite B ζ
    rw [← minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hi) h (minpoly.monic hi)]
    simp [minpoly.ne_zero hi]⟩

lemma Pr_inst {α : Type} (i i' : Fintype α) (E : α → Prop) : @Pr α i E = @Pr α i' E := by
  rw [Subsingleton.elim i i']

theorem projection_sound [Fintype B] [Fintype F] (σ : Split B B I μ) {w e τ H As J ℒ₄ ℒ₅ : ℕ}
    {εz εζ : ℝ} {ε₁ ε₂ ε₃ : ℝ≥0} (U : Fin w → Dom → B) {Z : Finset F} (hZ : ∀ ζ ∈ Z, IsGenerator B ζ)
    {π : Proto O} {y : O → Fin w × I → F} {Adm : O → Set F[X]} {Rel : Table B (Fin w × I) H → Prop}
    (s1 : S1 Rel π y Adm) (s2 : S2 B π y) {Φ : O → F → B[X] → F} {Mu : F → Fin w → B[X]}
    {c δ N₁ : ℕ} (hc : finrank B F = c) (hδ : δ = c * μ) (hN₁ : N₁ = μ * H + δ + e - 1)
    (hR : ∀ o, ∀ ζ ∈ Z, Realises σ ζ (y o) (δ + (e - 1)) (Φ o ζ) (Mu ζ))
    (h2 : 2 ≤ c) (he : c ≤ e) (heJ : e ≤ J + 1)
    (hJ : ((#Dom).choose e * (1 / Fintype.card B) ^ e / (J + 1).choose e : ℝ) ≤ 1 / Fintype.card F)
    (hN : N₁ ≤ As) (h₄ : pack Dom As N₁ ≤ ℒ₄) (hA : μ * H + δ + 2 * (c - 1) ≤ As - J)
    (h₅ : pack Dom (As - J) (μ * H + δ + 2 * (c - 1)) ≤ ℒ₅) (hz : 0 < εz) (hζ : 0 < εζ)
    (hε₁ : ((N₁ + w * (δ + e) : ℕ) / #Z : ℝ) ^ τ * ((#Z * ℒ₅) ^ 2 + (ℒ₄ / εz) ^ (w + 1) / εζ) ≤ ε₁)
    (hε₂ : εζ + (H + 2 * c - 2 + c * τ : ℕ) / #Z ≤ ε₂) (hε₃ : εz + 2 / Fintype.card F ≤ ε₃) :
    ∃ wit : (Fin τ → F) → (Fin w → Fin τ → F) → Table B (Fin w × I) H,
      (projection B w e τ H Z ε₁ π ε₂ ε₃).RBR fun p =>
        let ψ := lateMult (Mu p.ζ) (aeval σ.sg (minpoly B p.ζ)) p.z
        ∀ G, Survives U N₁ As p.χ p.υ ψ G → p.h ∈ Adm p.out → Φ p.out p.ζ G = p.h.eval p.ζ →
          Rel (wit p.χ p.υ) ∧ #{x ∈ passing univ U ψ G |
            ∃ a, ev (σ.asm fun u => wit p.χ p.υ (a, u)) x ≠ U a x} ≤ J := by
  by_cases hQ : c < Fintype.card B
  swap
  · refine ⟨fun _ _ => 0, Proto.rbr_of_forall (fun p G hG => (hQ ?_).elim) _⟩
    have a := hG.2.2.trans ((card_le_univ _).trans (Fintype.card_le_of_injective _
      (Subtype.val_injective (p := (· ∈ Dom)))))
    have b := Nat.le_mul_of_pos_right c σ.pos
    omega
  have := Module.finite_of_finrank_pos (R := B) (M := F) (by omega)
  subst hc
  let m : F → B[X] := fun ζ => aeval σ.sg (minpoly B ζ)
  have md : ∀ ζ, (m ζ).natDegree ≤ δ := fun ζ => hδ ▸ mask_deg σ ζ
  have mr : ∀ ζ ∈ Z, ∀ x : Dom, ev (m ζ) x ≠ 0 := fun ζ h => mask_root σ fun ⟨b, e⟩ =>
    gen_ne (hZ ζ h) (X_sub_C_ne_zero b) (by simp; omega) (by simp [e])
  have hl : ∀ o, ∀ ζ ∈ Z, ∀ z : Fin w → Fin e → B,
      Realises σ ζ (y o) (δ + (e - 1)) (Φ o ζ) (lateMult (Mu ζ) (m ζ) z) := fun o ζ h z => by
    subst hδ
    exact (hR o ζ h).late fun a => natDegree_le_pred (poly_degree (z a))
  let Match : (Fin τ → F) → (Fin w → Fin τ → F) → (Fin w → RatFunc B) → Prop := fun χ υ φ =>
    ∃ ζ ∈ Z, ∃ S D P, As - J ≤ #S ∧
      Frac (μ * H + δ) (finrank B F - 1) S (fun a x => ev (m ζ) x * U a x) D P ∧
      (∀ a, φ a = rat (P a) / rat (m ζ * D)) ∧ (∀ j, aeval (χ j) (m ζ * D) ≠ 0) ∧
      ∀ a j, aeval (χ j) (P a) = υ a j * aeval (χ j) (m ζ * D)
  have hwit : ∀ χ υ, ∃ f : Table B (Fin w × I) H, ∀ f' : Table B (Fin w × I) H,
      Match χ υ (fun a => rat (σ.asm fun u => f' (a, u))) →
        Match χ υ fun a => rat (σ.asm fun u => f (a, u)) := fun χ υ => by
    by_cases h : ∃ f : Table B (Fin w × I) H, Match χ υ fun a => rat (σ.asm fun u => f (a, u))
    · exact h.imp fun _ h _ _ => h
    · exact ⟨0, fun f hf => (h ⟨f, hf⟩).elim⟩
  choose wit hwit using hwit
  -- at most one tuple matches
  have uniq : Pr (fun χ : Fin τ → Z => ∃ υ φ φ', Match (fun j => χ j) υ φ ∧ Match (fun j => χ j) υ φ' ∧
      φ ≠ φ') ≤ ((N₁ + w * (δ + e) : ℕ) / #Z : ℝ) ^ τ * (#Z * ℒ₅) ^ 2 := by
    have hf := fun ζ => (fracList_le (fun a x => ev (m ζ) x * U a x) hA).trans (Nat.cast_le.2 h₅)
    let Ls := Z.biUnion fun ζ => (Set.finite_of_encard_le_coe (hf ζ)).toFinset.image
      fun φ a => φ a / rat (m ζ)
    have hL : #Ls ≤ #Z * ℒ₅ := card_biUnion_le_card_mul _ _ _ fun ζ _ => card_image_le.trans (by
      have := hf ζ
      rwa [(Set.finite_of_encard_le_coe (hf ζ)).encard_eq_coe_toFinset_card, Nat.cast_le] at this)
    have hm : ∀ χ υ φ, Match χ υ φ → φ ∈ Ls := fun χ υ φ ⟨ζ, h, S, D, P, a, b, c, _⟩ =>
      mem_biUnion.2 ⟨ζ, h, mem_image.2 ⟨_, (Set.Finite.mem_toFinset _).2 ⟨S, D, P, a, b, rfl⟩,
        _root_.funext fun i => by rw [c, div_div, mul_comm (m ζ)]; exact congrArg _ (map_mul _ _ _).symm⟩⟩
    refine le_trans ?_ ((Pr_union (Ls ×ˢ Ls) (fun x (χ : Fin τ → Z) => ∃ υ,
      Match (fun j => χ j) υ x.1 ∧ Match (fun j => χ j) υ x.2 ∧ x.1 ≠ x.2)
      (ε := ((N₁ + w * (δ + e) : ℕ) / #Z : ℝ) ^ τ) fun x _ => ?_).trans ?_)
    · apply Pr_mono
      exact fun χ ⟨υ, φ, φ', a, b, c⟩ => ⟨(φ, φ'), mem_product.2 ⟨hm _ _ _ a, hm _ _ _ b⟩, υ, a, b, c⟩
    · by_cases h : ∃ χ υ, Match χ υ x.1 ∧ Match χ υ x.2 ∧ x.1 ≠ x.2
      swap
      · exact (Pr_false fun χ h' => h ⟨_, h'⟩).trans_le (by positivity)
      obtain ⟨-, -, ⟨ζ, -, S, D, P, -, b, c, -⟩, ⟨ζ', -, S', D', P', -, b', c', -⟩, hne⟩ := h
      obtain ⟨a, hne⟩ := Function.ne_iff.1 hne
      replace b := b.unmask (mask_ne σ ζ) (md ζ)
      replace b' := b'.unmask (mask_ne σ ζ') (md ζ')
      have cross : ∀ {p q p' q' : B[X]}, q ≠ 0 → q' ≠ 0 →
          (rat p / rat q = rat p' / rat q' ↔ p * q' = p' * q) := fun hq hq' => by
        rw [div_eq_div_iff (rat_ne hq) (rat_ne hq'), ← rat_inj.eq_iff]; simp only [rat, map_mul]
      have h0 : m ζ' * D' * P a - m ζ * D * P' a ≠ 0 := fun e => hne (by
        rw [c, c', cross b.ne b'.ne]; linear_combination e)
      have hw := Nat.mul_le_mul_right (δ + e) a.pos
      refine le_trans ?_ (Pr_all_roots h0 ((natDegree_le_pred (deg_sub_lt (deg_mul_lt b'.degD
        (b.degP a) le_rfl) (deg_mul_lt b.degD (b'.degP a) le_rfl))).trans (by omega)) Z τ)
      apply Pr_mono
      rintro χ ⟨υ, h, h', -⟩ j
      have key : ∀ {φ} {E Q : B[X]}, Match (fun j => χ j) υ φ → E ≠ 0 → φ a = rat Q / rat E →
          aeval (χ j : F) Q = υ a j * aeval (χ j : F) E := fun ⟨ξ, _, _, D, P, _, b, c, d, e⟩ hE h => by
        have := congrArg (aeval (χ j : F))
          ((cross hE (mul_ne_zero (mask_ne σ ξ) b.ne)).1 (h.symm.trans (c a)))
        rw [map_mul, map_mul (aeval _) (P a), e a j, mul_right_comm] at this
        exact mul_right_cancel₀ (d j) this
      rw [map_sub, map_mul _ _ (P a), map_mul _ _ (P' a), key h b.ne (c a), key h' b'.ne (c' a)]
      ring
    · rw [card_product, mul_comm, ← sq, Nat.cast_pow]
      gcongr
      exact_mod_cast hL
  have hβ : (1 / Fintype.card B : ℝ) ^ e ≤ 1 / Fintype.card F := by
    rw [Module.card_eq_pow_finrank (K := B) (V := F), Nat.cast_pow, ← one_div_pow]
    exact pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀
      (by exact_mod_cast Fintype.card_pos) (by positivity)) he
  rcases isEmpty_or_nonempty O with hO | ⟨⟨o₀⟩⟩
  · exact ⟨wit, Proto.rbr_of_forall (fun p => isEmptyElim p.out) _⟩
  have hrich := rich (τ := τ) (dψ := δ + e) U (fun ζ : Z => Mu ζ) (fun ζ => m ζ) (fun ζ => mask_ne σ _)
    (fun ζ z a => ((hl o₀ ζ ζ.2 z).deg a).trans (by omega)) Z hN h₄ hz hζ hβ
  refine ⟨wit, _, (Pr_or_le _ _).trans ((add_le_add uniq hrich).trans (le_trans (le_of_eq (by ring)) hε₁)),
    fun χ hχ υ => (Proto.rbr_bind _ _).2 ?_⟩
  rw [not_or, not_lt] at hχ
  obtain ⟨c1, c2⟩ := hχ
  have one : ∀ {φ φ'}, Match (fun j => χ j) υ φ → Match (fun j => χ j) υ φ' → φ = φ' :=
    fun a b => by_contra fun h => c1 ⟨υ, _, _, a, b, h⟩
  let f := wit (fun j => χ j) υ
  have claims : π.RBR fun o => ∀ h : degreeLT F H, h.1 ∈ Adm o → ∃ bad : Finset F,
      #bad ≤ H + 2 * finrank B F - 2 ∧ ∀ ζ ∉ bad, ∀ d' Φ Mu, Realises σ ζ (y o) d' Φ Mu → ∀ g φ,
        Φ g = h.1.eval ζ → Match (fun j => χ j) υ φ → rat g = ∑ i, rat (Mu i) * φ i →
          (φ = fun a => rat (σ.asm fun u => f (a, u))) ∧ Rel f := by
    by_cases h : ∃ φ, Match (fun j => χ j) υ φ ∧
      ¬ ((φ = fun a => rat (σ.asm fun u => f (a, u))) ∧ Rel f)
    swap
    · exact Proto.rbr_of_forall (fun o _ _ => ⟨∅, by simp, fun _ _ _ _ _ _ _ φ _ a _ =>
        by_contra fun b => h ⟨φ, a, b⟩⟩) _
    obtain ⟨φ, a, b⟩ := h
    refine (avoid_fold s1 s2 (φ := fun j => σ.cmpRat (φ j.1) j.2) fun f' hf' hr => b ?_).mono
      fun o ho h hh => ?_
    · have e : φ = fun a => rat (σ.asm fun u => f' (a, u)) := _root_.funext fun i => by
        rw [← σ.asmRat_cmpRat (φ i), ← σ.asmRat_rat]; congr 1; funext u; exact hf' (i, u)
      have e' := one a (hwit _ _ f' (e ▸ a))
      have e2 : f' = f := Option.some_inj.1 ((σ.table_eq.2 (congrFun e)).symm.trans
        (σ.table_eq.2 (congrFun e')))
      exact ⟨e', e2 ▸ hr⟩
    · have h0 := ho h hh
      obtain ⟨ζ, -, S, D, P, -, b, c, -⟩ := id a
      simp only [c] at h0
      obtain ⟨bad, b1, b2⟩ := second_sound_masked σ (minpoly.ne_zero_of_finite B ζ)
        (minpoly.natDegree_le _) b.ne b.degD (hδ ▸ b.degP) _ (mem_degreeLT.1 h.2) h0
      refine ⟨bad, by omega, fun ξ hξ d' Φ Mu hR g φ' hg a' e => (b2 ξ hξ d' Φ Mu hR g hg ?_).elim⟩
      simpa only [one a' a, c] using e
  refine claims.mono fun o ho h => ?_
  by_cases hh : h.1 ∈ Adm o
  swap
  · refine Proto.rbr_coin_of_forall fun ζ => Proto.rbr_coin_of_forall fun z => ?_
    exact fun G _ ha => (hh ha).elim
  obtain ⟨bad, b1, b2⟩ := ho h hh
  choose T t1 t2 using fun j => conj_few (B := B) (aeval (χ j : F) σ.sg)
  refine ⟨_, (Pr_or_le _ fun ζ : Z => ζ.1 ∈ bad ∪ univ.biUnion T).trans
    ((add_le_add c2 ?_).trans hε₂), fun ζ hζ => ?_⟩
  · rw [Pr_mem]
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
    refine (card_le_card inter_subset_right).trans ((card_union_le _ _).trans (add_le_add b1 ?_))
    exact (card_biUnion_le_card_mul univ T _ fun j _ => t1 j).trans_eq (by rw [card_fin, mul_comm])
  rw [not_or, mem_union, not_or] at hζ
  obtain ⟨d1, d2, d3⟩ := hζ
  have hmχ : ∀ j, aeval (χ j : F) (m ζ) ≠ 0 := fun j e =>
    d3 (mem_biUnion.2 ⟨j, mem_univ _, t2 j _ (by rwa [aeval_algHom_apply])⟩)
  have h3 := not_lt.1 fun h => d1 ⟨υ, Match (fun j => χ j) υ, fun φ hφ => by
    have := light (k' := μ * H + δ) (As := As) rfl he hQ heJ hJ U (fun j => hZ _ (χ j).2) υ (Mu ζ)
      (mask_ne σ _) (mr _ ζ.2) hmχ φ fun ⟨S, D, P, a, b, c, d⟩ =>
      hφ ⟨ζ, ζ.2, S, D, P, a, b, c, fun j => by
        rw [map_mul]
        exact mul_ne_zero (hmχ j) (gen_ne (hZ _ (χ j).2) b.ne (by have := b.degD; omega)), d⟩
    rw [← hN₁] at this
    exact (Pr_inst _ _ _).trans_le this, h⟩
  have h4 := (Pr_inst inferInstance _ _).trans_le ((accidental heJ (Mu ζ) (mr _ ζ.2)
    fun x a => ev (σ.asm fun u => f (a, u)) x - U a x).trans hJ)
  refine ⟨_, (Pr_or_le _ _).trans ((add_le_add h3 h4).trans (le_trans (le_of_eq (by ring)) hε₃)),
    fun z hz G hG _ hΦ => ?_⟩
  rw [not_or, not_lt] at hz
  obtain ⟨φ, a, b⟩ : ∃ φ, Match (fun j => χ j) υ φ ∧
      rat G = ∑ a, rat (lateMult (Mu ζ) (m ζ) z a) * φ a :=
    by_contra fun hn => hz.1 ⟨G, hG, fun φ a b => hn ⟨φ, a, b⟩⟩
  obtain ⟨rfl, hr⟩ := b2 ζ d2 _ _ _ (hl o ζ ζ.2 z) G φ hΦ a b
  refine ⟨hr, le_trans (card_le_card fun x hx => ?_) hz.2⟩
  have e : G = ∑ a, lateMult (Mu ζ) (m ζ) z a * σ.asm fun u => f (a, u) :=
    rat_inj (by simpa only [rat, map_sum, map_mul] using b)
  simp only [passing, mem_filter, mem_univ, true_and] at hx ⊢
  obtain ⟨h1, i, hi⟩ := hx
  refine ⟨fun h0 => hi (sub_eq_zero.1 (congrFun h0 i)), ?_⟩
  simp only [mul_sub, sum_sub_distrib, sub_eq_zero]
  exact Eq.trans (by rw [e, ev_sum]; simp only [ev_mul]) h1

variable [Fintype F] {V : Type} [AddCommGroup V] [Module F V]
lemma sumcheck_avoid : ∀ (n : ℕ) (w : (Fin n → Bool) → Dual F V) (v : F) (a : (Fin n → Bool) → F),
    a ≠ 0 → (cubeRounds n w v).RBR fun o => ∑ b, eqw o.1 b • a b ≠ 0
  | 0, w, v, a, h => fun h' => h (_root_.funext fun b => by
      simpa [eqw, Fintype.sum_subsingleton _ b, - univ_unique] using h')
  | n + 1, w, v, a, h => fun q => by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 h
    let p : F[X] := (1 - X) * C (a (Fin.cons false (Fin.tail b))) + X * C (a (Fin.cons true (Fin.tail b)))
    have hp : p ≠ 0 := fun h0 => hb (by
      have h1 := congrArg (eval 0) h0
      have h2 := congrArg (eval 1) h0
      rw [← Fin.cons_self_tail b]
      cases b 0
      exacts [by simpa [p] using h1, by simpa [p] using h2])
    refine ⟨fun ξ => p.eval ξ = 0, ?_, fun ξ hξ => (Proto.rbr_bind _ _).2 ((sumcheck_avoid n _ _
      (fun b => (1 - ξ) • a (Fin.cons false b) + ξ • a (Fin.cons true b)) fun h0 => hξ ?_).mono
        fun o ho => ?_)⟩
    · exact_mod_cast Pr_zero hp (d := 2) (by simp only [p]; compute_degree!)
    · simpa only [p, eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_C, smul_eq_mul,
        Pi.zero_apply] using congrFun h0 (Fin.tail b)
    · simpa only [Proto.RBR, sum_eqw_cons] using ho

theorem projection_rounds {w l n H : ℕ} {θ : Fin w → F} (hθ : LinearIndependent B θ)
    (ω : (Fin l → Bool) → (Fin n → Bool) → Dual F F[X]) (v : (Fin l → Bool) → F) :
    S1 (fun f : Table B (Fin w × (Fin n → Bool)) H =>
        ∀ c, ∑ u, ω c u (fold θ fun a => (f (a, u) : B[X])) = v c)
      (handDown 0 (fun _ : Unit => ω) fun _ => v) (fun o j => θ j.1 * eqw o.1 j.2)
      (fun o => {h | o.2.1 h = o.2.2}) ∧
    S2 B (handDown 0 (fun _ : Unit => ω) fun _ => v)
      fun o (j : Fin w × (Fin n → Bool)) => θ j.1 * eqw o.1 j.2 := by
  refine ⟨fun f hf => (handDown_sound _ _ (fun u => fold θ fun a => (f (a, u) : B[X]))
    (Pr_false fun _ => hf).le).mono fun o ho e => ho (Eq.trans ?_ e), fun a ha =>
    Proto.rbr_coin_of_forall fun c => (sumcheck_avoid n _ _
      (fun u => ∑ i, a (i, u) • θ i) fun h0 => ha (_root_.funext fun j =>
        Fintype.linearIndependent_iff.1 hθ _ (congrFun h0 j.2) j.1)).mono fun o ho e => ho (Eq.trans ?_ e)⟩
  · simp only [fold, Fintype.sum_prod_type_right, C_mul', smul_sum, smul_smul, mul_comm]
  · simp only [Fintype.sum_prod_type_right, smul_eq_mul, mul_sum, Algebra.smul_def]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end PolyMultLevels
