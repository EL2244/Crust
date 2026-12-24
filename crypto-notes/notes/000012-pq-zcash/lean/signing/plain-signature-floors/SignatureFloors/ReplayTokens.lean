-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.PotentialPath
/-! Good runs are open, for adaptive verifiers: a replay predicts the tokens. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S) {pa : Par} (tok : Finset ℕ)

/-- τ is a possible state at stage n, ms marks its tokens, and c of them were surprises -/
def RTok (ω : (Om X Y M R0 R pa)) : ℕ → Fam X → List (Option X) → ℕ → Prop
  | 0, τ, ms, c => τ = ∅ ∧ ms = [] ∧ c = 0
  | s + 1, τ', ms, c => IsFam pa.k τ' ∧ (τ'.biUnion id).card ≤ pa.v ∧
      ∃ τ : Fam X, (∀ U ∈ τ, ∃ U' ∈ τ', U ⊆ U') ∧
        ((τ'.biUnion id = τ.biUnion id ∧ RTok ω s τ ms c) ∨
        (s ∈ tok ∧ ∃ y, y ∉ τ.biUnion id ∧ τ'.biUnion id = insert y (τ.biUnion id) ∧
          ∃ seg ms0, ms = some y :: (seg ++ ms0) ∧
          ((RTok ω s τ ms0 c ∧ ∃ U' ∈ τ', y ∈ U' ∧ ∃ z ∈ U', z ≠ y) ∨
          ((c ≠ 0 ∧ RTok ω s τ ms0 (c - 1) ∧ ∀ x, some x ∈ seg ++ ms0 → x ∈ (sc.St pa tok s).O ω τ) ∧
            ∃ h : s < pa.S, sc.Sur (sc.St pa tok s) ⟨s, h⟩ τ y ω))))
def wt (ω : (Om X Y M R0 R pa)) : List (Option X) → ℝ :=
  sc.rwt (pa.t - pa.u) pa.k (pa.k * pa.q) ((sc.hist ω).drop pa.u) ω.f
abbrev Mk (X : Type) [Fintype X] (pa : Par) : Finset (List (Option X)) := lsts univ (pa.k * pa.q)
def rΦ (n c : ℕ) (ω : (Om X Y M R0 R pa)) : ℝ := ∑ a ∈ univ ×ˢ Mk X pa,
  ind (∃ τ, sc.RTok tok ω n τ a.2 c ∧ TTokCov τ a.1) * (sc.wt ω a.2 * sc.pool_weight_prod ω a.1)
/-- the weight with which the predictor outputs y next -/
def rZ (s c : ℕ) (y : X) (τ : Fam X) (ω : (Om X Y M R0 R pa)) : ℝ := ∑ a ∈ Mk X pa ×ˢ Mk X pa,
  ind (c ≠ 0 ∧ sc.RTok tok ω s τ a.1 (c - 1) ∧ ∀ x, some x ∈ a.2 ++ a.1 → x ∈ (sc.St pa tok s).O ω τ)
    * sc.wt ω (some y :: (a.2 ++ a.1))

variable {sc tok}
lemma wt0 (ω : (Om X Y M R0 R pa)) (ms) : 0 ≤ sc.wt ω ms := sc.rwt_nonneg ..
lemma RTok.fam {ω : (Om X Y M R0 R pa)} : ∀ {n τ ms c}, sc.RTok tok ω n τ ms c →
    IsFam pa.k τ ∧ (τ.biUnion id).card ≤ pa.v
  | 0, _, _, _, ⟨rfl, _⟩ => ⟨⟨⟨rfl, by simp, by simp⟩, by simp⟩, by simp⟩
  | _ + 1, _, _, _, H => ⟨H.1, H.2.1⟩

lemma rtok_measurable (h : sc.Hyp pa) {ω ω' : (Om X Y M R0 R pa)} : ∀ n ≤ pa.S, ∀ τ ms c,
    sc.CC (sc.St pa tok n) n ω' = sc.CC (sc.St pa tok n) n ω →
    (∀ x ∈ (sc.St pa tok n).O ω τ, ω'.f x = ω.f x) → sc.RTok tok ω n τ ms c → sc.RTok tok ω' n τ ms c
  | 0, _, _, _, _, _, _, H => H
  | n + 1, hn, τ', ms, c, hC, hf, ⟨a1, a2, τ, a3, H⟩ => by
      have hf' := fun x hx => hf x (O_refine h hn ω a3 hx)
      have hC' := sc.CC_le h (Nat.le_succ n) hn hC
      have ih := fun ms c => rtok_measurable h n (by omega) τ ms c hC' hf'
      exact ⟨a1, a2, τ, a3, H.imp (fun b => ⟨b.1, ih _ _ b.2⟩) fun ⟨b1, y, b2, b3, seg, ms0, b5, b4⟩ =>
        ⟨b1, y, b2, b3, seg, ms0, b5, b4.imp (fun c => ⟨ih _ _ c.1, c.2⟩) fun ⟨⟨c0, c1, c2⟩, hs, c3⟩ =>
          ⟨⟨c0, ih _ _ c1, by rwa [(sc.inv h tok n hs.le).O_stop τ (congrArg Prod.fst hC') hf']⟩, hs,
            sur_measurable h hs hC hf' c3⟩⟩⟩

lemma rZ_view (h : sc.Hyp pa) (had : pa.ad) (s : Fin pa.S) (c y τ) (ω ω' : (Om X Y M R0 R pa))
    (e : sc.view (sc.St pa tok s) s τ ω' = sc.view (sc.St pa tok s) s τ ω) :
    sc.rZ tok s c y τ ω' = sc.rZ tok s c y τ ω := by
  have e1 : sc.CC (sc.St pa tok s) s ω' = sc.CC (sc.St pa tok s) s ω := congrArg (·.1) e
  obtain ⟨e0, e2⟩ := Om.tab_eq.1 (congrArg (·.2.2) e)
  have e3 := (Om.tab_eq.1 (congrArg (·.2.2) e.symm)).2
  have e4 := (cls_eq _).1 (congrArg (·.2.1) e1)
  simp only [had, if_true, Option.some.injEq] at e4
  refine sum_congr rfl fun a _ => ?_
  rw [e0, propext ⟨rtok_measurable h s s.2.le τ _ _ e1.symm e3, rtok_measurable h s s.2.le τ _ _ e1 e2⟩]
  by_cases H : ∀ x, some x ∈ a.2 ++ a.1 → x ∈ (sc.St pa tok s).O ω τ
  · simp only [wt, rwt, e4, sc.replay_congr _ _ _ (ms := some y :: (a.2 ++ a.1)) fun x hx => e2 x (H x hx)]
  · rw [ind_neg fun G => H G.2.2, zero_mul, zero_mul]

lemma pwp_update_le (ω : (Om X Y M R0 R pa)) {lab : X → Option (Fin pa.k)} {y : X} {i} (hy : lab y = none)
    (hi : tTokblk lab i ≠ ∅) :
    sc.pool_weight_prod ω (Function.update lab y (some i)) ≤ sc.pool_weight_prod ω lab := by
  rw [pool_weight_prod_update ω hy, pool_weight_prod, ← mul_prod_erase _ _ (mem_univ i)]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => pool_weight_nonneg _ _)
  rw [pool_weight, pool_weight, if_neg hi, if_neg (insert_ne_empty _ _)]
  exact mul_le_mul_of_nonneg_left (Law.E_mono _ fun ρ => ind_mono fun H =>
    ⟨H.1, (subset_insert _ _).trans H.2⟩) (by positivity)

lemma rΦ0 (n c) (ω : (Om X Y M R0 R pa)) : 0 ≤ sc.rΦ tok n c ω :=
  sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (mul_nonneg (wt0 _ _) (pool_weight_prod_nonneg _ _))

lemma rΦ_step (s : Fin pa.S) (c : ℕ) (ω : (Om X Y M R0 R pa)) :
    sc.rΦ tok (s + 1) c ω ≤ sc.rΦ tok s c ω + ind ((s : ℕ) ∈ tok) * (6 * pa.k * sc.rΦ tok s c ω
      + ∑ y, ∑ τ : Fam X, ∑ lab, ∑ i, ind (IsFam pa.k τ ∧ TTokCov τ lab ∧ lab y = none) *
        (sc.rZ tok s c y τ ω * ind (sc.Sur (sc.St pa tok s) s τ y ω) *
          sc.pool_weight_prod ω (Function.update lab y (some i)))) := by
  have p0 : ∀ a : (X → Option (Fin pa.k)) × List (Option X), 0 ≤ sc.wt ω a.2 * sc.pool_weight_prod ω a.1 :=
    fun _ => mul_nonneg (wt0 _ _) (pool_weight_prod_nonneg _ _)
  have A := cover_image_sum (univ ×ˢ Mk X pa) ((univ ×ˢ Mk X pa) ×ˢ univ ×ˢ Mk X pa ×ˢ univ)
    (fun t : ((X → Option (Fin pa.k)) × List (Option X)) × Fin pa.k × List (Option X) × X =>
      (∃ τ, sc.RTok tok ω s τ t.1.2 c ∧ TTokCov τ t.1.1) ∧ t.1.1 t.2.2.2 = none ∧ tTokblk t.1.1 t.2.1 ≠ ∅)
    (fun t => (Function.update t.1.1 t.2.2.2 (some t.2.1), some t.2.2.2 :: (t.2.2.1 ++ t.1.2))) _ p0
  have B := cover_image_sum (univ ×ˢ Mk X pa) (univ ×ˢ univ ×ˢ univ ×ˢ univ ×ˢ Mk X pa ×ˢ Mk X pa)
    (fun t : X × Fam X × (X → Option (Fin pa.k)) × Fin pa.k × List (Option X) × List (Option X) =>
      (IsFam pa.k t.2.1 ∧ TTokCov t.2.1 t.2.2.1 ∧ t.2.2.1 t.1 = none) ∧
      (c ≠ 0 ∧ sc.RTok tok ω s t.2.1 t.2.2.2.2.1 (c - 1) ∧
        ∀ x, some x ∈ t.2.2.2.2.2 ++ t.2.2.2.2.1 → x ∈ (sc.St pa tok s).O ω t.2.1) ∧
      sc.Sur (sc.St pa tok s) s t.2.1 t.1 ω)
    (fun t => (Function.update t.2.2.1 t.1 (some t.2.2.2.1), some t.1 :: (t.2.2.2.2.2 ++ t.2.2.2.2.1))) _ p0
  have A' := A.trans (b := _) (c := 6 * pa.k * sc.rΦ tok s c ω) (by
    rw [sum_product, rΦ, mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [sum_product]
    refine (sum_le_card_nsmul _ _ (ind (∃ τ, sc.RTok tok ω s τ a.2 c ∧ TTokCov τ a.1) *
      sc.pool_weight_prod ω a.1 * (6 * sc.wt ω a.2)) fun i _ => ?_).trans_eq
      (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sc.rwt_kraft ..)
      (mul_nonneg (ind_nonneg _) (pool_weight_prod_nonneg _ _)))
    rw [sum_product]
    simp only [mul_sum]
    refine sum_le_sum fun seg _ => sum_le_sum fun y _ => ?_
    by_cases H : (∃ τ, sc.RTok tok ω s τ a.2 c ∧ TTokCov τ a.1) ∧ a.1 y = none ∧ tTokblk a.1 i ≠ ∅
    · rw [ind_pos H, ind_pos H.1, one_mul, one_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (pwp_update_le ω H.2.1 H.2.2) (wt0 _ _)
    · rw [ind_neg H, zero_mul]
      exact mul_nonneg (mul_nonneg (ind_nonneg _) (pool_weight_prod_nonneg _ _)) (wt0 _ _))
  have B' := B.trans_eq (c := ∑ y, ∑ τ : Fam X, ∑ lab, ∑ i, ind (IsFam pa.k τ ∧ TTokCov τ lab ∧ lab y = none) *
        (sc.rZ tok s c y τ ω * ind (sc.Sur (sc.St pa tok s) s τ y ω) *
          sc.pool_weight_prod ω (Function.update lab y (some i)))) (by
    rw [sum_product]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_product]
    refine sum_congr rfl fun τ _ => ?_
    rw [sum_product]
    refine sum_congr rfl fun lab _ => ?_
    rw [sum_product]
    refine sum_congr rfl fun i _ => ?_
    rw [rZ, sum_mul, sum_mul, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [ind_and']; ring)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add A' B') (ind_nonneg _)))
  rw [rΦ, rΦ, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  rw [← add_mul, ← mul_assoc (ind _) (_ + _), ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (p0 _)
  refine cover_case_split _ _ _ _ _ ?_
  obtain ⟨lab, ms⟩ := a
  rintro ⟨τ', ⟨-, -, τ, r, ⟨b1, b2⟩ | ⟨b1, y, b2, b3, seg, ms0, rfl, b4⟩⟩, hc⟩
  · refine Or.inl ⟨τ, b2, fun x => by rw [hc.1, b1], fun U hU => ?_⟩
    obtain ⟨U', a, b⟩ := r U hU
    obtain ⟨i, hi⟩ := hc.2 U' a
    exact ⟨i, fun x hx => hi x (b hx)⟩
  · obtain ⟨c1, i, c2⟩ := cover_uncovered hc r b2 b3
    have e : lab = Function.update (Function.update lab y none) y (some i) := by
      rw [Function.update_idem, ← c2, Function.update_eq_self]
    have l := (mem_lsts.1 (mem_product.1 ha).2).1
    simp only [List.length_cons, List.length_append] at l
    have l1 : seg ∈ Mk X pa := mem_lsts.2 ⟨by omega, fun _ _ => mem_univ _⟩
    have l2 : ms0 ∈ Mk X pa := mem_lsts.2 ⟨by omega, fun _ _ => mem_univ _⟩
    refine Or.inr ⟨b1, b4.imp ?_ ?_⟩
    · rintro ⟨d1, U', d2, d3, z, d4, d5⟩
      refine ⟨((Function.update lab y none, ms0), i, seg, y), by simp [l1, l2],
        ⟨⟨τ, d1, c1⟩, by simp, ne_empty_of_mem (a := z) ?_⟩, Prod.ext e rfl⟩
      obtain ⟨i', hi'⟩ := hc.2 U' d2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      simp only [Function.update_of_ne d5]
      rw [← c2]; exact (hi' z d4).trans (hi' y d3).symm
    · rintro ⟨d1, _, d3⟩
      exact ⟨(y, τ, Function.update lab y none, i, ms0, seg), by simp [l1, l2],
        ⟨⟨d1.2.1.fam.1, c1, by simp⟩, d1, d3⟩, Prod.ext e rfl⟩

lemma rΦ_single (h : sc.Hyp pa) (had : pa.ad) (s : Fin pa.S) (c : ℕ) :
    ((sc.PO pa).E fun ω => ∑ y, ∑ τ : Fam X, ∑ lab, ∑ i, ind (IsFam pa.k τ ∧ TTokCov τ lab ∧ lab y = none) *
        (sc.rZ tok s c y τ ω * ind (sc.Sur (sc.St pa tok s) s τ y ω) *
          sc.pool_weight_prod ω (Function.update lab y (some i))))
      ≤ ind (c ≠ 0) * (6 * tTokK pa * pa.θ * (sc.PO pa).E (sc.rΦ tok s (c - 1))) := by
  have c1 := c3_one pa
  have θ0 := h.θ
  rw [Law.E_sum]
  refine (sum_le_sum fun y _ => cover_single_sum h s y _ (fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (ind_nonneg _) (wt0 _ _)) (rZ_view h had s c y)).trans ?_
  rw [← mul_sum, ← Law.E_sum]
  refine (mul_le_mul_of_nonneg_left (Law.E_mono _ (h := fun ω => ind (c ≠ 0) * (6 * pa.c3 ^ pa.k *
    sc.rΦ tok s (c - 1) ω)) fun ω => ?_) (by unfold tTokK0; positivity)).trans_eq (by
      simp only [Law.E_mul, tTokK]; ring)
  have P0 : ∀ τ : Fam X, 0 ≤ ∑ l, ind (TTokCov τ l) * sc.pool_weight_prod ω l := fun τ =>
    sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (pool_weight_prod_nonneg _ _)
  calc _ ≤ ∑ τ : Fam X, (∑ ms ∈ Mk X pa, ind (c ≠ 0) * ind (sc.RTok tok ω s τ ms (c - 1)) * (6 * sc.wt ω ms))
        * ∑ l, ind (TTokCov τ l) * sc.pool_weight_prod ω l := by
        beta_reduce
        rw [sum_comm]
        refine sum_le_sum fun τ _ => ?_
        rw [← sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (P0 τ)
        rw [sum_comm, sum_product]
        refine sum_le_sum fun ms _ => le_trans ?_ (mul_le_mul_of_nonneg_left (sc.rwt_kraft ..)
          (mul_nonneg (ind_nonneg _) (ind_nonneg _)))
        simp only [mul_sum, ← ind_and']
        exact sum_le_sum fun seg _ => sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_right (ind_mono fun H => ⟨H.1, H.2.1⟩) (wt0 _ _)
    _ = ∑ a ∈ univ ×ˢ Mk X pa, ind (c ≠ 0) * (6 * (∑ τ, ind (sc.RTok tok ω s τ a.2 (c - 1) ∧ TTokCov τ a.1))
          * (sc.wt ω a.2 * sc.pool_weight_prod ω a.1)) := by
        simp only [sum_product, mul_sum, sum_mul, ind_and']
        rw [sum_comm]
        refine sum_congr rfl fun l _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
        rw [rΦ, mul_sum, mul_sum]
        refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
        rw [← mul_assoc (6 * pa.c3 ^ pa.k), mul_assoc 6 (pa.c3 ^ pa.k)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cover_fam_sum h _ (fun _ => RTok.fam) _)
          (by norm_num)) (mul_nonneg (wt0 _ _) (pool_weight_prod_nonneg _ _))

lemma c3_ge (h : sc.Hyp pa) : 6 * (pa.k : ℝ) + 6 ≤ pa.c3 := by
  have k1 : (1 : ℝ) ≤ pa.k := by exact_mod_cast h.hk
  have v1 : (1 : ℝ) ≤ pa.v := by exact_mod_cast h.hv
  have : ((pa.k : ℝ) + 1) * 2 ≤ (pa.k + 1) * (pa.v + 1) := by gcongr; linarith
  have := pow_le_pow_left₀ (by positivity) this 2
  rw [Par.c3]; nlinarith

lemma rΦ_mean (h : sc.Hyp pa) (had : pa.ad) : ∀ n ≤ pa.S, ∀ c : ℕ,
    (sc.PO pa).E (sc.rΦ tok n c) ≤ pa.c3 ^ cover_token_count tok n * (6 * tTokK pa * pa.θ) ^ c := by
  have c1 := c3_one pa
  have θ0 := h.θ
  have K0 : 0 ≤ 6 * tTokK pa * pa.θ := by unfold tTokK tTokK0; positivity
  intro n
  induction n with
  | zero =>
    intro _ c
    refine le_trans (Law.E_le _ fun ω => ?_) (le_mul_of_one_le_left (by positivity) (one_le_pow₀ c1))
    rw [rΦ, sum_eq_single (fun _ => none, [])]
    · rcases c with _ | c
      · refine mul_le_one₀ (ind_le_one _) (mul_nonneg (wt0 _ _) (pool_weight_prod_nonneg _ _)) ?_
        simpa [pool_weight_prod, tTokblk, pool_weight, wt] using sc.rwt_nil ..
      · rw [ind_neg fun ⟨_, a, _⟩ => by simpa using a.2.2, zero_mul]; positivity
    · intro a _ hl
      rw [ind_neg, zero_mul]
      rintro ⟨τ, ⟨rfl, e, -⟩, b⟩
      exact hl (Prod.ext (funext fun x => by by_contra e; simpa using (b.1 x).1 e) e)
    · simp [mem_lsts]
  | succ n ih =>
    intro hn c
    have I := ih (by omega)
    refine ((sc.PO pa).E_mono fun ω => rΦ_step (tok := tok) ⟨n, hn⟩ c ω).trans ?_
    rw [cover_token_count_succ]
    by_cases ht : n ∈ tok
    swap
    · simp only [ind_neg ht, if_neg ht, zero_mul, add_zero]; exact I c
    simp only [ind_pos ht, if_pos ht, one_mul, Law.E_add, Law.E_mul]
    set b := pa.c3 ^ cover_token_count tok n * (6 * tTokK pa * pa.θ) ^ c with hb
    have b0 : 0 ≤ b := by positivity
    have B : _ ≤ b := (rΦ_single (tok := tok) h had ⟨n, hn⟩ c).trans (by
      rcases c with _ | c
      · simpa [ind] using b0
      · rw [ind_pos (by omega), one_mul]
        exact (mul_le_mul_of_nonneg_left (I c) K0).trans_eq (by rw [hb]; ring))
    have C := mul_le_mul_of_nonneg_left (I c) (show (0 : ℝ) ≤ 6 * pa.k by positivity)
    refine (add_le_add (I c) (add_le_add C B)).trans ?_
    rw [pow_succ, mul_comm _ pa.c3, mul_assoc pa.c3, ← hb]
    nlinarith [mul_le_mul_of_nonneg_right (c3_ge h) b0]

lemma hist_cells {ω : (Om X Y M R0 R pa)} {x : X} :
    x ∈ (sc.hist ω).cells ↔ x ∈ sc.RR (sc.pkO ω) ∧ x ∈ sc.dom ω (pa.early 0) := by
  rw [hist, mem_short]
  refine and_congr_right fun _ => ?_
  simp only [dom, mem_union, List.mem_toFinset, mem_biUnion, mem_filter, mem_univ, true_and, List.mem_ofFn,
    exists_exists_eq_and, tryT_calls, List.mem_append, Qr, Vr, V, verT]
  refine or_congr_right ⟨fun ⟨i, H⟩ => ⟨.inl i, trivial, H⟩, fun ⟨a, ha, H⟩ => ?_⟩
  obtain ⟨i, rfl⟩ := early0 ha
  exact ⟨i, H⟩

lemma replay_path (h : sc.Hyp pa) {n : ℕ} (hn : n ≤ pa.S) (hc : tok.card = pa.k) (ω : (Om X Y M R0 R pa)) (ρ : M × R)
    (hg : sc.good ω ρ) (hW : ¬ sc.W ω ρ ⊆ (sc.St pa tok n).O ω ((sc.St pa tok n).pi ω (sc.W ω ρ)))
    (hb : ∀ s : Fin pa.S, (s : ℕ) ∈ tok → ¬ sc.badTok (sc.St pa tok s) s ω ρ)
    {D : Finset X} (hD : Disjoint (sc.W ω ρ) D) {cs : List (Option X)}
    (h1 : ∀ z, some z ∈ cs → z ∈ sc.dom ω (pa.early 0))
    (h2 : ∀ x ∈ ((sc.St pa tok n).pi ω (sc.W ω ρ)).biUnion id, some x ∈ cs ∧ ∀ z, rk cs z < rk cs (some x) →
      rk (steps ((sc.hist ω).2.2.take pa.u)) z < rk (steps ((sc.hist ω).2.2.take pa.u)) (some x)) : ∀ s ≤ n,
    (∃ τ, ∃ m ≤ cs.length, sc.RTok tok ω s τ (marks D (sc.Vr ω ρ) cs m) pa.k0 ∧ τ.biUnion id ≠ ∅ ∧
      τ.biUnion id ⊆ sc.W ω ρ) ∨
    ∃ m c, sc.RTok tok ω s ((sc.St pa tok s).pi ω (sc.W ω ρ)) (marks D (sc.Vr ω ρ) cs m) c ∧ c < pa.k0 ∧
      (∀ z ∈ sc.Vr ω ρ, some z ∈ cs.take m → z ∈ (sc.St pa tok s).O ω ((sc.St pa tok s).pi ω (sc.W ω ρ))) ∧
      (((sc.St pa tok s).pi ω (sc.W ω ρ)).biUnion id).card = cover_token_count tok s ∧
      ((sc.St pa tok s).pi ω (sc.W ω ρ)).card + cover_token_count tok s ≤ 2 * c := by
  intro s
  induction s with
  | zero =>
    intro _
    have := h.hk; have := h.hk0
    exact Or.inr ⟨0, 0, ⟨rfl, rfl, rfl⟩, by omega, by simp, by simp [St, cover_token_count],
      by simp [St, cover_token_count]⟩
  | succ s ih =>
    intro hs
    rcases ih (by omega) with ⟨τ, m, hm, a, b⟩ | ⟨m, c, a1, a2, a3, a4, a5⟩
    · exact Or.inl ⟨τ, m, hm, ⟨a.fam.1, a.fam.2, τ, fun U hU => ⟨U, hU, Subset.refl _⟩, Or.inl ⟨rfl, a⟩⟩, b⟩
    have hS : s < pa.S := by omega
    have hi := sc.inv h tok s hS.le
    have hi1 := sc.inv h tok (s + 1) hS
    obtain ⟨rf, up, -⟩ := sc.pi_le (tok := tok) h (Nat.le_succ s) hS ω (sc.W ω ρ)
    have rf' := (sc.pi_le (tok := tok) h hs hn ω (sc.W ω ρ)).1
    obtain ⟨f1, f2⟩ := hi1.part ω (sc.W ω ρ)
    have f3 := (card_le_card f2).trans (sc.W_card h ω ρ)
    have tc := cover_token_count_succ tok s
    have P := path_step h hn hc ω ρ hg hW hb ⟨s, hS⟩ hs rfl rfl a4
    simp only at P
    generalize (sc.St pa tok (s + 1)).pi ω (sc.W ω ρ) = τ' at *
    rcases P with ⟨ht, d1, d2⟩ | ⟨ht, y, hy, hy1, d1, H⟩
    · rw [if_neg ht] at tc
      exact Or.inr ⟨m, c, ⟨f1, f3, _, rf, Or.inl ⟨d1, a1⟩⟩, a2, fun z a b => up (a3 z a b), by rw [d1]; omega,
        by omega⟩
    rw [if_pos ht] at tc
    have cc := card_insert_of_notMem hy1
    obtain ⟨y1, y2⟩ := mem_sdiff.1 (firstOf_sub _ _ hy)
    obtain ⟨U, u1, u2⟩ := mem_biUnion.1 (d1 ▸ mem_insert_self y _)
    obtain ⟨U', u3, u4⟩ := rf' U u1
    obtain ⟨g1, g2⟩ := h2 y (mem_biUnion.2 ⟨U', u3, u4 u2⟩)
    obtain ⟨g3, g4⟩ := rk_spec g1
    have g5 := rk_lt_len g1
    have mm : m ≤ rk cs (some y) := le_of_not_gt fun lt => y2 (biUnion_mono (fun U _ => Lam_sub_next ω U)
      (a3 y (mem_inter.1 y1).1 (List.mem_of_getElem? ((List.getElem?_take_of_lt lt).trans g3))))
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le mm
    obtain ⟨seg, -, e1⟩ := marks_add D (sc.Vr ω ρ) cs m j
    have key : ∀ z ∈ sc.Vr ω ρ, some z ∈ cs.take (rk cs (some y)) →
        z ∈ (sc.St pa tok s).O ω ((sc.St pa tok s).pi ω (sc.W ω ρ)) := fun z z1 z2 => by
      by_cases e : z ∈ sc.Seen0 ω
      · exact mem_O.2 (Or.inl (hi.seen ω e))
      have zW : z ∈ sc.W ω ρ := mem_inter.2 ⟨z1, mem_sdiff.2 ⟨h1 z (List.mem_of_mem_take z2), e⟩⟩
      refine not_not.1 (not_or.1 (hb ⟨s, hS⟩ ht)).2 (mem_inter.2 ⟨zW, ?_⟩)
      by_contra q
      exact firstOf_min sdiff_subset hy (mem_sdiff.2 ⟨zW, q⟩) (g2 _ (rk_lt z2))
    have e2 := marks_at (mem_inter.1 y1).1 ⟨g3, disjoint_left.1 hD y1, g4⟩
    have key' : ∀ z ∈ sc.Vr ω ρ, some z ∈ cs.take (rk cs (some y) + 1) → z ∈ (sc.St pa tok (s + 1)).O ω τ' :=
      fun z z1 z2 => by
        rw [List.take_add_one, g3, List.mem_append] at z2
        rcases z2 with z2 | z2
        · exact up (key z z1 z2)
        · obtain rfl : z = y := by simpa using z2
          exact mem_O.2 (Or.inr ⟨U, u1, hi1.sub ω U u2⟩)
    rw [← hj] at e1
    rcases H with ⟨d2, d3⟩ | ⟨d3, su⟩
    · exact Or.inr ⟨_, c, ⟨f1, f3, _, rf, Or.inr ⟨ht, y, hy1, d1, seg, _, by rw [e2, e1], Or.inl ⟨a1, d3⟩⟩⟩, a2,
        key', by rw [d1]; omega, by omega⟩
    · have Rr : sc.RTok tok ω (s + 1) τ' (marks D (sc.Vr ω ρ) cs (rk cs (some y) + 1)) (c + 1) :=
        ⟨f1, f3, _, rf, Or.inr ⟨ht, y, hy1, d1, seg, _, by rw [e2, e1], Or.inr ⟨⟨by omega, a1, fun x hx => by
          rw [← e1, mem_marks] at hx; exact key x hx.1 hx.2.2⟩, hS, su⟩⟩⟩
      by_cases q : c + 1 = pa.k0
      · exact Or.inl ⟨τ', _, g5, q ▸ Rr, by rw [d1]; exact insert_ne_empty _ _, f2⟩
      · exact Or.inr ⟨_, _, Rr, by omega, key', by rw [d1]; omega, by omega⟩

/-- a good run that is not open has a family of tokens with k0 surprises that a replay predicts -/
lemma replay_predicts (h : sc.Hyp pa) (had : pa.ad) {n : ℕ} (hn : n ≤ pa.S) (hc : tok.card = pa.k)
    (hlt : ∀ s ∈ tok, s < n) (ω : (Om X Y M R0 R pa)) (ρ : M × R) (hg : sc.good ω ρ)
    (hW : ¬ sc.W ω ρ ⊆ (sc.St pa tok n).O ω ((sc.St pa tok n).pi ω (sc.W ω ρ)))
    (hb : ∀ s : Fin pa.S, (s : ℕ) ∈ tok → ¬ sc.badTok (sc.St pa tok s) s ω ρ) :
    ∃ τ, ∃ ms ∈ Mk X pa, sc.RTok tok ω n τ ms pa.k0 ∧ τ.biUnion id ≠ ∅ ∧ τ.biUnion id ⊆ sc.W ω ρ ∧
      pa.el ≤ sc.wt ω ms := by
  obtain ⟨g1, g2⟩ := (if_pos had).mp hg.2
  obtain ⟨a1, a2, -⟩ := h.had had
  obtain ⟨⟨-, p1⟩, p2⟩ := (sc.inv h tok n hn).part ω (sc.W ω ρ)
  have fl : ∀ ts : List (Reads X Y), (ts.map (List.map (Option.map Prod.fst))).flatten = steps ts :=
    fun ts => List.map_flatten.symm
  obtain ⟨ts', t1, t2, t3⟩ := exists_blocks (((sc.hist ω).2.2.take pa.u).map (List.map (Option.map Prod.fst)))
    pa.k ((((sc.St pa tok n).pi ω (sc.W ω ρ)).biUnion id).image some) (card_image_le.trans p1)
    (by simp [hist, short, a1, a1.trans a2]) fun x hx => by
      obtain ⟨x, hx', rfl⟩ := mem_image.1 hx
      obtain ⟨w1, w2⟩ := mem_inter.1 (p2 hx')
      rw [fl]
      refine ((cells_split pa.u).1 (hist_cells.2 ⟨?_, (mem_sdiff.1 w2).1⟩)).resolve_right
        (disjoint_left.1 g1 (p2 hx'))
      exact mem_filter.2 ⟨mem_univ _, _, _, _, List.mem_toFinset.1 w1⟩
  obtain ⟨ts, t4, rfl⟩ := List.sublist_map_iff.1 t1
  rw [fl, fl] at t3
  rw [List.length_map] at t2
  have len : (steps ts).length ≤ pa.k * pa.q := by
    rw [steps, List.length_map, List.length_flatten, ← t2, ← List.length_map List.length, ← smul_eq_mul]
    refine List.sum_le_card_nsmul _ _ fun a ha => ?_
    obtain ⟨T, hT, rfl⟩ := List.mem_map.1 ha
    obtain ⟨ρ, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take (t4.subset hT))
    rw [runReads, mask, List.length_map, tryT_calls, List.length_append]
    exact (add_le_add ((h.bd.sign _ _ _).len _) ((h.bd.ver _ _ _).len _)).trans h.hq
  rcases replay_path h hn hc ω ρ hg hW hb g1 (cs := steps ts)
    (fun z hz => (hist_cells.1 ((cells_split pa.u).2 (Or.inl ((steps_sub t4).subset hz)))).2)
    (fun x hx => t3 _ (mem_image_of_mem _ hx)) n le_rfl with ⟨τ, m, hm, b1, b2, b3⟩ | ⟨_, c, -, b2, -, -, b5⟩
  · exact ⟨τ, _, mem_lsts.2 ⟨by rw [marks_len]; omega, fun _ _ => mem_univ _⟩, b1, b2, b3,
      le_of_not_gt fun lt => g2 ⟨ts, t4, t2, m, hm.trans len, lt⟩⟩
  · rw [cover_token_count, filter_true_of_mem hlt, hc, h.hk0] at b5; omega

variable (sc) in
theorem replay_tokens (h : sc.Hyp pa) (had : pa.ad) (tok : Finset ℕ) : sc.LTokens pa tok := by
  intro n hn hc hlt
  have c1 := c3_one pa
  have θ0 := h.θ
  have hk := h.hk
  have el := h.el
  have hm : (1 : ℝ) ≤ pa.m := by have := h.hm; exact_mod_cast (by omega)
  let i0 : Fin pa.k := ⟨0, hk⟩
  calc _ ≤ (sc.PO pa).E fun ω => (∑ s : Fin pa.S, ind ((s : ℕ) ∈ tok) *
          sc.rho.E fun ρ => ind (sc.badTok (sc.St pa tok s) s ω ρ)) + 1 / pa.el * sc.rΦ tok n pa.k0 ω := by
        refine Law.E_mono _ fun ω => ?_
        refine le_trans (b := sc.rho.E fun ρ => (∑ s : Fin pa.S, ind ((s : ℕ) ∈ tok) *
          ind (sc.badTok (sc.St pa tok s) s ω ρ)) + 1 / pa.el * ∑ a ∈ univ ×ˢ Mk X pa,
            ind (∃ τ, sc.RTok tok ω n τ a.2 pa.k0 ∧ TTokCov τ a.1) * (sc.wt ω a.2 *
              (ind (tTokblk a.1 i0 ≠ ∅ ∧ ∀ i ≠ i0, tTokblk a.1 i = ∅) *
                ind (sc.good ω ρ ∧ tTokblk a.1 i0 ⊆ sc.W ω ρ)))) (Law.E_mono _ fun ρ => ?_) ?_
        · have nn : ∀ a ∈ univ ×ˢ Mk X pa, 0 ≤ ind (∃ τ, sc.RTok tok ω n τ a.2 pa.k0 ∧ TTokCov τ a.1) *
              (sc.wt ω a.2 * (ind (tTokblk a.1 i0 ≠ ∅ ∧ ∀ i ≠ i0, tTokblk a.1 i = ∅) *
                ind (sc.good ω ρ ∧ tTokblk a.1 i0 ⊆ sc.W ω ρ))) := fun _ _ => mul_nonneg (ind_nonneg _)
            (mul_nonneg (wt0 _ _) (mul_nonneg (ind_nonneg _) (ind_nonneg _)))
          have n0 := mul_nonneg (show 0 ≤ 1 / pa.el by positivity) (sum_nonneg nn)
          simp only [← ind_and' (_ ∈ tok)]
          by_cases hb : ∃ s ∈ (univ : Finset (Fin pa.S)), (s : ℕ) ∈ tok ∧ sc.badTok (sc.St pa tok s) s ω ρ
          · exact (ind_le_sum_ind _ _ fun _ => hb).trans (le_add_of_nonneg_right n0)
          refine le_trans ?_ (le_add_of_nonneg_left (sum_nonneg fun _ _ => ind_nonneg _))
          by_cases H : sc.good ω ρ ∧ ¬ sc.W ω ρ ⊆ (sc.St pa tok n).O ω ((sc.St pa tok n).pi ω (sc.W ω ρ))
          swap
          · rw [ind_neg H]; exact n0
          obtain ⟨τ, ms, a0, a1, a2, a3, a4⟩ := replay_predicts h had hn hc hlt ω ρ H.1 H.2
            fun s a b => hb ⟨s, mem_univ _, a, b⟩
          have e0 : tTokblk (fun x => if x ∈ τ.biUnion id then some i0 else none) i0 = τ.biUnion id := by
            ext x; simp only [tTokblk, mem_filter, mem_univ, true_and]; split_ifs with q <;> simp only [q, reduceCtorEq]
          rw [ind_pos H, one_div_mul_eq_div, one_le_div el]
          refine le_trans ?_ (single_le_sum nn (a := (fun x => if x ∈ τ.biUnion id then some i0 else none, ms))
            (by simp [a0]))
          rw [ind_pos, ind_pos, ind_pos]
          · simpa using a4
          · exact ⟨H.1, by simp only [e0]; exact a3⟩
          · refine ⟨by simp only [e0]; exact a2, fun i hi => filter_eq_empty_iff.2 fun x _ => ?_⟩
            simp only
            split_ifs
            · exact fun q => hi (Option.some_inj.1 q).symm
            · simp
          · refine ⟨τ, a1, fun x => ?_, fun U hU => ⟨i0, fun x hx => if_pos (mem_biUnion.2 ⟨U, hU, hx⟩)⟩⟩
            simp only; split_ifs with q <;> simp only [q, ne_eq, reduceCtorEq, not_false_iff, not_true]
        · simp only [Law.E_add, Law.E_sum, Law.E_mul, rΦ]
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ?_ (wt0 _ _)) (ind_nonneg _)) (by positivity))
          by_cases q : tTokblk a.1 i0 ≠ ∅ ∧ ∀ i ≠ i0, tTokblk a.1 i = ∅
          · rw [ind_pos q, pool_weight_prod, prod_eq_single i0 (fun i _ hi => by rw [q.2 i hi]; exact if_pos rfl)
              (by simp), pool_weight, if_neg q.1]
            exact mul_le_mul_of_nonneg_right hm (Law.E_nonneg _ fun _ => ind_nonneg _)
          · rw [ind_neg q, zero_mul]; exact pool_weight_prod_nonneg _ _
    _ ≤ _ := by
        simp only [Law.E_add, Law.E_sum, Law.E_mul]
        refine add_le_add le_rfl (mul_le_mul ?_ ((rΦ_mean h had n hn _).trans ?_) (Law.E_nonneg _ (rΦ0 _ _))
          (by positivity))
        · obtain ⟨a1, a2, -⟩ := h.had had
          have v1 : (1 : ℝ) ≤ pa.v := by exact_mod_cast h.hv
          have t1 : (1 : ℝ) ≤ pa.t + pa.u := by exact_mod_cast (by omega : 1 ≤ pa.t + pa.u)
          exact div_le_div_of_nonneg_right (one_le_pow₀ (one_le_mul_of_one_le_of_one_le v1 t1)) el.le
        · have K0 : 0 ≤ tTokK pa := by unfold tTokK tTokK0; positivity
          rw [cover_token_count, filter_true_of_mem hlt, hc,
            show pa.c3 ^ pa.k = (pa.c3 ^ 2) ^ pa.k0 by rw [← pow_mul, ← h.hk0], ← mul_pow, ← mul_assoc]
          refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
            (le_trans ?_ (cover_const_bound h)) θ0.le) _
          have : (6 : ℝ) ≤ pa.c3 := le_trans (le_add_of_nonneg_left (by positivity)) (c3_ge h)
          rw [pow_succ _ 2, mul_assoc]; gcongr
end Scheme
end PlainSigFloors
