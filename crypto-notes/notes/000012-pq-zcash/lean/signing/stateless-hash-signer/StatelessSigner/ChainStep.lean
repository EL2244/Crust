import StatelessSigner.CoverStep
/-! The chain step of the forgery reduction: hybrids, UD hops, PRE. -/
set_option linter.unusedSectionVars false
open Finset BigOperators Classical
namespace HashSigs.MarkingChances
open RandomFunctionGame (Ty)
/-- Counter words that a search does not try, and an order in which to fill the table. -/
structure Skip {Ad Sec Val Out Tw Γ : Type} {A : Abs Ad Sec Val Out} (X : Ext A Tw Γ) where
  skip : (Ad → Out) → Ad → Prop
  rk : Ad → ℕ
  rk_kids : ∀ T T', .inl T' ∈ A.kids T → rk T' < rk T
  dgt_dep : ∀ V V' T c p, X.ch T = some (c, p) → (∀ T', rk T' < rk T → V T' = V' T') → X.dgt V c = X.dgt V' c
  skip_4 : ∀ V T, skip V T → X.is4 (X.tw T)
  skip_dep : ∀ V V' T, (∀ T', rk T' < rk T → V T' = V' T') → skip V T = skip V' T
  dgt_skip : ∀ V V', (∀ T, ¬ skip V T → V' T = V T) → X.dgt V' = X.dgt V
namespace Setup
variable {t : Ty} {Tw Γ Sig C : Type} (Z : Setup t Tw Γ Sig C) (u : t.U)
def a (W : t.Ad → t.Val) (c : t.Sec) : ℕ := Z.X.dgt (Z.V W) c
/-- In hybrid q a chain with digit a starts at this position. -/
def stn (q a : ℕ) : ℕ := min Z.X.w (max q (a + 1))
/-- Equations of hybrid q; the first step of chain c gives first c T. -/
def Eqs (q : ℕ) (p : t.P) (S : t.Sec → t.Val) (first : t.Sec → t.Ad → t.Val) (W : t.Ad → t.Val) : Prop :=
  ∀ T, (Z.X.ch T = none → W T = Z.th p T (Z.msg W S T)) ∧ ∀ c i, Z.X.ch T = some (c, i) →
    (i + 1 = Z.stn q (Z.a W c) → W T = first c T) ∧
    (i + 1 < Z.stn q (Z.a W c) → W T = Z.th p T [W (Z.X.cadr c (i + 1))])
def Hyb (q : ℕ) (p : t.P) (S : t.Sec → t.Val) (W : t.Ad → t.Val) : Prop :=
  Z.Eqs q p S (fun c T => Z.th p T [S c]) W
theorem ch_cadr {c i} (h : ¬ Z.A.isF c) (hi : i < Z.X.w) : Z.X.ch (Z.X.cadr c i) = some (c, i) :=
  (Z.X.ch_iff _ _ _).2 ⟨h, hi, rfl⟩
theorem rk_next {T c i} (h : Z.X.ch T = some (c, i)) (hi : i + 1 < Z.X.w) :
    Z.X.rk (Z.X.cadr c (i + 1)) < Z.X.rk T := Z.X.rk_kids _ _ (by simp [Z.X.kids_ch _ _ _ h, hi])
theorem a_dep {W W' T c i} (h : Z.X.ch T = some (c, i))
    (g : ∀ T', Z.X.ch T' = none → Z.X.rk T' < Z.X.rk T → W T' = W' T') : Z.a W c = Z.a W' c :=
  Z.X.dgt_dep _ _ _ _ _ h fun T' x y => by simp only [V, g T' x y]
theorem hyb_unique {q p S W W'} (h : Z.Hyb q p S W) (h' : Z.Hyb q p S W') (T)
    (hl : ∀ c i, Z.X.ch T = some (c, i) → i < Z.stn q (Z.a W c)) : W T = W' T := by
  induction' hr : Z.X.rk T using Nat.strong_induction_on with r ih generalizing T
  subst hr
  cases hc : Z.X.ch T with
  | none =>
    rw [(h T).1 hc, (h' T).1 hc, Z.msg_congr' (W' := W')]
    intro T' hT
    refine ih _ (Z.X.rk_kids _ _ hT) T' (fun c i e => ?_) rfl
    have := (Z.X.kids_nch T hc).1 _ _ _ hT e
    have := ((Z.X.ch_iff _ _ _).1 e).2.1
    unfold stn; omega
  | some x =>
    obtain ⟨c, i⟩ := x
    have ea : Z.a W c = Z.a W' c := Z.a_dep hc fun T' x y => ih _ y T' (by simp [x]) rfl
    have := hl c i hc
    rcases Nat.lt_or_ge (i + 1) (Z.stn q (Z.a W c)) with g | g
    · have gw : i + 1 < Z.X.w := by unfold stn at g; omega
      rw [((h T).2 c i hc).2 g, ((h' T).2 c i hc).2 (ea ▸ g), ih _ (Z.rk_next hc gw) _ _ rfl]
      intro c' i' e
      rw [Z.ch_cadr ((Z.X.ch_iff _ _ _).1 hc).1 gw] at e; cases e; exact g
    · rw [((h T).2 c i hc).1 (by omega), ((h' T).2 c i hc).1 (by rw [← ea]; omega)]
theorem hyb_a {q p S W W'} (h : Z.Hyb q p S W) (h' : Z.Hyb q p S W') (hw : 0 < Z.X.w) {c}
    (hc : ¬ Z.A.isF c) : Z.a W c = Z.a W' c :=
  Z.a_dep (Z.ch_cadr hc hw) fun T' x _ => Z.hyb_unique h h' T' (by simp [x])
theorem hyb_pub {q p S W W'} (h : Z.Hyb q p S W) (h' : Z.Hyb q p S W') (T)
    (hT : ¬ Z.A.hid (Z.V W) (.inl T)) : W' T = W T := by
  refine (Z.hyb_unique h h' T fun c i e => ?_).symm
  have := ((Z.X.ch_iff _ _ _).1 e).2.1
  have : ¬ Z.a W c < i := fun g => hT ((Z.X.hid_inl _ _).2 ⟨c, i, e, g⟩)
  unfold stn; omega
theorem hyb_tb (p S) : Z.Hyb Z.X.w p S (Z.tb p S) := by
  refine fun T => ⟨fun _ => Z.tb_eq _ _ _, fun c i e => ⟨fun g => ?_, fun g => ?_⟩⟩
  · have : ¬ i + 1 < Z.X.w := by unfold stn at g; omega
    rw [tb_eq]; simp [msg, Graph.msg, Z.X.kids_ch _ _ _ e, this, Graph.cell]
  · have : i + 1 < Z.X.w := by unfold stn at g; omega
    rw [tb_eq]; simp [msg, Graph.msg, Z.X.kids_ch _ _ _ e, this, cell_V]
variable {D : Type} (G : Z.Play D)
/-- Edge at a chain. -/
def CE (d : D) (p : t.P) (W : t.Ad → t.Val) (S : t.Sec → t.Val) : Prop := ∃ x, Z.chainAt (G.tf d p W S) p W x
theorem chainAt_congr (l p) {W W'} (hW : ∀ T, ¬ Z.A.hid (Z.V W) (.inl T) → W' T = W T) :
    Z.chainAt l p W' = Z.chainAt l p W := by
  funext x
  unfold chainAt Abs.chainEdge
  simp only [Z.hid_V hW]
  apply propext; refine and_congr_right fun _ => and_congr_left fun g => ?_
  rw [hW _ g.1]
/-- Public values decide Edge at a chain. -/
theorem CE_congr (d p) {W W' S S'} (hW : ∀ T, ¬ Z.A.hid (Z.V W) (.inl T) → W' T = W T)
    (hS : ∀ s, Z.A.isF s ∨ ¬ Z.A.hid (Z.V W) (.inr s) → S' s = S s) : Z.CE G d p W' S' = Z.CE G d p W S := by
  unfold CE
  rw [(G.inv d p W W' S S' hW fun s h => hS s (h.symm.imp_left (G.op_F _ _ _ _ _))).1, Z.chainAt_congr _ _ hW]

variable [Fintype t.P] [Fintype t.Ad] [Fintype t.Sec] [Fintype t.Val] [Fintype Tw] [Inhabited t.Val]
  [Fintype D] (Y : Skip Z.X)
/-- One step of a first stage: chains whose digit is below b take their first step from the
challenge oracle, all else comes from the collection oracle. -/
noncomputable def stC (q b : ℕ) (S : t.Sec → t.Val) (W : t.Ad → t.Val) (T : t.Ad) :
    SQ Tw Unit (List t.Val × Γ) ⊕ t.Val :=
  match Z.X.ch T with
  | none => if Y.skip (Z.V W) T then .inr default else .inl (.coll (Z.X.tw T) (Z.msg W S T, Z.X.ctr T))
  | some (c, i) =>
    if i + 1 = Z.stn q (Z.a W c) then
      if Z.a W c < b then .inl (.chal (Z.X.tw T) ()) else .inl (.coll (Z.X.tw T) (Z.emb (S c)))
    else if i + 1 < Z.stn q (Z.a W c) then .inl (.coll (Z.X.tw T) (Z.emb (W (Z.X.cadr c (i + 1)))))
    else .inr default
noncomputable def askC (q b : ℕ) (S : t.Sec → t.Val) := fill (Z.stC Y q b S) (ord Y.rk) fun _ => default
theorem askC_spec (q b S o) :
    (∀ T, (Z.askC Y q b S).eval o T = (Z.stC Y q b S ((Z.askC Y q b S).eval o) T).elim o id) ∧
    (Z.askC Y q b S).qs o = (ord Y.rk).filterMap fun T => (Z.stC Y q b S ((Z.askC Y q b S).eval o) T).getLeft? := by
  have := fill_spec (Z.stC Y q b S) o Y.rk (by
    intro W W' T h; unfold stC
    cases hc : Z.X.ch T with
    | none => simp only; rw [Z.msg_congr' fun T' hT => h _ (Y.rk_kids _ _ hT),
        Y.skip_dep (Z.V W) (Z.V W') T fun T' y => by simp only [V, h T' y]]
    | some x =>
      obtain ⟨c, i⟩ := x
      simp only [← show Z.a W c = Z.a W' c from Y.dgt_dep _ _ _ _ _ hc fun T' y => by simp only [V, h T' y]]
      split_ifs with g1 g2 g3 <;> try rfl
      have : i + 1 < Z.X.w := by unfold stn at g3; omega
      rw [h _ (Y.rk_kids _ _ (by simp [Z.X.kids_ch _ _ _ hc, this]))])
    _ (ord_nodup _) (ord_sorted _) fun _ => default
  exact ⟨fun T => this.2.1 T (ord_mem _ _), this.2.2⟩
theorem askC_valid (q b S o) : valid (Fintype.card t.Ad) ((Z.askC Y q b S).qs o) := by
  rw [(Z.askC_spec Y q b S o).2, ← ord_length Y.rk]
  apply valid_map _ (ord_nodup _) _ Z.X.tw
  · intro T τ x h; unfold stC at h
    cases hc : Z.X.ch T with
    | none => simp only [hc] at h; split_ifs at h <;> simp at h
    | some y =>
      refine ⟨?_, fun j _ e => Z.tw_inj (Z.X.ch_not4 _ _ hc) e⟩
      simp only [hc] at h; split_ifs at h <;> simp at h; exact h.symm
  · intro T τ x h; unfold stC at h
    cases hc : Z.X.ch T with
    | none => simp only [hc] at h; split_ifs at h <;> simp at h; exact h.1.symm
    | some y => simp only [hc] at h; split_ifs at h <;> simp at h <;> exact h.1.symm
/-- The first stage asks at most once for each address that the searches do not skip. -/
theorem askC_count (q b S o) : ((Z.askC Y q b S).qs o).length ≤
    (univ.filter fun T => ¬ Y.skip (Z.V ((Z.askC Y q b S).eval o)) T).card := by
  rw [(Z.askC_spec Y q b S o).2, List.length_filterMap_eq_countP, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((ord_nodup _).filter _)]
  refine card_le_card fun T h => mem_filter.2 ⟨mem_univ _, fun g => ?_⟩
  cases hc : Z.X.ch T with
  | none => simp [stC, hc, g] at h
  | some y => exact Z.X.ch_not4 _ _ hc (Y.skip_4 _ _ g)
/-- The second stage knows P and adds the digests that were skipped. -/
noncomputable def cp (p : t.P) (S : t.Sec → t.Val) (W : t.Ad → t.Val) (T : t.Ad) : t.Val :=
  if Y.skip (Z.V W) T then Z.th p T (Z.msg W S T) else W T
theorem cp_not4 (p S W) {T} (h : ¬ Z.X.is4 (Z.X.tw T)) : Z.cp Y p S W T = W T :=
  if_neg fun g => h (Y.skip_4 _ _ g)
theorem cp_a (p S W) : Z.a (Z.cp Y p S W) = Z.a W :=
  Y.dgt_skip _ _ fun T h => by simp only [V, cp]; rw [if_neg h]
noncomputable def ev (q b : ℕ) (p : t.P) (S : t.Sec → t.Val) (y : Tw → t.Val) :=
  Z.cp Y p S ((Z.askC Y q b S).eval (orc (fun τ _ => y τ) (Z.Th p)))
theorem askC_eqs (q b p S) (y : Tw → t.Val) :
    Z.Eqs q p S (fun c T => if Z.a (Z.ev Y q b p S y) c < b then y (Z.X.tw T) else Z.th p T [S c])
      (Z.ev Y q b p S y) := by
  intro T
  have h := (Z.askC_spec Y q b S (orc (fun τ _ => y τ) (Z.Th p))).1 T
  unfold ev; rw [cp_a]
  generalize (Z.askC Y q b S).eval (orc (fun τ _ => y τ) (Z.Th p)) = W at h ⊢
  unfold stC at h
  refine ⟨fun hc => ?_, fun c i hc => ⟨fun g => ?_, fun g => ?_⟩⟩ <;> simp only [hc] at h
  · rw [Z.msg_congr' fun T' hT => Z.cp_not4 Y p S W (Z.X.kid_not4 _ _ hT)]
    unfold cp; split_ifs at h ⊢
    · rfl
    · rw [h]; exact Z.Th_adr _ _ _
  · rw [Z.cp_not4 Y _ _ _ (Z.X.ch_not4 _ _ hc), h, if_pos g]; simp only; split_ifs
    · rfl
    · exact Z.Th_emb _ (Z.X.ch_not4 _ _ hc) _
  · rw [Z.cp_not4 Y _ _ _ (Z.X.ch_not4 _ _ hc), Z.cp_not4 Y _ _ _ (Z.X.ch_not4 _ _
      (Z.ch_cadr ((Z.X.ch_iff _ _ _).1 hc).1 (by unfold stn at g; omega))), h, if_neg (by omega), if_pos g]
    exact Z.Th_emb _ (Z.X.ch_not4 _ _ hc) _
/-- The table of hybrid q. -/
noncomputable def hy (q : ℕ) (p : t.P) (S : t.Sec → t.Val) :=
  Z.ev Y q 0 p S fun _ => default
theorem hy_hyb (q p S) : Z.Hyb q p S (Z.hy Y q p S) := by
  simpa [Hyb, hy] using Z.askC_eqs Y q 0 p S fun _ => default
noncomputable def hp (q : ℕ) : ℝ :=
  pr fun ω : t.P × C3 t D => Z.CE G ω.2.1 ω.1 (Z.hy Y q ω.1 ω.2.2) ω.2.2
noncomputable def mx (b : ℕ) (pos : ℕ → ℕ) (W : t.Ad → t.Val) (S : t.Sec → t.Val) (x : Tw → t.Val) (c : t.Sec) :=
  if ¬ Z.A.isF c ∧ Z.a W c < b then x (Z.X.tw (Z.X.cadr c (pos (Z.a W c)))) else S c
theorem msg_mx {b pos W W' S x T} (h : Z.X.ch T = none) : Z.msg W' (Z.mx b pos W S x) T = Z.msg W' S T := by
  apply Graph.msg_congr; rintro (k | k) hk
  · rfl
  · simp [Graph.cell, mx, (Z.X.kids_nch T h).2 k hk]
theorem mixC (q b : ℕ) (pos : ℕ → ℕ) (hb : b ≤ Z.X.w) (hpos : ∀ a, pos a < Z.X.w)
    (Wf : t.P → (t.Sec → t.Val) → (Tw → t.Val) → t.Ad → t.Val)
    (hW : ∀ p S x, Z.Hyb q p (Z.mx b pos (Wf p S x) S x) (Wf p S x)) :
    pr (fun ω : (t.P × C3 t D) × (Tw → t.Val) =>
      Z.CE G ω.1.2.1 ω.1.1 (Wf ω.1.1 ω.1.2.2 ω.2) ω.1.2.2) = Z.hp G Y q := by
  have hw : 0 < Z.X.w := by have := hpos 0; omega
  have := pr_mix (C := t.P × D)
    (fun c s i => if ¬ Z.A.isF i ∧ Z.a (Z.hy Y q c.1 s) i < b then
      some (Z.X.tw (Z.X.cadr i (pos (Z.a (Z.hy Y q c.1 s) i)))) else none)
    (fun c s x => Z.mx b pos (Wf c.1 s x) s x) (by
      intro c s x i
      by_cases hF : Z.A.isF i
      · simp [mx, hF]
      · rw [← Z.hyb_a (hW c.1 s x) (Z.hy_hyb Y _ _ _) hw hF]
        unfold mx; split_ifs <;> rfl) (by
      intro c s i j k hi hj
      split_ifs at hi hj with g1 g2
      have e1 := Z.ch_cadr g1.1 (hpos (Z.a (Z.hy Y q c.1 s) i))
      have e2 := Z.ch_cadr g2.1 (hpos (Z.a (Z.hy Y q c.1 s) j))
      rw [Z.tw_inj (Z.X.ch_not4 _ _ e1) (Option.some.inj (hi.trans hj.symm)), e2] at e1
      cases e1; rfl)
    (fun c s => Z.CE G c.2 c.1 (Z.hy Y q c.1 s) s)
  rw [hp, ← pr_equiv (Equiv.prodAssoc _ _ _)]
  refine Eq.trans ?_ this
  rw [← pr_equiv ((Equiv.prodAssoc _ _ _).prodCongr (Equiv.refl _))]
  refine pr_congr fun ⟨⟨⟨p, c⟩, S⟩, x⟩ => ?_
  rw [Z.CE_congr G c p (W := Wf p S x) (S := S) (Z.hyb_pub (hW p S x) (Z.hy_hyb Y _ _ _))]
  · rfl
  · intro s hs; unfold mx; rw [if_neg]; rintro ⟨g1, g2⟩
    rcases hs with hs | hs
    · exact g1 hs
    · exact hs ((Z.X.hid_inr _ _).2 (Or.inr (lt_of_lt_of_le g2 hb)))
theorem mix_real (q b : ℕ) (hb : b ≤ Z.X.w) (hw : 0 < Z.X.w) :
    pr (fun ω : (t.P × C3 t D) × (Tw → t.Val) => Z.CE G ω.1.2.1 ω.1.1 (Z.ev Y q b ω.1.1 ω.1.2.2
      (fun τ => Z.Th ω.1.1 τ (Z.emb (ω.2 τ)))) ω.1.2.2) = Z.hp G Y q := by
  refine Z.mixC G Y q b (fun a => Z.stn q a - 1) hb (fun a => by unfold stn; omega)
    (fun p S x => Z.ev Y q b p S fun τ => Z.Th p τ (Z.emb (x τ))) fun p S x T => ?_
  obtain ⟨h1, h2⟩ := Z.askC_eqs Y q b p S (fun τ => Z.Th p τ (Z.emb (x τ))) T
  refine ⟨fun hc => by rw [Z.msg_mx hc]; exact h1 hc, fun c i hc => ⟨fun g => ?_, (h2 c i hc).2⟩⟩
  obtain ⟨f1, -, f3⟩ := (Z.X.ch_iff _ _ _).1 hc
  rw [(h2 c i hc).1 g]
  simp only [mx, f1, not_false_eq_true, true_and, ← g, Nat.add_sub_cancel, ← f3]
  split_ifs
  · exact Z.Th_emb _ (Z.X.ch_not4 _ _ hc) _
  · rfl
theorem mix_rand (q : ℕ) (hq : q < Z.X.w) :
    pr (fun ω : (t.P × C3 t D) × (Tw → t.Val) => Z.CE G ω.1.2.1 ω.1.1 (Z.ev Y (q + 1) q ω.1.1 ω.1.2.2
      ω.2) ω.1.2.2) = Z.hp G Y q := by
  refine Z.mixC G Y q q (fun _ => q) hq.le (fun _ => hq)
    (fun p S x => Z.ev Y (q + 1) q p S x) fun p S x T => ?_
  have h := Z.askC_eqs Y (q + 1) q p S x
  generalize Z.ev Y (q + 1) q p S x = W at h ⊢
  obtain ⟨h1, h2⟩ := h T
  refine ⟨fun hc => by rw [Z.msg_mx hc]; exact h1 hc, fun c i hc => ⟨fun g => ?_, fun g => ?_⟩⟩
  · obtain ⟨f1, -, f3⟩ := (Z.X.ch_iff _ _ _).1 hc
    simp only [mx, f1, not_false_eq_true, true_and]
    unfold stn at g
    split_ifs with k
    · have : i + 1 = q := by omega
      rw [(h2 c i hc).2 (by unfold stn; omega), this,
        ((h _).2 c q (Z.ch_cadr f1 hq)).1 (by unfold stn; omega)]
      simp only [if_pos k]
    · rw [(h2 c i hc).1 (by unfold stn; omega)]; simp only [if_neg k]
  · exact (h2 c i hc).2 (by unfold stn at g ⊢; omega)
/-- The distinguisher for the hop at position q. -/
noncomputable def redUd (q : ℕ) : Two (C3 t D) t.P Tw Unit (List t.Val × Γ) t.Val (t.Ad → t.Val) Prop where
  b1 c := Z.askC Y (q + 1) q c.2
  b2 c p W := Z.CE G c.1 p (Z.cp Y p c.2 W) c.2
noncomputable def redPre : Two (C3 t D) t.P Tw Unit (List t.Val × Γ) t.Val (t.Ad → t.Val) (Tw × t.Val) where
  b1 c := Z.askC Y 1 Z.X.w c.2
  b2 c p W := let x := (Z.pickC (G.tf c.1 p (Z.cp Y p c.2 W) c.2) p (Z.cp Y p c.2 W)).getD (Z.A.top, default)
    (Z.X.tw x.1, x.2)
theorem redUd_valid (q) : (Z.redUd G Y q).Valid (Fintype.card t.Ad) := fun _ o => Z.askC_valid Y _ _ _ o
theorem redPre_valid : (Z.redPre G Y).Valid (Fintype.card t.Ad) := fun _ o => Z.askC_valid Y _ _ _ o
theorem ud_hop (q : ℕ) (hq : q < Z.X.w) : Z.hp G Y (q + 1) ≤ Z.hp G Y q + ud Z.Th Z.emb (Z.redUd G Y q) := by
  have := le_abs_self (Z.hp G Y (q + 1) - Z.hp G Y q)
  nth_rewrite 2 [← Z.mix_real G Y (q + 1) q hq.le (by omega), ← Z.mix_rand G Y q hq] at this
  change _ ≤ ud Z.Th Z.emb (Z.redUd G Y q) at this
  linarith
theorem edge_pos {W T} (h : Z.A.chainEdge (Z.V W) T) :
    ∃ c, Z.X.ch T = some (c, Z.a W c) ∧ Z.a W c < Z.X.w := by
  obtain ⟨h1, k, h2, h3, h4⟩ := h
  cases hc : Z.X.ch T with
  | none =>
    exfalso
    rcases k with k | k
    · obtain ⟨c, i, e, g⟩ := (Z.X.hid_inl _ _).1 h3
      have := (Z.X.kids_nch T hc).1 _ _ _ h2 e; omega
    · exact h4 k rfl ((Z.X.kids_nch T hc).2 k h2)
  | some x =>
    obtain ⟨c, i⟩ := x
    obtain ⟨f1, f2, -⟩ := (Z.X.ch_iff _ _ _).1 hc
    have g : ¬ Z.a W c < i := fun g => h1 ((Z.X.hid_inl _ _).2 ⟨c, i, hc, g⟩)
    rw [Z.X.kids_ch _ _ _ hc, List.mem_singleton] at h2
    have : Z.a W c = i := by
      split_ifs at h2 with j <;> subst h2
      · obtain ⟨c', i', e, g'⟩ := (Z.X.hid_inl _ _).1 h3
        rw [Z.ch_cadr f1 j] at e; cases e; unfold a at g ⊢; omega
      · have := ((Z.X.hid_inr _ _).1 h3).resolve_left f1; unfold a at g ⊢; omega
    exact ⟨c, by rw [this], by omega⟩
theorem pre_le (hw : 0 < Z.X.w) : Z.hp G Y 1 ≤ pre Z.Th Z.emb (Z.redPre G Y) := by
  rw [← Z.mix_real G Y 1 Z.X.w le_rfl hw]
  refine pr_mono fun ω h => ?_
  obtain ⟨x, hx⟩ := Z.pickC_some h
  obtain ⟨-, h2, h3⟩ := pick_spec hx
  obtain ⟨c, e, g⟩ := Z.edge_pos h3
  have k := ((Z.askC_eqs Y 1 Z.X.w ω.1.1 ω.1.2.2 (fun τ => Z.Th ω.1.1 τ (Z.emb (ω.2 τ))) x.1).2 c _ e).1
    (by unfold stn; omega)
  unfold ev at *
  simp only [redPre, hx, Option.getD_some, cp_a] at *
  refine ⟨?_, ?_⟩
  · rw [(Z.askC_spec Y _ _ _ _).2, List.mem_filterMap]
    refine ⟨x.1, ord_mem _ _, ?_⟩
    unfold stC; simp only [e]; rw [if_pos (by unfold stn; omega), if_pos g]; rfl
  · rw [Z.Th_emb _ (Z.X.ch_not4 _ _ e), h2, k]; simp only [if_pos g]
/-- The chain step. -/
theorem chain_le (hw : 0 < Z.X.w) : pr (fun ω : t.P × C3 t D => Z.CE G ω.2.1 ω.1 (Z.tb ω.1 ω.2.2) ω.2.2) ≤
    ∑ q ∈ Ico 1 Z.X.w, ud Z.Th Z.emb (Z.redUd G Y q) + pre Z.Th Z.emb (Z.redPre G Y) := by
  have e : pr (fun ω : t.P × C3 t D => Z.CE G ω.2.1 ω.1 (Z.tb ω.1 ω.2.2) ω.2.2) = Z.hp G Y Z.X.w :=
    pr_congr fun ω => by
      rw [Z.CE_congr G _ _ (Z.hyb_pub (Z.hyb_tb _ _) (Z.hy_hyb Y _ _ _)) fun _ _ => rfl]
  have : ∀ q, 1 ≤ q → q ≤ Z.X.w → Z.hp G Y q ≤ ∑ q ∈ Ico 1 q, ud Z.Th Z.emb (Z.redUd G Y q) + Z.hp G Y 1 := by
    intro q h1 h2
    induction q, h1 using Nat.le_induction with
    | base => simp
    | succ q h ih => rw [sum_Ico_succ_top h]; linarith [Z.ud_hop G Y q h2, ih (by omega)]
  linarith [this _ hw le_rfl, Z.pre_le G Y hw]
end Setup
end HashSigs.MarkingChances
