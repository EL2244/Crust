import StatelessSigner.SharedRealSteps
/-! For win_bound: any step widths. A value of position i is wd i of a uniform word. -/
set_option linter.unusedSectionVars false
open Finset BigOperators Classical
namespace HashSigs.MarkingChances
open RandomFunctionGame (Ty)
section
variable {C P Tw Msg Val St X : Type} [Fintype C] [Fintype P] [Fintype Tw] [Fintype X] (Th : P → Tw → Msg → Val)
/-- SM-UD for a member with inputs emb x and uniform outputs rnd x. -/
noncomputable def udW (emb : X → Msg) (rnd : X → Val) (B : Two C P Tw Unit Msg Val St Prop) : ℝ :=
  |pr (fun ω : (P × C) × (Tw → X) => B.b2 ω.1.2 ω.1.1 ((B.b1 ω.1.2).eval
      (orc (fun τ _ => Th ω.1.1 τ (emb (ω.2 τ))) (Th ω.1.1)))) -
   pr (fun ω : (P × C) × (Tw → X) => B.b2 ω.1.2 ω.1.1 ((B.b1 ω.1.2).eval
      (orc (fun τ _ => rnd (ω.2 τ)) (Th ω.1.1))))|
def SPW (emb : X → Msg) (p : P) (τ : Tw) (x : X) : Prop := ∃ x', emb x' ≠ emb x ∧ Th p τ (emb x') = Th p τ (emb x)
/-- SM-DSPR for a member with inputs emb x. -/
noncomputable def dsprW (emb : X → Msg) (B : Two C P Tw Msg Msg Val St ((Tw × X) × Prop)) : ℝ :=
  let r := fun ω : P × C => B.b2 ω.2 ω.1 ((B.b1 ω.2).eval (orc (Th ω.1) (Th ω.1)))
  max 0 (pr (fun ω => SPW Th emb ω.1 (r ω).1.1 (r ω).1.2 ↔ (r ω).2) -
    pr fun ω => SPW Th emb ω.1 (r ω).1.1 (r ω).1.2)
/-- An output with bit 0 names a challenge. (With bit 1 the name does not change the advantage.) -/
def Two.Names0 (emb : X → Msg) (B : Two C P Tw Msg Msg Val St ((Tw × X) × Prop)) : Prop :=
  ∀ c p o, let r := B.b2 c p ((B.b1 c).eval o); ¬ r.2 → .chal r.1.1 (emb r.1.2) ∈ (B.b1 c).qs o
end
namespace Setup
variable {t : Ty} {Tw Γ Sig C Raw D : Type} (Z : Setup t Tw Γ Sig C) (wd : ℕ → Raw → t.Val) (G : Z.Play D)
/-- FORS secrets have the width of position 1, starts that of position w. -/
noncomputable def msE (s : t.Sec) : Raw → t.Val := if Z.A.isF s then wd 1 else wd Z.X.w
def posn (T : t.Ad) : ℕ := ((Z.X.ch T).map Prod.snd).getD 0
def HybE (q : ℕ) (p : t.P) (r : t.Sec → Raw) (W : t.Ad → t.Val) : Prop :=
  Z.Eqs q p (sec (Z.msE wd) r) (fun c T => Z.th p T [wd (Z.posn T + 1) (r c)]) W
theorem eqs_unique {q p S f W W'} (h : Z.Eqs q p S f W) (h' : Z.Eqs q p S f W') (T)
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
theorem eqs_a {q p S f W W'} (h : Z.Eqs q p S f W) (h' : Z.Eqs q p S f W') (hw : 0 < Z.X.w) {c}
    (hc : ¬ Z.A.isF c) : Z.a W c = Z.a W' c :=
  Z.a_dep (Z.ch_cadr hc hw) fun T' x _ => Z.eqs_unique h h' T' (by simp [x])
theorem eqs_pub {q p S f W W'} (h : Z.Eqs q p S f W) (h' : Z.Eqs q p S f W') (T)
    (hT : ¬ Z.A.hid (Z.V W) (.inl T)) : W' T = W T := by
  refine (Z.eqs_unique h h' T fun c i e => ?_).symm
  have := ((Z.X.ch_iff _ _ _).1 e).2.1
  have : ¬ Z.a W c < i := fun g => hT ((Z.X.hid_inl _ _).2 ⟨c, i, e, g⟩)
  unfold stn; omega
/-- The member of the edge over s. -/
noncomputable def cls (W : t.Ad → t.Val) (s : t.Sec) : ℕ := if Z.A.isF s then 0 else Z.a W s
/-- M_T at the edge over s in hybrid q. -/
noncomputable def mE (q : ℕ) (W : t.Ad → t.Val) (r : t.Sec → Raw) (s : t.Sec) : t.Val :=
  if ¬ Z.A.isF s ∧ Z.a W s + 1 < Z.stn q (Z.a W s) then W (Z.X.cadr s (Z.a W s + 1)) else wd (Z.cls W s + 1) (r s)
noncomputable def pkE (d : D) (p : t.P) (W : t.Ad → t.Val) (r : t.Sec → Raw) :=
  Z.pickE (G.tf d p W (sec (Z.msE wd) r)) (G.op d p W (sec (Z.msE wd) r)) p W
/-- Edge, with R the equality or its negation. -/
def Ev (R : t.Val → t.Val → Prop) (q : ℕ) (d : D) (p : t.P) (W : t.Ad → t.Val) (r : t.Sec → Raw) : Prop :=
  ∃ x, Z.pkE wd G d p W r = some x ∧ R x.2 (Z.mE wd q W r x.1)
theorem pkE_congr (d p) {W W' r r'} (hW : ∀ T, ¬ Z.A.hid (Z.V W) (.inl T) → W' T = W T)
    (hS : ∀ s, ¬ Z.A.hid (Z.V W) (.inr s) ∨ G.op d p W (sec (Z.msE wd) r) s → r' s = r s) :
    Z.pkE wd G d p W' r' = Z.pkE wd G d p W r := by
  have k := G.inv d p W W' (sec (Z.msE wd) r) (sec (Z.msE wd) r') hW fun s h => by simp only [sec, hS s h]
  simp only [pkE, pickE, k.1, k.2, Z.edgeAt_congr _ _ _ hW]
theorem mE_hyb {q p r W W'} (h : Z.HybE wd q p r W) (h' : Z.HybE wd q p r W') (hw : 0 < Z.X.w) (s) :
    Z.mE wd q W' r s = Z.mE wd q W r s := by
  by_cases f : Z.A.isF s
  · simp [mE, cls, f]
  · simp only [mE, cls, ← Z.eqs_a h h' hw f]
    split_ifs with g
    · refine (Z.eqs_unique h h' _ fun c i e => ?_).symm
      rw [Z.ch_cadr f (by have := g.2; unfold stn at this; omega)] at e; cases e; exact g.2
    · rfl
theorem hybE_tb (p r) : Z.HybE wd Z.X.w p r (Z.tb p (sec (Z.msE wd) r)) := fun T =>
  ⟨(Z.hyb_tb p _ T).1, fun c i e => ⟨fun g => by
    have : i + 1 = Z.X.w := by unfold stn at g; omega
    rw [((Z.hyb_tb p _ T).2 c i e).1 g]
    simp [sec, msE, ((Z.X.ch_iff _ _ _).1 e).1, posn, e, this], ((Z.hyb_tb p _ T).2 c i e).2⟩⟩
theorem msg_mE {W r s} (h : Z.A.hid (Z.V W) (.inr s)) :
    Z.msg W (sec (Z.msE wd) r) (Z.eadr W s) = [Z.mE wd Z.X.w W r s] := by
  rcases Z.eadr_cases h with ⟨a, b⟩ | ⟨a, c, b⟩
  · rw [b, Z.msg_leaf _ _ a]; simp [mE, cls, a, sec, msE]
  · have : Z.stn Z.X.w (Z.a W s) = Z.X.w := by unfold stn; omega
    simp only [b, msg, Graph.msg, Z.X.kids_ch _ _ _ (Z.ch_cadr a c), mE, cls, a, this]
    by_cases g : Z.a W s + 1 < Z.X.w
    · simp [g, cell_V]
    · simp [g, Graph.cell, sec, msE, a, show Z.a W s + 1 = Z.X.w by omega]

variable [Fintype t.P] [Fintype t.Ad] [Fintype t.Sec] [Fintype t.Val] [Fintype Tw] [Inhabited t.Val]
  [Fintype D] [Fintype Raw] [Nonempty Raw] (Y : Skip Z.X)
section
variable {X : Type} (q : ℕ) (mk : List t.Val × Γ → X) (cC : ℕ → Prop) (cL : Prop) (r : t.Sec → Raw)
/-- A first stage. Challenges: first steps of chains with a digit in cC, and FORS leaves if cL. -/
noncomputable def stE (W : t.Ad → t.Val) (T : t.Ad) : SQ Tw X (List t.Val × Γ) ⊕ t.Val :=
  match Z.X.ch T with
  | none => if Y.skip (Z.V W) T then .inr default
    else if cL ∧ ∃ s, Z.A.isF s ∧ T = Z.A.leaf s then
      .inl (.chal (Z.X.tw T) (mk (Z.msg W (sec (Z.msE wd) r) T, Z.X.ctr T)))
    else .inl (.coll (Z.X.tw T) (Z.msg W (sec (Z.msE wd) r) T, Z.X.ctr T))
  | some (c, i) =>
    if i + 1 = Z.stn q (Z.a W c) then
      if cC (Z.a W c) then .inl (.chal (Z.X.tw T) (mk (Z.emb (wd (i + 1) (r c)))))
      else .inl (.coll (Z.X.tw T) (Z.emb (wd (i + 1) (r c))))
    else if i + 1 < Z.stn q (Z.a W c) then .inl (.coll (Z.X.tw T) (Z.emb (W (Z.X.cadr c (i + 1)))))
    else .inr default
noncomputable def askE := fill (Z.stE wd Y q mk cC cL r) (ord Y.rk) fun _ => default
theorem askE_spec (o) :
    (∀ T, (Z.askE wd Y q mk cC cL r).eval o T =
      (Z.stE wd Y q mk cC cL r ((Z.askE wd Y q mk cC cL r).eval o) T).elim o id) ∧
    (Z.askE wd Y q mk cC cL r).qs o = (ord Y.rk).filterMap fun T =>
      (Z.stE wd Y q mk cC cL r ((Z.askE wd Y q mk cC cL r).eval o) T).getLeft? := by
  have := fill_spec (Z.stE wd Y q mk cC cL r) o Y.rk (by
    intro W W' T h; unfold stE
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
theorem askE_valid (o) : valid (Fintype.card t.Ad) ((Z.askE wd Y q mk cC cL r).qs o) := by
  rw [(Z.askE_spec wd Y q mk cC cL r o).2, ← ord_length Y.rk]
  apply valid_map _ (ord_nodup _) _ Z.X.tw
  · intro T τ x h; unfold stE at h
    cases hc : Z.X.ch T with
    | none =>
      simp only [hc] at h; split_ifs at h with g1 g2 <;> simp at h
      obtain ⟨_, s, a, rfl⟩ := g2
      exact ⟨h.1.symm, fun j _ e => Z.tw_inj (Z.X.leaf_not4 _ a) e⟩
    | some y =>
      refine ⟨?_, fun j _ e => Z.tw_inj (Z.X.ch_not4 _ _ hc) e⟩
      simp only [hc] at h; split_ifs at h <;> simp at h; exact h.1.symm
  · intro T τ x h; unfold stE at h
    cases hc : Z.X.ch T with
    | none => simp only [hc] at h; split_ifs at h <;> simp at h; exact h.1.symm
    | some y => simp only [hc] at h; split_ifs at h <;> simp at h <;> exact h.1.symm
noncomputable def evE (p : t.P) (ch : Tw → X → t.Val) :=
  Z.cp Y p (sec (Z.msE wd) r) ((Z.askE wd Y q mk cC cL r).eval (orc ch (Z.Th p)))
theorem askE_eqs (p ch) (hL : cL → ∀ τ M, ch τ (mk M) = Z.Th p τ M) :
    Z.Eqs q p (sec (Z.msE wd) r) (fun c T => if cC (Z.a (Z.evE wd Y q mk cC cL r p ch) c) then
      ch (Z.X.tw T) (mk (Z.emb (wd (Z.posn T + 1) (r c)))) else Z.th p T [wd (Z.posn T + 1) (r c)])
      (Z.evE wd Y q mk cC cL r p ch) := by
  intro T
  have h := (Z.askE_spec wd Y q mk cC cL r (orc ch (Z.Th p))).1 T
  unfold evE; rw [cp_a]
  generalize (Z.askE wd Y q mk cC cL r).eval (orc ch (Z.Th p)) = W at h ⊢
  unfold stE at h
  refine ⟨fun hc => ?_, fun c i hc => ⟨fun g => ?_, fun g => ?_⟩⟩ <;> simp only [hc] at h
  · rw [Z.msg_congr' fun T' hT => Z.cp_not4 Y p _ W (Z.X.kid_not4 _ _ hT)]
    unfold cp; split_ifs at h ⊢ with g1 g2
    · rfl
    · rw [h]; exact (hL g2.1 _ _).trans (Z.Th_adr _ _ _)
    · rw [h]; exact Z.Th_adr _ _ _
  · rw [Z.cp_not4 Y _ _ _ (Z.X.ch_not4 _ _ hc), h, if_pos g]; simp only [posn, hc]; split_ifs
    · rfl
    · exact Z.Th_emb _ (Z.X.ch_not4 _ _ hc) _
  · rw [Z.cp_not4 Y _ _ _ (Z.X.ch_not4 _ _ hc), Z.cp_not4 Y _ _ _ (Z.X.ch_not4 _ _
      (Z.ch_cadr ((Z.X.ch_iff _ _ _).1 hc).1 (by unfold stn at g; omega))), h, if_neg (by omega), if_pos g]
    exact Z.Th_emb _ (Z.X.ch_not4 _ _ hc) _
end
noncomputable def hyE (q : ℕ) (p : t.P) (r : t.Sec → Raw) :=
  Z.evE wd Y q (fun _ => ()) (fun _ => False) False r p fun _ _ => default
theorem hyE_hyb (q p r) : Z.HybE wd q p r (Z.hyE wd Y q p r) := by
  simpa [HybE, hyE] using Z.askE_eqs wd Y q (fun _ => ()) (fun _ => False) False r p (fun _ _ => default) False.elim
variable (R : t.Val → t.Val → Prop)
noncomputable def hpE (q : ℕ) : ℝ :=
  pr fun ω : (t.P × D) × (t.Sec → Raw) => Z.Ev wd G R q ω.1.2 ω.1.1 (Z.hyE wd Y q ω.1.1 ω.2) ω.2
noncomputable def mxE (b : ℕ) (W : t.Ad → t.Val) (r : t.Sec → Raw) (x : Tw → Raw) (c : t.Sec) :=
  if ¬ Z.A.isF c ∧ Z.a W c < b then x (Z.X.tw (Z.X.cadr c b)) else r c
theorem msg_mxE {b W W' r x T} (h : Z.X.ch T = none) :
    Z.msg W' (sec (Z.msE wd) (Z.mxE b W r x)) T = Z.msg W' (sec (Z.msE wd) r) T := by
  apply Graph.msg_congr; rintro (k | k) hk
  · rfl
  · simp [Graph.cell, mxE, sec, (Z.X.kids_nch T h).2 k hk]
theorem mixE (q b : ℕ) (hb : b < Z.X.w) (Wf : t.P → (t.Sec → Raw) → (Tw → Raw) → t.Ad → t.Val)
    (hW : ∀ p r x, Z.HybE wd q p (Z.mxE b (Wf p r x) r x) (Wf p r x))
    (hm : ∀ p r x s, Z.mE wd q (Wf p r x) (Z.mxE b (Wf p r x) r x) s = Z.mE wd (b + 1) (Wf p r x) r s) :
    pr (fun ω : (t.P × D × (t.Sec → Raw)) × (Tw → Raw) =>
      Z.Ev wd G R (b + 1) ω.1.2.1 ω.1.1 (Wf ω.1.1 ω.1.2.2 ω.2) ω.1.2.2) = Z.hpE wd G Y R q := by
  have hw : 0 < Z.X.w := by omega
  have := pr_mix (C := t.P × D)
    (fun c s i => if ¬ Z.A.isF i ∧ Z.a (Z.hyE wd Y q c.1 s) i < b then some (Z.X.tw (Z.X.cadr i b)) else none)
    (fun c s x => Z.mxE b (Wf c.1 s x) s x) (by
      intro c s x i
      by_cases hF : Z.A.isF i
      · simp [mxE, hF]
      · rw [← Z.eqs_a (hW c.1 s x) (Z.hyE_hyb wd Y _ _ _) hw hF]
        unfold mxE; split_ifs <;> rfl) (by
      intro c s i j k hi hj
      split_ifs at hi hj with g1 g2
      have e1 := Z.ch_cadr g1.1 hb
      rw [Z.tw_inj (Z.X.ch_not4 _ _ e1) (Option.some.inj (hi.trans hj.symm)), Z.ch_cadr g2.1 hb] at e1
      cases e1; rfl)
    (fun c s => Z.Ev wd G R q c.2 c.1 (Z.hyE wd Y q c.1 s) s)
  refine Eq.trans ?_ this
  rw [← pr_equiv ((Equiv.prodAssoc _ _ _).prodCongr (Equiv.refl _))]
  refine pr_congr fun ⟨⟨⟨p, c⟩, r⟩, x⟩ => ?_
  simp only [Ev, Z.mE_hyb wd (hW p r x) (Z.hyE_hyb wd Y _ _ _) hw, hm]
  rw [Z.pkE_congr wd G c p (W := Wf p r x) (r := r) (Z.eqs_pub (hW p r x) (Z.hyE_hyb wd Y _ _ _))]
  · rfl
  · intro s hs; unfold mxE; rw [if_neg]; rintro ⟨g1, g2⟩
    rcases hs with hs | hs
    · exact hs ((Z.X.hid_inr _ _).2 (Or.inr (g2.trans hb)))
    · exact g1 (G.op_F _ _ _ _ _ hs)
/-- The distinguisher for the hop at position q. -/
noncomputable def redUdE (q : ℕ) :
    Two (D × (t.Sec → Raw)) t.P Tw Unit (List t.Val × Γ) t.Val (t.Ad → t.Val) Prop where
  b1 c := Z.askE wd Y (q + 1) (fun _ => ()) (· < q) False c.2
  b2 c p W := Z.Ev wd G R (q + 1) c.1 p (Z.cp Y p (sec (Z.msE wd) c.2) W) c.2
theorem udE_hop (q : ℕ) (hq : q < Z.X.w) : |Z.hpE wd G Y R (q + 1) - Z.hpE wd G Y R q| =
    udW Z.Th (fun x => Z.emb (wd (q + 1) x)) (wd q) (Z.redUdE wd G Y R q) := by
  rw [← Z.mixE wd G Y R (q + 1) q hq (fun p r x => Z.evE wd Y (q + 1) (fun _ => ()) (· < q) False r p
      fun τ _ => Z.Th p τ (Z.emb (wd (q + 1) (x τ)))) (fun p r x T => ?_) (fun p r x s => ?_),
    ← Z.mixE wd G Y R q q hq (fun p r x => Z.evE wd Y (q + 1) (fun _ => ()) (· < q) False r p
      fun τ _ => wd q (x τ)) (fun p r x T => ?_) (fun p r x s => ?_)]
  · rfl
  · have h := Z.askE_eqs wd Y (q + 1) (fun _ => ()) (· < q) False r p (fun τ _ => wd q (x τ)) False.elim
    generalize Z.evE wd Y (q + 1) _ _ False r p _ = W at h ⊢
    obtain ⟨h1, h2⟩ := h T
    refine ⟨fun hc => by rw [Z.msg_mxE wd hc]; exact h1 hc, fun c i hc => ⟨fun g => ?_, fun g => ?_⟩⟩
    · obtain ⟨f1, -, f3⟩ := (Z.X.ch_iff _ _ _).1 hc
      simp only [mxE, f1, not_false_eq_true, true_and]
      unfold stn at g
      split_ifs with k
      · have : i + 1 = q := by omega
        rw [(h2 c i hc).2 (by unfold stn; omega), this,
          ((h _).2 c q (Z.ch_cadr f1 hq)).1 (by unfold stn; omega)]
        simp [if_pos k, posn, hc, this]
      · rw [(h2 c i hc).1 (by unfold stn; omega)]; simp only [if_neg k]
    · exact (h2 c i hc).2 (by unfold stn at g ⊢; omega)
  · have h := Z.askE_eqs wd Y (q + 1) (fun _ => ()) (· < q) False r p (fun τ _ => wd q (x τ)) False.elim
    generalize Z.evE wd Y (q + 1) _ _ False r p _ = W at h ⊢
    by_cases f : Z.A.isF s
    · simp [mE, mxE, f]
    simp only [mE, mxE, cls, f, not_false_eq_true, true_and, if_false]
    split_ifs with g1 g2 g3 g4 g5 <;> first | rfl | (exfalso; unfold stn at *; omega) | skip
    have : Z.a W s + 1 = q := by unfold stn at *; omega
    rw [this, ((h _).2 s q (Z.ch_cadr f hq)).1 (by unfold stn; omega)]
    simp only [if_pos (show Z.a W s < q by omega)]
  · have h := Z.askE_eqs wd Y (q + 1) (fun _ => ()) (· < q) False r p
      (fun τ _ => Z.Th p τ (Z.emb (wd (q + 1) (x τ)))) False.elim
    generalize Z.evE wd Y (q + 1) _ _ False r p _ = W at h ⊢
    obtain ⟨h1, h2⟩ := h T
    refine ⟨fun hc => by rw [Z.msg_mxE wd hc]; exact h1 hc, fun c i hc => ⟨fun g => ?_, (h2 c i hc).2⟩⟩
    obtain ⟨f1, -, f3⟩ := (Z.X.ch_iff _ _ _).1 hc
    rw [(h2 c i hc).1 g]
    simp only [mxE, f1, not_false_eq_true, true_and]
    split_ifs with k
    · obtain rfl : i = q := by unfold stn at g; omega
      rw [← f3, Z.Th_emb _ (Z.X.ch_not4 _ _ hc)]; simp [posn, hc]
    · rfl
  · simp only [mE, mxE]
    split_ifs with g1 g2 <;> try rfl
    exact absurd ⟨g2.1, by have := g2.2; unfold stn; omega⟩ g1
noncomputable def udSum : ℝ :=
  ∑ q ∈ Ico 1 Z.X.w, udW Z.Th (fun x => Z.emb (wd (q + 1) x)) (wd q) (Z.redUdE wd G Y R q)
theorem ud_all (hw : 0 < Z.X.w) : |Z.hpE wd G Y R Z.X.w - Z.hpE wd G Y R 1| ≤ Z.udSum wd G Y R := by
  have : ∀ q, 1 ≤ q → q ≤ Z.X.w → |Z.hpE wd G Y R q - Z.hpE wd G Y R 1| ≤
      ∑ q ∈ Ico 1 q, udW Z.Th (fun x => Z.emb (wd (q + 1) x)) (wd q) (Z.redUdE wd G Y R q) := by
    intro q h1 h2
    induction q, h1 using Nat.le_induction with
    | base => simp
    | succ q h ih =>
      rw [sum_Ico_succ_top h, ← Z.udE_hop wd G Y R q h2]
      linarith [abs_sub_le (Z.hpE wd G Y R (q + 1)) (Z.hpE wd G Y R q) (Z.hpE wd G Y R 1), ih (by omega)]
  exact this _ hw le_rfl
end Setup
end HashSigs.MarkingChances
