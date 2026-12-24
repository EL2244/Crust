import StatelessSigner.HitStep
/-! The leaf step of the forgery reduction. -/
set_option linter.unusedSectionVars false
open Finset BigOperators Classical
namespace HashSigs.MarkingChances
open RandomFunctionGame (Ty)
theorem dspr_count {Ω : Type} [Fintype Ω] (E S : Ω → Prop) :
    pr E - 2 * pr (fun ω => E ω ∧ S ω) = pr (fun ω => S ω ↔ ¬ E ω) - pr S := by
  simp only [pr]; rw [mul_expect, ← expect_sub_distrib, ← expect_sub_distrib]
  congr 1; funext ω
  by_cases a : E ω <;> by_cases b : S ω <;> simp [a, b]; norm_num
namespace Setup
variable {t : Ty} {Tw Γ Sig C : Type} (Z : Setup t Tw Γ Sig C) (u : t.U)
/-- Runs on two materials agree if the answers to the queries made agree. -/
theorem hU_congr (c : Co t C) (κ κ' : Mat t) (hp : Z.aPub κ' = Z.aPub κ)
    (hs : ∀ o m, asked (Z.hU u c κ) (.sign u o m) → Z.aSig κ' (κ'.R (o, m)) m = Z.aSig κ (κ.R (o, m)) m) :
    Z.hU u c κ' = Z.hU u c κ := by
  apply run_congr
  rintro (v | ⟨v, o, m⟩ | v) hq <;> simp only [ansU]
  · rw [hp]
  · split_ifs with h
    · subst h; exact hs o m hq
    · rfl
theorem hid_V {W W'} (hW : ∀ T, ¬ Z.A.hid (Z.V W) (.inl T) → W' T = W T) :
    Z.A.hid (Z.V W') = Z.A.hid (Z.V W) := Z.A.hid_congr _ _ fun T h => by simp only [V, hW T h]
/-- Answers read public values and opened secrets only. -/
theorem ans_congr (p R) {W W' S S'} (hW : ∀ T, ¬ Z.A.hid (Z.V W) (.inl T) → W' T = W T)
    (hS : ∀ s, ¬ Z.A.hid (Z.V W) (.inr s) → S' s = S s) :
    Z.vk ⟨p, W', S', R⟩ = Z.vk ⟨p, W, S, R⟩ ∧ Z.dg ⟨p, W', S', R⟩ = Z.dg ⟨p, W, S, R⟩ ∧
    Z.aPub ⟨p, W', S', R⟩ = Z.aPub ⟨p, W, S, R⟩ ∧
    ∀ r m, (∀ s ∈ Z.A.sel (Z.dg ⟨p, W, S, R⟩ r m), S' s = S s) →
      Z.aSig ⟨p, W', S', R⟩ r m = Z.aSig ⟨p, W, S, R⟩ r m := by
  have v : Z.vk ⟨p, W', S', R⟩ = Z.vk ⟨p, W, S, R⟩ := by
    simp only [vk]; congr 1; apply Graph.msg_congr; rintro (k | k) hk
    · rw [cell_V, cell_V, hW _ (Z.A.top_open _ _ hk)]
    · exact hS _ (Z.A.top_open _ _ hk)
  have d : Z.dg ⟨p, W', S', R⟩ = Z.dg ⟨p, W, S, R⟩ := by funext r m; unfold dg; rw [v]
  have w : ∀ Op, (∀ s ∈ Op, S' s = S s) → Z.A.view (Z.V W') S' Op = Z.A.view (Z.V W) S Op := by
    intro Op h; unfold Abs.view; rw [Z.hid_V hW]; congr 1 <;> funext k <;> split_ifs with g
    · rfl
    · simp only [V, hW k g]
    · rfl
    · rw [(not_and_or.1 g).elim (hS k) fun f => h k (not_not.1 f)]
  refine ⟨v, d, ?_, fun r m h => ?_⟩
  · unfold aPub; rw [v, w _ (by simp)]
  · unfold aSig; rw [v, d, w _ h]
/-- A way to play on a table: the trace of the final Vf and the opened set, which read public
values and opened secrets only. -/
structure Play (D : Type) where
  tf : D → t.P → (t.Ad → t.Val) → (t.Sec → t.Val) → Trc t
  op : D → t.P → (t.Ad → t.Val) → (t.Sec → t.Val) → t.Sec → Prop
  op_F : ∀ d p W S s, op d p W S s → Z.A.isF s
  inv : ∀ d p W W' S S', (∀ T, ¬ Z.A.hid (Z.V W) (.inl T) → W' T = W T) →
    (∀ s, ¬ Z.A.hid (Z.V W) (.inr s) ∨ op d p W S s → S' s = S s) →
    tf d p W' S' = tf d p W S ∧ op d p W' S' = op d p W S
theorem hU_pub (c p R) {W W' S S'} (hW : ∀ T, ¬ Z.A.hid (Z.V W) (.inl T) → W' T = W T)
    (hS : ∀ s, ¬ Z.A.hid (Z.V W) (.inr s) ∨ Z.opened u c ⟨p, W, S, R⟩ s → S' s = S s) :
    Z.hU u c ⟨p, W', S', R⟩ = Z.hU u c ⟨p, W, S, R⟩ := by
  obtain ⟨-, -, a, b⟩ := Z.ans_congr p R hW fun s h => hS s (Or.inl h)
  exact Z.hU_congr u c _ _ a fun o m h => b _ _ fun s g => hS s (Or.inr ⟨o, m, h, g⟩)
/-- The game with key u on the table. -/
noncomputable def play : Z.Play (Co t C × (t.O × t.M → t.R)) where
  tf d p W S := Z.tr u d.1 ⟨p, W, S, d.2⟩
  op d p W S := Z.opened u d.1 ⟨p, W, S, d.2⟩
  op_F _ _ _ _ _ := fun ⟨_, _, _, h⟩ => Z.A.sel_F _ _ h
  inv d p W W' S S' hW hS := by
    obtain ⟨v, e, -⟩ := Z.ans_congr p d.2 hW fun s h => hS s (Or.inl h)
    unfold tr fm fs opened
    rw [Z.hU_pub u d.1 p d.2 hW hS, v, e]; exact ⟨rfl, rfl⟩
/-- A FORS secret enters the table only through the value of its leaf. -/
theorem tb_update (p S s x) (hF : Z.A.isF s)
    (hx : Z.th p (Z.A.leaf s) [x] = Z.th p (Z.A.leaf s) [S s]) :
    Z.tb p (Function.update S s x) = Z.tb p S := Z.tb_unique fun T => by
  by_cases h : .inr s ∈ Z.A.kids T
  · rw [Z.A.leaf_only _ _ hF h, tb_eq, Z.msg_leaf _ _ hF, Z.msg_leaf _ _ hF, Function.update_self, hx]
  · rw [tb_eq]; congr 1; apply Graph.msg_congr; rintro (k | k) hk
    · rfl
    · exact (Function.update_of_ne (show k ≠ s by rintro rfl; exact h hk) _ _).symm

variable [Fintype t.P] [Fintype t.Ad] [Fintype t.Sec] [Fintype t.Val] [Fintype Tw] [Inhabited t.Val]
  {D : Type} [Fintype D] (G : Z.Play D)
/-- Coins of the reductions that run the games with uniform secrets: the adversary's coins and the secrets. -/
abbrev C3 (t : Ty) (D : Type) := D × (t.Sec → t.Val)
noncomputable def pk0 (ω : t.P × C3 t D) := Z.pickL (G.tf ω.2.1 ω.1 (Z.tb ω.1 ω.2.2) ω.2.2)
  (G.op ω.2.1 ω.1 (Z.tb ω.1 ω.2.2) ω.2.2) ω.1 (Z.tb ω.1 ω.2.2)
def LEq (ω : t.P × C3 t D) : Prop := ∃ x, Z.pk0 G ω = some x ∧ x.2 = ω.2.2 x.1
def LNe (ω : t.P × C3 t D) : Prop := ∃ x, Z.pk0 G ω = some x ∧ x.2 ≠ ω.2.2 x.1
noncomputable def stLeaf (S : t.Sec → t.Val) (_ : t.Sec → t.Val) (s : t.Sec) :
    SQ Tw (List t.Val × Γ) (List t.Val × Γ) ⊕ t.Val :=
  if Z.A.isF s then .inl (.chal (Z.X.tw (Z.A.leaf s)) (Z.emb (S s))) else .inr default
noncomputable def askLeaves (S : t.Sec → t.Val) := fill (Z.stLeaf S) (ord fun _ => 0) fun _ => default
noncomputable def pk (ω : t.P × C3 t D) : t.Sec × t.Val :=
  (Z.pk0 G ω).getD (Z.s0, default)
noncomputable def redTcrF : Two (C3 t D) t.P Tw (List t.Val × Γ) (List t.Val × Γ) t.Val
    (t.Sec → t.Val) (Tw × List t.Val × Γ) where
  b1 c := Z.askLeaves c.2
  b2 c p _ := (Z.X.tw (Z.A.leaf (Z.pk G (p, c)).1), Z.emb (Z.pk G (p, c)).2)
noncomputable def redDspr : Two (C3 t D) t.P Tw (List t.Val × Γ) (List t.Val × Γ) t.Val
    (t.Sec → t.Val) ((Tw × t.Val) × Prop) where
  b1 c := Z.askLeaves c.2
  b2 c p _ := let s := if Z.LEq G (p, c) then (Z.pk G (p, c)).1 else Z.s0
    ((Z.X.tw (Z.A.leaf s), c.2 s), ¬ Z.LEq G (p, c))
theorem askLeaves_qs (S o) : (Z.askLeaves S).qs o = (ord fun _ => 0).filterMap
    fun s => (Z.stLeaf S S s).getLeft? :=
  (fill_spec (Z.stLeaf S) o (fun _ => 0) (fun _ _ _ _ => rfl) _ (ord_nodup _) (ord_sorted _) _).2.2
theorem askLeaves_mem (S o s) (h : Z.A.isF s) :
    .chal (Z.X.tw (Z.A.leaf s)) (Z.emb (S s)) ∈ (Z.askLeaves S).qs o := by
  rw [askLeaves_qs, List.mem_filterMap]; exact ⟨s, ord_mem _ _, by simp [stLeaf, h]⟩
theorem askLeaves_valid (S o) : valid (Fintype.card t.Sec) ((Z.askLeaves S).qs o) := by
  rw [askLeaves_qs, ← ord_length fun _ : t.Sec => 0]
  apply valid_map _ (ord_nodup _) _ fun s => Z.X.tw (Z.A.leaf s)
  · intro i τ x h
    by_cases hi : Z.A.isF i <;> simp [stLeaf, hi] at h
    refine ⟨h.1.symm, fun j hj e => ?_⟩
    by_cases hj' : Z.A.isF j <;> simp [stLeaf, hj'] at hj
    have := congrArg Z.A.kids (Z.tw_inj (Z.X.leaf_not4 _ hi) e)
    simpa [Z.A.leaf_kids _ hi, Z.A.leaf_kids _ hj'] using this
  · intro i τ x h
    by_cases hi : Z.A.isF i <;> simp [stLeaf, hi] at h
theorem redTcrF_valid : (Z.redTcrF G).Valid (Fintype.card t.Sec) := fun _ o => Z.askLeaves_valid _ o
theorem redDspr_valid : (Z.redDspr G).Valid (Fintype.card t.Sec) ∧ (Z.redDspr G).Names Z.emb := by
  refine ⟨fun _ o => Z.askLeaves_valid _ o, fun c p o => Z.askLeaves_mem _ _ _ ?_⟩
  split_ifs with h
  · obtain ⟨x, hx, -⟩ := h
    simp only [pk, hx]; exact (pick_spec hx).1
  · exact Z.s0_F
/-- Messages of the member F. -/
def domF (_ : Tw) (M : List t.Val × Γ) : Prop := ∃ x, M = Z.emb x
theorem leafNe_le : pr (fun ω : t.P × C3 t D => Z.LNe G ω) ≤
    tcr Z.Th Z.domF (Z.redTcrF G) := by
  refine pr_mono fun ω ⟨x, hx, h⟩ => ?_
  obtain ⟨hF, -, -, h2⟩ := pick_spec hx
  have e : Z.pk G (ω.1, ω.2) = x := by simp only [pk, hx]; rfl
  simp only [redTcrF, e]
  refine ⟨_, Z.askLeaves_mem _ _ _ hF, ⟨_, rfl⟩, ⟨_, rfl⟩, by simpa [emb] using h, ?_⟩
  rw [Z.Th_emb _ (Z.X.leaf_not4 _ hF), Z.Th_emb _ (Z.X.leaf_not4 _ hF), ← Z.msg_leaf (Z.tb ω.1 ω.2.2) _ hF, ← tb_eq]
  exact h2
/-- The counting step: with a second preimage, the secret itself is no likelier than another. -/
theorem leaf_count : pr (fun ω : t.P × C3 t D => Z.LEq G ω ∧
      SP Z.Th Z.emb ω.1 (Z.X.tw (Z.A.leaf (Z.pk G ω).1)) (ω.2.2 (Z.pk G ω).1)) ≤
    pr (fun ω : t.P × C3 t D => Z.LNe G ω) := by
  refine pr_le_injOn (fun ω => (ω.1, ω.2.1, Function.update ω.2.2 (Z.pk G ω).1
      (if h : SP Z.Th Z.emb ω.1 (Z.X.tw (Z.A.leaf (Z.pk G ω).1)) (ω.2.2 (Z.pk G ω).1) then h.choose else default)))
    (fun ω => (ω.1, ω.2.1, Function.update ω.2.2 (Z.pk G ω).1 (Z.pk G ω).2)) ?_
  rintro ⟨p, c, S⟩ ⟨⟨x, hx, h⟩, hs⟩
  obtain ⟨hF, ho, -, -⟩ := pick_spec hx
  have e : Z.pk G (p, c, S) = x := by simp only [pk, hx]; rfl
  simp only [dite_eq_left hs]
  obtain ⟨a, b⟩ := hs.choose_spec
  generalize hs.choose = y at a b
  simp only [e] at a b ⊢
  rw [Z.Th_emb _ (Z.X.leaf_not4 _ hF), Z.Th_emb _ (Z.X.leaf_not4 _ hF)] at b
  have e0 := Z.tb_update p S x.1 y hF b
  have k := G.inv c p (Z.tb p S) (Z.tb p S) S (Function.update S x.1 y) (fun _ _ => rfl) fun s hs =>
    Function.update_of_ne (show s ≠ x.1 by rintro rfl; exact hs.elim (· (Z.A.hid_F _ _ hF)) ho) _ _
  have hx' : Z.pk0 G (p, c, Function.update S x.1 y) = some x := by
    simp only [pk0, e0, k.1, k.2]; exact hx
  have e' : Z.pk G (p, c, Function.update S x.1 y) = x := by simp only [pk, hx']; rfl
  have h' : x.2 = S x.1 := h
  refine ⟨⟨x, hx', ?_⟩, ?_⟩
  · simp only [Function.update_self, h']; exact a.symm
  · simp [e', h']
/-- The leaf step. -/
theorem leaf_le : pr (fun ω : t.P × C3 t D => Z.LEq G ω) ≤
    dspr Z.Th Z.emb (Z.redDspr G) + 2 * tcr Z.Th Z.domF (Z.redTcrF G) := by
  have a := Z.leaf_count G
  have b := Z.leafNe_le G
  have c := dspr_count (fun ω : t.P × C3 t D => Z.LEq G ω) fun ω =>
    SP Z.Th Z.emb ω.1 ((Z.redDspr G).b2 ω.2 ω.1 ω.2.2).1.1 ((Z.redDspr G).b2 ω.2 ω.1 ω.2.2).1.2
  have d := le_max_right 0 (pr (fun ω : t.P × C3 t D => Z.LEq G ω) - _) |>.trans_eq
    (congrArg (max 0) c)
  have e : pr (fun ω : t.P × C3 t D => Z.LEq G ω ∧
      SP Z.Th Z.emb ω.1 ((Z.redDspr G).b2 ω.2 ω.1 ω.2.2).1.1 ((Z.redDspr G).b2 ω.2 ω.1 ω.2.2).1.2) ≤ _ :=
    le_trans (pr_mono fun ω h => ⟨h.1, by simpa only [redDspr, if_pos h.1] using h.2⟩) a
  change _ ≤ dspr Z.Th Z.emb (Z.redDspr G) at d
  linarith
end Setup
end HashSigs.MarkingChances
