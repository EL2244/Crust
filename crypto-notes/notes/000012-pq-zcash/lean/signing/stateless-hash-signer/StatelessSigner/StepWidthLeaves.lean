import StatelessSigner.StepWidthHops
/-! For win_bound: the last hybrid step, bounded by one DSPR reduction for each position, the terms of one key, and the sum over keys. -/
set_option linter.unusedSectionVars false
open Finset BigOperators Classical
namespace HashSigs.MarkingChances
open RandomFunctionGame (Ty)
namespace Setup
variable {t : Ty} {Tw Γ Sig C Raw D : Type} (Z : Setup t Tw Γ Sig C) (wd : ℕ → Raw → t.Val) (G : Z.Play D)
theorem mE_one (W r s) : Z.mE wd 1 W r s = wd (Z.cls W s + 1) (r s) :=
  if_neg fun g => by have := g.2; unfold stn at this; omega
theorem eadr_not4 {W s} (h : Z.A.hid (Z.V W) (.inr s)) : ¬ Z.X.is4 (Z.X.tw (Z.eadr W s)) := by
  rcases Z.eadr_cases h with ⟨a, b⟩ | ⟨a, c, b⟩ <;> rw [b]
  exacts [Z.X.leaf_not4 _ a, Z.X.ch_not4 _ _ (Z.ch_cadr a c)]
theorem same_edge {q p S f W W'} (h : Z.Eqs q p S f W) (h' : Z.Eqs q p S f W') (hw : 0 < Z.X.w) :
    Z.cls W' = Z.cls W ∧ Z.eadr W' = Z.eadr W := by
  constructor <;> funext s <;> simp only [cls, eadr] <;> split_ifs with g <;>
    first | rfl | rw [Z.eqs_a h h' hw g]
/-- In the last hybrid a hidden draw is read only through the value at its edge. -/
theorem hybE_upd {p r r' W s} (h : Z.HybE wd 1 p r W) (hs : Z.A.hid (Z.V W) (.inr s))
    (hr : ∀ k, k ≠ s → r' k = r k)
    (e : Z.th p (Z.eadr W s) [wd (Z.cls W s + 1) (r' s)] = Z.th p (Z.eadr W s) [wd (Z.cls W s + 1) (r s)]) :
    Z.HybE wd 1 p r' W := fun T => by
  refine ⟨fun hc => ?_, fun c i hc => ⟨fun g => ?_, ((h T).2 c i hc).2⟩⟩
  · rw [(h T).1 hc]
    by_cases k : .inr s ∈ Z.A.kids T
    · have f := (Z.X.kids_nch T hc).2 _ k
      simp only [eadr, cls, if_pos f] at e
      rw [Z.A.leaf_only _ _ f k, Z.msg_leaf _ _ f, Z.msg_leaf _ _ f]
      simpa only [sec, msE, if_pos f] using e.symm
    · congr 1; apply Graph.msg_congr; rintro (x | x) hx
      · rfl
      · simp only [Graph.cell, sec, hr x (by rintro rfl; exact k hx)]
  · rw [((h T).2 c i hc).1 g]
    by_cases k : c = s
    · subst k
      obtain ⟨f, _, rfl⟩ := (Z.X.ch_iff _ _ _).1 hc
      have : Z.a W c < Z.X.w := ((Z.X.hid_inr _ _).1 hs).resolve_left f
      obtain rfl : i = Z.a W c := by unfold stn at g; omega
      simp only [eadr, cls, if_neg f] at e
      simpa only [posn, hc, Option.map_some, Option.getD_some] using e.symm
    · simp only [hr c k]
variable [Fintype t.P] [Fintype t.Ad] [Fintype t.Sec] [Fintype t.Val] [Fintype Tw] [Inhabited t.Val]
  [Fintype D] [Fintype Raw] [Nonempty Raw] (Y : Skip Z.X)
noncomputable def pkS (d : D) (p : t.P) (W : t.Ad → t.Val) (r : t.Sec → Raw) : t.Sec :=
  ((Z.pkE wd G d p W r).map Prod.fst).getD Z.s0
noncomputable def outE (j : ℕ) (d : D) (p : t.P) (W : t.Ad → t.Val) (r : t.Sec → Raw) : (Tw × Raw) × Prop :=
  ((Z.X.tw (Z.eadr W (Z.pkS wd G d p W r)), r (Z.pkS wd G d p W r)),
    ¬ (Z.Ev wd G Eq 1 d p W r ∧ Z.cls W (Z.pkS wd G d p W r) = j))
noncomputable def redDsE (j : ℕ) : Two (D × (t.Sec → Raw)) t.P Tw (List t.Val × Γ) (List t.Val × Γ) t.Val
    (t.Ad → t.Val) ((Tw × Raw) × Prop) where
  b1 c := Z.askE wd Y 1 id (· = j) (j = 0) c.2
  b2 c p W := Z.outE wd G j c.1 p (Z.cp Y p (sec (Z.msE wd) c.2) W) c.2
theorem redDsE_names (j) : (Z.redDsE wd G Y j).Names0 fun x => Z.emb (wd (j + 1) x) := by
  intro c p o r h
  obtain ⟨⟨x, hx, -⟩, hj⟩ := not_not.1 h
  have hs := (pick_spec hx).2.1
  simp only [r, redDsE, outE, pkS] at hx hj hs ⊢
  simp only [hx, Option.map_some, Option.getD_some] at hj ⊢
  rw [(Z.askE_spec wd Y _ _ _ _ _ _).2, List.mem_filterMap]
  generalize Prog.eval o _ = W at hx hj hs ⊢
  refine ⟨Z.eadr (Z.cp Y p (sec (Z.msE wd) c.2) W) x.1, ord_mem _ _, ?_⟩
  rcases Z.eadr_cases hs with ⟨a, b⟩ | ⟨a, d, b⟩ <;> rw [b] <;> unfold stE
  · rw [cls, if_pos a] at hj; subst hj
    simp only [Z.ch_leaf a]
    rw [if_neg fun g => Z.X.leaf_not4 _ a (Y.skip_4 _ _ g), if_pos ⟨trivial, _, a, rfl⟩, Z.msg_leaf _ _ a,
      Z.X.ctr_not4 _ (Z.X.leaf_not4 _ a)]
    simp [sec, msE, a, emb]
  · rw [cls, if_neg a] at hj
    simp only [Z.ch_cadr a d]
    rw [cp_a] at hj d ⊢
    rw [if_pos (by unfold stn; omega), if_pos hj, hj]; rfl
theorem outE_eq (hw : 0 < Z.X.w) (j d p r) :
    (Z.redDsE wd G Y j).b2 (d, r) p (((Z.redDsE wd G Y j).b1 (d, r)).eval (orc (Z.Th p) (Z.Th p))) =
      Z.outE wd G j d p (Z.hyE wd Y 1 p r) r := by
  have h : Z.HybE wd 1 p r (Z.evE wd Y 1 id (· = j) (j = 0) r p (Z.Th p)) := fun T => by
    obtain ⟨a, b⟩ := Z.askE_eqs wd Y 1 id (· = j) (j = 0) r p (Z.Th p) (fun _ _ _ => rfl) T
    refine ⟨a, fun c i hc => ⟨fun g => ?_, (b c i hc).2⟩⟩
    rw [(b c i hc).1 g]; simp only [id, Z.Th_emb _ (Z.X.ch_not4 _ _ hc), ite_self]
  have h' := Z.hyE_hyb wd Y 1 p r
  show Z.outE wd G j d p (Z.evE wd Y 1 id (· = j) (j = 0) r p (Z.Th p)) r = _
  simp only [outE, pkS, Ev, mE_one, (Z.same_edge h h' hw).1, (Z.same_edge h h' hw).2,
    Z.pkE_congr wd G d p (r := r) (Z.eqs_pub h h') fun _ _ => rfl]
/-- Every value of a position is equally likely. -/
def Flat : Prop := ∀ j x y, pr (fun z => wd j z = wd j x) = pr fun z => wd j z = wd j y
def SPat (ω : (t.P × D) × (t.Sec → Raw)) : Prop :=
  let W := Z.hyE wd Y 1 ω.1.1 ω.2
  let s := Z.pkS wd G ω.1.2 ω.1.1 W ω.2
  SPW Z.Th (fun x => Z.emb (wd (Z.cls W s + 1) x)) ω.1.1 (Z.X.tw (Z.eadr W s)) (ω.2 s)
theorem count_steps (hw : 0 < Z.X.w) (hf : Flat wd) :
    pr (fun ω : (t.P × D) × (t.Sec → Raw) => Z.Ev wd G Eq 1 ω.1.2 ω.1.1 (Z.hyE wd Y 1 ω.1.1 ω.2) ω.2 ∧
      Z.SPat wd G Y ω) ≤ Z.hpE wd G Y Ne 1 := by
  let f := fun ω : (t.P × D) × (t.Sec → Raw) => Z.pkS wd G ω.1.2 ω.1.1 (Z.hyE wd Y 1 ω.1.1 ω.2) ω.2
  rw [hpE, pr_fib f univ (by simp), pr_fib f univ (by simp) fun ω => Z.Ev wd G Ne _ _ _ _ _]
  refine sum_le_sum fun s _ => ?_
  rw [pr_upd s, pr_upd s fun ω => Z.Ev wd G Ne _ _ _ _ _ ∧ _]
  refine expect_le_expect fun ⟨⟨p, d⟩, r⟩ _ => ?_
  let W := fun x => Z.hyE wd Y 1 p (Function.update r s x)
  let pk := fun x => Z.pkE wd G d p (W x) (Function.update r s x)
  have key : ∀ x x' z, pk x = some (s, z) →
      Z.th p (Z.eadr (W x) s) [wd (Z.cls (W x) s + 1) x'] = Z.th p (Z.eadr (W x) s) [wd (Z.cls (W x) s + 1) x] →
      pk x' = some (s, z) ∧ Z.cls (W x') = Z.cls (W x) ∧ Z.eadr (W x') = Z.eadr (W x) := by
    intro x x' z h e
    obtain ⟨a, b, -⟩ := pick_spec h
    have hr : ∀ k, k ≠ s → Function.update r s x' k = Function.update r s x k :=
      fun k g => by simp only [Function.update_of_ne g]
    have h1 := Z.hybE_upd wd (Z.hyE_hyb wd Y 1 p _) b hr (by simpa only [Function.update_self] using e)
    have h2 := Z.hyE_hyb wd Y 1 p (Function.update r s x')
    exact ⟨(Z.pkE_congr wd G d p (Z.eqs_pub h1 h2) fun k g => hr k (by rintro rfl; exact g.elim (· b) a)).trans h,
      Z.same_edge h1 h2 hw⟩
  have get : ∀ x, Z.Ev wd G Eq 1 d p (W x) (Function.update r s x) → f ((p, d), Function.update r s x) = s →
      pk x = some (s, wd (Z.cls (W x) s + 1) x) := by
    rintro x ⟨y, a, b⟩ c
    have : y.1 = s := by rw [← c]; simp only [f, pkS]; rw [a]; rfl
    rw [mE_one, this, Function.update_self] at b
    exact a.trans (congrArg some (Prod.ext this b))
  refine le_trans (le_of_eq (by ring)) (light_count 2 (by norm_num) (fun x => (Z.cls (W x) s, Z.eadr (W x) s,
    Z.th p (Z.eadr (W x) s) [wd (Z.cls (W x) s + 1) x])) (fun x => wd (Z.cls (W x) s + 1) x) _ _ ?_ ?_)
  · rintro x x' ⟨⟨a, -⟩, b⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨k, -⟩ := key x x' _ (get x a b) (by rw [← e.2.2, e.1, e.2.1])
    refine ⟨fun ⟨⟨a', _⟩, b'⟩ => ?_, fun n => ⟨⟨_, k, ?_⟩, ?_⟩⟩
    · exact congrArg Prod.snd (Option.some.inj ((get x' a' b').symm.trans k))
    · rw [mE_one]; simp only [Function.update_self]; exact n.symm
    · exact congrArg (fun o => (Option.map Prod.fst o).getD Z.s0) k
  · rintro x ⟨⟨a, y, n, e⟩, b⟩
    have h := get x a b
    simp only [f] at b
    simp only [b, Function.update_self] at n e
    have n4 := Z.eadr_not4 (pick_spec h).2.1
    erw [Z.Th_emb _ n4, Z.Th_emb _ n4] at e
    have c := pr_split (fun x' => (Z.cls (W x') s, Z.eadr (W x') s,
      Z.th p (Z.eadr (W x') s) [wd (Z.cls (W x') s + 1) x']) = (Z.cls (W x) s, Z.eadr (W x) s,
      Z.th p (Z.eadr (W x) s) [wd (Z.cls (W x) s + 1) x]))
      fun x' => wd (Z.cls (W x') s + 1) x' = wd (Z.cls (W x) s + 1) x
    rw [c, two_mul]
    refine add_le_add le_rfl (le_trans (pr_mono fun x' g => ?_) ((hf (Z.cls (W x) s + 1) x y).le.trans
      (pr_mono fun x' g => ?_)))
    · rw [← g.2, (Prod.mk.inj g.1).1]
    · obtain ⟨-, k1, k2⟩ := key x x' _ h (by rw [g]; exact e)
      rw [k1, k2, g]
      exact ⟨congrArg (fun v => (_, _, v)) e, fun q => n (congrArg Z.emb q)⟩
noncomputable def dsSum : ℝ :=
  ∑ j ∈ range Z.X.w, dsprW Z.Th (fun x => Z.emb (wd (j + 1) x)) (Z.redDsE wd G Y j)
theorem last_le (hw : 0 < Z.X.w) (hf : Flat wd) :
    Z.hpE wd G Y Eq 1 ≤ Z.dsSum wd G Y + 2 * Z.hpE wd G Y Ne 1 := by
  let E := fun ω : (t.P × D) × (t.Sec → Raw) => Z.Ev wd G Eq 1 ω.1.2 ω.1.1 (Z.hyE wd Y 1 ω.1.1 ω.2) ω.2
  let g := fun ω : (t.P × D) × (t.Sec → Raw) =>
    Z.cls (Z.hyE wd Y 1 ω.1.1 ω.2) (Z.pkS wd G ω.1.2 ω.1.1 (Z.hyE wd Y 1 ω.1.1 ω.2) ω.2)
  have hg : ∀ ω, E ω → g ω % Z.X.w = g ω := by
    rintro ω ⟨x, a, -⟩
    apply Nat.mod_eq_of_lt
    simp only [g, pkS, a, Option.map_some, Option.getD_some, cls]
    split_ifs with k
    · exact hw
    · exact ((Z.X.hid_inr _ _).1 (pick_spec a).2.1).resolve_left k
  have fib := pr_fib (fun ω => g ω % Z.X.w) (range Z.X.w) fun ω => mem_range.2 (Nat.mod_lt _ hw)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Z.count_steps wd G Y hw hf) (by norm_num)))
  rw [hpE, fib, fib fun ω => _ ∧ Z.SPat wd G Y ω, dsSum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  let S := fun ω : (t.P × D) × (t.Sec → Raw) => SPW Z.Th (fun x => Z.emb (wd (j + 1) x)) ω.1.1
    (Z.outE wd G j ω.1.2 ω.1.1 (Z.hyE wd Y 1 ω.1.1 ω.2) ω.2).1.1
    (Z.outE wd G j ω.1.2 ω.1.1 (Z.hyE wd Y 1 ω.1.1 ω.2) ω.2).1.2
  have c := dspr_count (fun ω => E ω ∧ g ω = j) S
  have d : pr (fun ω => S ω ↔ ¬ (E ω ∧ g ω = j)) - pr S ≤
      dsprW Z.Th (fun x => Z.emb (wd (j + 1) x)) (Z.redDsE wd G Y j) := by
    refine le_trans (le_of_eq ?_) (le_max_right _ _)
    rw [← pr_equiv (Equiv.prodAssoc t.P D _), ← pr_equiv (Equiv.prodAssoc t.P D _)]
    simp only [Equiv.prodAssoc_apply, Z.outE_eq wd G Y hw]; rfl
  have a : pr (fun ω => E ω ∧ g ω % Z.X.w = j) ≤ pr fun ω => E ω ∧ g ω = j :=
    pr_mono fun ω h => ⟨h.1, hg ω h.1 ▸ h.2⟩
  have b : pr (fun ω => (E ω ∧ g ω = j) ∧ S ω) ≤ pr fun ω => (E ω ∧ Z.SPat wd G Y ω) ∧ g ω % Z.X.w = j :=
    pr_mono fun ω h => ⟨⟨h.1.1, by obtain rfl := h.1.2; exact h.2⟩, (hg ω h.1.1).trans h.1.2⟩
  linarith
theorem hpE_top (hw : 0 < Z.X.w) :
    pr (fun ω : (t.P × D) × (t.Sec → Raw) => Z.EEq G ω.1.2 ω.1.1 (sec (Z.msE wd) ω.2)) = Z.hpE wd G Y Eq Z.X.w ∧
    pr (fun ω : (t.P × D) × (t.Sec → Raw) => Z.ENe G ω.1.2 ω.1.1 (sec (Z.msE wd) ω.2)) = Z.hpE wd G Y Ne Z.X.w := by
  constructor <;> refine pr_congr fun ω => ?_ <;>
  · simp only [Ev, Z.mE_hyb wd (Z.hybE_tb wd ω.1.1 ω.2) (Z.hyE_hyb wd Y _ _ _) hw, Z.pkE_congr wd G ω.1.2 ω.1.1
      (r := ω.2) (Z.eqs_pub (Z.hybE_tb wd ω.1.1 ω.2) (Z.hyE_hyb wd Y _ _ _)) fun _ _ => rfl]
    refine exists_congr fun x => and_congr_right fun h => ?_
    rw [Z.msg_mE wd (pick_spec h).2.1]; simp

variable [Fintype t.U] [Fintype t.Seed] [Fintype t.K] [Fintype t.O] [Fintype t.M] [Fintype t.R] [Fintype C]
  [Inhabited t.R] [Nonempty t.Seed] [Nonempty t.K] (B9r : t.K → t.Sec → Raw)
/-- The terms of one key: 8 PRF, ITSR, 3 (w - 1) UD, w DSPR. -/
noncomputable def termsE (u : t.U) : ℝ :=
  prf Z.B11 (Z.C1 u) + prf Z.B12 (Z.C2 u) + Z.hops (Z.msE wd) B9r (Z.EEq (Z.playG u))
    + 2 * Z.hops (Z.msE wd) B9r (Z.ENe (Z.playG u)) + itsr Z.G (Z.redItsr u)
    + Z.udSum wd (Z.playG u) Y Eq + 2 * Z.udSum wd (Z.playG u) Y Ne + Z.dsSum wd (Z.playG u) Y
def RulesE (Q : ℕ) : Prop := ∀ u, itsrValid (Z.redItsr u) Q ∧
  (∀ R q, (Z.redUdE wd (Z.playG u) Y R q).Valid (Fintype.card t.Ad)) ∧
  ∀ j, (Z.redDsE wd (Z.playG u) Y j).Valid (Fintype.card t.Ad) ∧
    (Z.redDsE wd (Z.playG u) Y j).Names0 fun x => Z.emb (wd (j + 1) x)
theorem rulesE {Q : ℕ} (hQ : Z.Budget Q) : Z.RulesE wd Y Q :=
  fun u => ⟨Z.redItsr_valid u hQ, fun _ _ _ o => Z.askE_valid _ _ _ _ _ _ _ o,
    fun j => ⟨fun _ o => Z.askE_valid _ _ _ _ _ _ _ o, Z.redDsE_names wd _ Y j⟩⟩
theorem win_main (h0 : 0 < Z.X.w) (hf : Flat wd) (hB : ∀ k, Z.B9 k = sec (Z.msE wd) (B9r k)) :
    pr Z.Win ≤ cr Z.Htop Z.redCr + 3 * pr Z.HitT + ∑ u, Z.termsE wd Y B9r u := by
  let Eq := fun u (c : Co t C) => Z.EEq (Z.playG u) (c, (Z.B11 (c.2 u)).2.1) (Z.key c u).p (Z.key c u).S
  have s1 : pr Z.Win ≤ cr Z.Htop Z.redCr + (pr Z.HitT +
      ∑ u, pr fun c => Z.Cover u c (Z.key c u) ∨ Eq u c) := by
    refine le_trans (pr_mono fun c h => ?_) ((pr_or _ _).trans (add_le_add_right ((pr_or _ _).trans
      (add_le_add_right (pr_exists _) _)) _))
    refine (Z.win_split c h).imp_right ?_
    rintro (g | g | g)
    · exact .inl ⟨h.2.1, g⟩
    · exact .inr ⟨_, .inl g⟩
    · obtain ⟨x, hx⟩ := Z.pickE_some (Z.edge_of ((Z.play _).op_F (c, _) _ _ _) g)
      have e : (Z.playG (Z.tg c)).tf (c, (Z.B11 (c.2 (Z.tg c))).2.1) (Z.key c (Z.tg c)).p
        (Z.tb (Z.key c (Z.tg c)).p (Z.key c (Z.tg c)).S) (Z.key c (Z.tg c)).S = _ := if_pos (Z.base_win h)
      by_cases q : [x.2] = Z.msg (Z.key c (Z.tg c)).W (Z.key c (Z.tg c)).S (Z.eadr (Z.key c (Z.tg c)).W x.1)
      · exact .inr ⟨Z.tg c, .inr ⟨x, by rw [e]; exact hx, q⟩⟩
      · exact .inl (Z.ne_hit (Z.tg c) c ⟨x, by rw [e]; exact hx, q⟩).1
  have s2 : ∀ u, pr (fun c => Z.Cover u c (Z.key c u) ∨ Eq u c) ≤
      Z.termsE wd Y B9r u + 2 * pr (fun c => Z.HitT c ∧ Z.tg c = u) := fun u => by
    have a := abs_le.1 (Z.two_hops u _ B9r hB (Z.EEq (Z.playG u)) fun c sd s k => by
      unfold EEq; rw [(Z.playG_update u c sd s k).1, (Z.playG_update u c sd s k).2])
    have b := abs_le.1 (Z.two_hops u _ B9r hB (Z.ENe (Z.playG u)) fun c sd s k => by
      unfold ENe; rw [(Z.playG_update u c sd s k).1, (Z.playG_update u c sd s k).2])
    have c := pr_mono (Z.ne_hit u)
    have d := Z.hpE_top wd (Z.playG u) Y h0
    have e := abs_le.1 (Z.ud_all wd (Z.playG u) Y _root_.Eq h0)
    have f := abs_le.1 (Z.ud_all wd (Z.playG u) Y Ne h0)
    refine (pr_or _ _).trans ?_
    unfold termsE
    linarith [Z.last_le wd (Z.playG u) Y h0 hf, Z.cover_real u, a.2, b.1, d.1, d.2, e.2, f.1]
  have s3 := sum_le_sum fun u (_ : u ∈ univ) => s2 u
  rw [sum_add_distrib, ← mul_sum, ← pr_fib Z.tg univ (by simp)] at s3
  linarith
end Setup
end HashSigs.MarkingChances
