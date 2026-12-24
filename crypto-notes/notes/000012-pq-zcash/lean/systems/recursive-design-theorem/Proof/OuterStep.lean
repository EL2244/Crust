import Proof.ExtractorReads
import Proof.GameShares
/-! Step for outer proofs. -/
open Classical
set_option linter.deprecated false
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum TowerProofs.Rows.instDecidableEqD TowerProofs.Rows.instDecidableEqIn TowerProofs.Rows.instDecidableEqOut Option.instDecidableEq
namespace ReadStatement
open TowerProofs TowerField RecursiveGate RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren List
open RecursiveVerifier.WholeMessageStep (Wi ms)
open TowerProofs.BlakeCipher (ρ rho1)
section
variable {P : Hp} {σ : CompiledCircuits.Env} {B : ℕ → NodeText.Cu → Prop} {Ms} (O : P.Ok σ B Ms) (T : Tre P σ B Ms) (R : Rg)
attribute [local irreducible] Wp TowerProofs.mle Fr.cf Fr.M Fr.s6 Wf.M Finset.sum verUH in
theorem ver_log {d ky xs w} {n : Nm} (c : Sx.un (R.sh n.id) = some w) (k : w.okU ∧ (R.sh n.id).isRight = decide (w.s.k0 = 7)) (z : SzU w) (a : R.key.l = vk σ ky.l) (b : vk σ xs = n.x) : let s := NodeText.sp w.s d; let L := lq w.l0; let l := w.ls.map lq
    Wp σ B (verUL (qU w) w.s.gf s L l P (stp (sgU (qU w) w.s.gf s L l)) ky xs) fun y => let G := y.2.map fun u => (vk σ u.1, O.cl u.2.2); y.1.Ok σ R Ms ⟨n.m, n.d, G, vk σ y.1.v1.l, vk σ y.1.v2.l⟩ ∧ One O y.2 ∧ (R.Tru ⟨n.m, n.d, G, vk σ y.1.v1.l, vk σ y.1.v2.l⟩ →
      ∃ e a, AccStrict R.lay Ms n.id (fun l => T.Op (tdw w l)) (w.VU (R.kl n.id) fun _ => ProductDecider.Gm (R.C n.id)) G ((n.x, e), a)) := by
  have ly : R.ly n.id = w.shU 0 := by rw [Rg.ly, Sx.ly, c]; rfl
  have s : R.s n.id = w.s := (Sx.un_s c).1.symm
  have fr : R.fr n.id = w.N (R.kl n.id) (fun _ => ProductDecider.Gm (R.C n.id)) (vk σ xs) := by rw [Rg.fr, s]
  refine Wp.and (ver_uM R O c k z a b) ?_; rw [show stp (sgU (qU w) w.s.gf (NodeText.sp w.s d) (lq w.l0) (w.ls.map lq)) = steps (R.ly n.id).sg by rw [ly, sgU, flatMap_map, getLastD_map]; rfl, verUL]
  refine (ver_u2 O T (Y := R.lay) (x := n.id) k.1 z _ (R.kl n.id) (fun _ => ProductDecider.Gm (R.C n.id)) (z5 b) (D4_of (y := ky.l) (a.symm.trans (append_nil _).symm))).mono fun y ⟨j, t⟩ => ⟨j, ?_⟩
  unfold Rg.Tru Rg.cf; unfold TruU cfU at t
  simp only [RecursiveGate.pt, show ∀ G a b, Nm.id ⟨n.m, n.d, G, a, b⟩ = n.id from fun _ _ _ => rfl, c, fr, s, k.2, Option.elim, decide_eq_true_eq]
  exact fun u => b ▸ t u
end
theorem rg_sh {F : Fl} {κ i} (m : i ∈ (F.rg κ).ids) : i ∈ CompiledCircuits.DerivationTables.ids ∧ (F.rg κ).sh i = shOf (shapeE i) := by
  replace m := ids_mem.1 m; obtain ⟨s, m, rfl⟩ := m; have n : ((CompiledCircuits.DerivationTables.reg (S := shpR) F.b).toList.map (·.id)).Nodup := (by decide : CompiledCircuits.DerivationTables.ids.Nodup)
  refine ⟨?_, congrArg shOf ((congrArg _ (spec_mem n m)).trans ?_)⟩ <;> obtain ⟨j, u, rfl⟩ := mem_map.1 (List.mem_toArray.1 m); exacts [u, rfl]
theorem code_eq {i l} (m : i ∈ CompiledCircuits.DerivationTables.ids) (u : l ≤ (shw i).ls.length) : ((kd i).1 = i ∧ i < 66) ∧ codeN (kd i) l = codeU (shw i) (capR i) l :=
  have := (by decide : ∀ i ∈ CompiledCircuits.DerivationTables.ids, (kd i).1 = i ∧ i < 66) i m; ⟨this, by rw [codeN, this.1, if_pos ⟨m, u⟩]⟩
theorem seg_mono (w) : Monotone (segAt w) := monotone_nat_of_le_succ fun _ => by rw [segAt]; omega
/-- what the run returns, read off G -/
noncomputable def cwd (G : Sg) (o a n : ℕ) : List K := Rn (3 * n) fun j => cw (G.getD (a + j / 3) default).2 (o + j % 3)
theorem cwd_eq (G o a n) : Rn n (dE (cwd G o a n)) = cnf G o a n := map_congr_left fun i u => by
  have u := mem_range.1 u; simp (disch := omega) only [dE, cwd, show ∀ n (f : ℕ → K), Rn n f = NodeText.R n f from fun _ _ => rfl, get_R, if_pos, Nat.mul_add_mod, Nat.mul_add_div three_pos, Nat.mul_mod_right, Nat.mul_div_cancel_left _ three_pos]; rfl
noncomputable def hv (w : Shw) (G : Sg) : Hv := ⟨fun l => WholeMessageStep.w4 (G.getD (rootAt w l) default).1 0, fun l => cwd G (min w.s.gf 1) (coA w l) (lv w l).R, [], (G.getD (segAt w w.ls.length) default).1.take (3 * (lv w w.ls.length).k + 1)⟩
theorem hv_of (w G) : ∀ s j, w.ls.drop j = s → j ≤ w.ls.length → (hv w G).OfU G (min w.s.gf 1) s (lv w j).k (j + 1) (segAt w j)
  | [], j, a, u => by obtain rfl : j = w.ls.length := by have := congrArg length a; simp at this; omega
                      rfl
  | m :: s, j, a, _ => by
    have u : j + 1 ≤ w.ls.length := by have := congrArg length a; simp at this; omega
    have e : w.ls[j]? = some m := by have := congrArg (·[0]?) a; simpa using this
    obtain rfl : lv w (j + 1) = m := by simp [lv, e]
    exact ⟨rfl, cwd_eq .., by have := hv_of w G s _ (by rw [← tail_drop, a]; rfl) u; rwa [segAt, getD, getElem?_map, e] at this⟩
theorem shown_sp (i G t) : let z := shown i G t; let w := shw i; z.kind = kd i ∧ z.ds = (range' 0 (w.ls.length + 1)).map (fun l => (G.getD (rootAt w l) ([], 0)).2) ∧
    (∀ a < 256, ∀ j < 4, z.ctx.getD (4 * a + j) 0 = (G.getD a ([], 0)).2.l.getD j 0) ∧ ∀ j < 2048, ((z.ctx.drop 1024).getD j 0).toBitVec = (G.getD (segAt w w.ls.length) ([], 0)).1.getD j 0 := by
  have g : ∀ n (f : ℕ → U) t, ∀ j < n, (map f (range n) ++ t).getD j 0 = f j := fun n f t j l => by rw [getD_append _ _ _ _ (by simpa)]; simp [l]
  refine ⟨rfl, by rw [← range_eq_range']; rfl, fun a u j p => ?_, fun j p => ?_⟩ <;> simp only [shown, append_assoc]
  · rw [g _ _ _ _ (by omega), Nat.mul_add_div four_pos, Nat.div_eq_of_lt p, Nat.mul_add_mod, Nat.mod_eq_of_lt p, add_zero]
  · rw [drop_left' ((length_map _).trans length_range), g _ _ _ _ p]
variable {V : Validator} (cd : Coded V) {F : Fl} {κ : W} {f : Cf} {C : Set Call} {D : Finset (Rows.In × ChildLayoutSteps.Cell)}
def BadO (R : Rg) := CipherLift.sig.Rb (Bad R.lay (fun i => tdw (shw i)) R.VN (fun i U o => ∃ v, R.Tb i U o v) (1 / 2 ^ 132))
include cd
variable (j : C.InjOn (f · |>.1)) (s : CipherLift.Shows D (cf f)) (b : ∀ u ∈ C, CipherLift.Has D (toCu u)) (ea : ∀ u e, Ad (· ∈ D) u e → (∃ v ∈ C, e ∈ [v.k, v.p, v.q]) → u ∈ C)
include j s b ea
attribute [local irreducible] verUL shw capR codeU codeN passN Shw.TbU OutU RecursiveGate.cn dE Reads
theorem run_reads {R : Rg} (ok : R.Ok) (nb : ¬ BadO R D) {n : Nm} (m : n.id ∈ R.ids) (mi : n.id ∈ CompiledCircuits.DerivationTables.ids) (un : Sx.un (R.sh n.id) = some (shw n.id)) {P : Hp} {σ B} (O : P.Ok σ B (WB (cf f) (ofCu · ∈ C))) {y} (one : One O y) {e a}
    (ac : AccStrict R.lay (WB (cf f) (ofCu · ∈ C)) n.id (fun l => Opa (Ac f C) (tdw (shw n.id) l)) ((shw n.id).VU (R.kl n.id) fun _ => ProductDecider.Gm (R.C n.id)) (y.map fun u => (vk σ u.1, O.cl u.2.2)) ((n.x, e), a)) (ln : lenOk n.id (y.map (·.1.length))) (t) :
    let z := shown n.id (y.map fun u => (vk σ u.1, ofD (V4 σ u.2.1))) t; ∃ v, Reads V f C z z.ds 0 v ∧ RowsW (R.s n.id) (R.kl n.id) (ProductDecider.Gm (R.C n.id)) n.x (tabA n.id (v.getD · 0)) := by
  have h := (fit n.id).1; have hc : ¬ CipherLift.sig.Col (· ∈ D) := fun c => nb (.inl c); obtain ⟨_, ac⟩ := ac; dsimp only
  generalize hw : shw n.id = w at *; generalize hG : map _ y = G at ac
  have vn : R.VN n.id = w.VU (R.kl n.id) fun _ => ProductDecider.Gm (R.C n.id) := by rw [Rg.VN, if_pos m, Sx.VN, un]; rfl
  have ly : R.ly n.id = w.shU 0 := by rw [Rg.ly, Sx.ly, un]; rfl
  have l := h.2.1; obtain ⟨r, _, ⟨v, rw', tb⟩, tc⟩ := readout nb (Rg.VN_safe ok n.id) (one_of _ (by simp only [ly, Shw.shU]; split_ifs <;> simp only [forall_mem_append, forall_mem_flatMap, forall_mem_cons, mem_replicate] <;> simp <;> omega))
    (G := G) (a := ((n.x, e), a)) ⟨_, by rw [vn, hw]; exact ac.mono (wb_wl s b hc) fun _ _ _ _ => Exists.imp fun _ => And.imp_left (Pth.mono (ac_ad s b))⟩
  have R0 : (lv w 0).R = w.s.k0 := h.1.1.2.1.1; have mo := seg_mono w; have b0 := mo (Nat.zero_le w.ls.length); have z0 : 1 < segAt w 0 := by unfold segAt rowEval; split <;> omega
  obtain ⟨q, ou⟩ := vU_read (h := hv w G) (l3 := if w.s.zk then cwd G (min w.s.gf 1) (rowEval w + w.s.k0) 1 else [1, 0, 0]) h.1.1 l.1 ⟨rfl, rfl, R0 ▸ cwd_eq .., by split; exacts [(cons.inj (cwd_eq _ _ _ 1)).1, by rw [dE]; exact RowChecker.iF_one], hv_of w G _ 0 rfl (Nat.zero_le _)⟩ (vn ▸ tc)
  simp only [lenOk, hw, Bool.and_eq_true, decide_eq_true_eq, all_eq_true, mem_range, length_map] at ln
  have ki := (code_eq mi (Nat.zero_le _)).1; obtain ⟨z1, z2, z3, z4⟩ := shown_sp n.id (y.map fun u => (vk σ u.1, ofD (V4 σ u.2.1))) t; generalize shown .. = z at *; have cz := cd z (by rw [z1]; omega)
  have kz : shw z.kind = w := by rw [z1, ki.1, hw]
  rw [hw] at z2 z4
  have gy : ∀ a ≤ segAt w w.ls.length, ∃ u ∈ y, G.getD a default = (vk σ u.1, O.cl u.2.2) ∧ (y.map fun u => (vk σ u.1, ofD (V4 σ u.2.1))).getD a ([], 0) = (vk σ u.1, ofD (V4 σ u.2.1)) ∧ (y.map (·.1.length)).getD a 0 = u.1.length :=
    fun a u => ⟨y[a]'(by omega), getElem_mem _, by simp [← hG, show a < y.length by omega]⟩
  have co' : ∀ a ≤ segAt w w.ls.length, RecursiveGate.cn G a (min w.s.gf 1) = co z a := fun a u => by
    obtain ⟨g, g1, g2, g3, -⟩ := gy a u; have := h.2.2.1.1
    have : ∀ i < 4, (z.ctx.getD (4 * a + i) 0).toBitVec = cw (G.getD a default).2 i := fun i p => by
      rw [z3 a (by omega) i p, g3, g2]; have := (one g g1).1; generalize O.cl g.2.2 = c at this; rw [show V4 σ g.2.1 = RecursiveGate.uD (c 0).lo from congrArg RecursiveGate.uD this.symm]; interval_cases i <;> rfl
    rw [co, kz, RecursiveGate.cn, RecursiveVerifier.el, ← this _ (by omega), ← this _ (by omega), ← this _ (by omega)]; rfl
  rw [Sx.Tb, un] at tb; rw [z2]
  refine (reads_of (H := hv w G) (Ut := r.mapIdx _) h kz (fun l u => by rw [cz.1, z1, ← hw]; exact (code_eq mi (hw ▸ u)).2) cz.2 j (fun i u => ?_) (fun i u => (cwd_eq G _ (coA w i) _).trans (map_congr_left fun a p => co' (coA w i + a) ?_)) (fun i u => ?_)
    (fun zk => by rw [if_pos zk, coA, if_pos rfl, ← co' _ (by rw [segAt] at b0; omega)]; exact (cons.inj (cwd_eq _ _ _ 1)).1) tb ou).imp fun T g => ⟨g.1, by unfold tabA; rw [g.2]; exact rw'⟩
  · obtain ⟨g, g1, g2, g3, g4⟩ := gy (rootAt w i) (by cases i; exacts [z0.le.trans b0, mo (by omega)]); have L := ln.2 i (by omega); rw [g4] at L; have hb' : hb w i < 16 := by unfold hb; split <;> omega
    obtain ⟨u', m', e'⟩ := (one g g1).2 (by omega); have ll := congrArg length e'; rw [length_drop, vk, length_map] at ll
    obtain ⟨x', t', p1, p2, p3⟩ := wb_one (n := hb w i) m' (by dsimp only; omega); obtain ⟨r', r1, r2⟩ := Option.map_eq_some_iff.1 (getElem?_map.symm.trans (q i u))
    have p4 : x'.q = eW.symm (WholeMessageStep.w4 (ms r') 4) := by rw [p2, r2, hv]; dsimp only; rw [g2, ← e', RareEvents.w4_drop]
    refine ⟨x', t', r', by rw [show WholeMessageStep.dg (u', O.cl g.2.2) = _ from (one g g1).1] at p1; rw [g3]; exact p1, p4, ?_, fun q c => ?_⟩
    · rintro rfl zk a p; rw [p3 _ (by rw [hb, if_pos ⟨rfl, zk⟩]; omega), if_pos zk, show G.getD 1 default = _ from g2, ← e']; simp [p]
    rw [getD_eq_getElem?_getD, getElem?_mapIdx, r1, hw]
    refine ⟨fun e => (pick_spec e).imp fun _ => And.imp_left fun p => p.imp (N := fun e => ∃ v ∈ C, e ∈ [v.k, v.p, v.q]) (fun u _ e n a => have m := ea u e a n; ⟨⟨⟨m, ?_⟩, a.1⟩, fun i => ⟨u, m, getElem_mem _⟩⟩) ((p1.mem _ (.head _)).elim fun _ a => ⟨_, a.1.1, by simp [p4]⟩),
      fun e => have e := e.imp fun _ => And.imp_left (Pth.mono (ac_ad s b)); pick_eq e fun _ g => opa_one hc g e⟩
    obtain ⟨_, y, q⟩ := a.2; have o := CipherLift.own0 (u := toCu u) fun g => congrArg UInt64.toBitVec ((plain_iff.1 a.1).2 g); have := s (toCu u) _ (by rw [o]; exact y); rw [o] at this; exact eW.injective ((congrArg Rows.Out.lo this).symm.trans q)
  · have p := mem_range.1 p; cases i with
    | zero => rw [segAt] at b0; rw [coA, if_pos rfl]; omega
    | succ i => have := mo u; rw [segAt] at this; simp [lv, show i < _ from u] at this p; simp [coA]; omega
  · obtain ⟨g, -, g2, g3, -⟩ := gy _ le_rfl; have : (lv w w.ls.length).k = qU w := by rw [qU, lv]; induction w.ls using reverseRecOn <;> simp
    have := h.2.2.1.2; rw [g3] at z4; rw [nx, kz, if_pos rfl, hv, g2]; simp (disch := omega) only [dE, t3, eu, Function.comp, gt, z4]; rfl
theorem text_reads : let R := F.rg κ; R.Ok → ¬ BadO R D → ∀ (n : Nm) z, n.id ∈ R.ids → Text R f C n.id n.x z → ∃ v, Reads V f C z z.ds 0 v ∧ RowsW (R.s n.id) (R.kl n.id) (ProductDecider.Gm (R.C n.id)) n.x (tabA n.id (v.getD · 0)) := by
  rintro R ok nb n z m ⟨⟨σ, _, X⟩, x, o, d, tw, ky, xs, s0, t, rfl, st, k1, k2, ln, rfl, tr⟩
  obtain ⟨mi, sh⟩ := rg_sh m; obtain ⟨⟨⟨h, g⟩, -⟩, un, rg⟩ := fit n.id; rw [← sh] at un rg
  obtain ⟨A, one, ac⟩ := ver_log (okL x o tw) (treL rfl x o tw) R (n := n) un ⟨h, rg⟩ g k1 k2 s0 st; obtain ⟨_, _, ac⟩ := ac (tr _ _ _ _ rfl A); exact run_reads cd j s b ea ok nb m mi un _ one ac ln t
omit j s b ea
theorem outStep (w : World) : OutStep V := by
  have r : ρ ≤ 2 := by norm_num [ρ]
  have st := fun B => rb_step (B := B) (ε := 1 / 2 ^ 132 + 1 / 2 ^ 256) (u := 1 / 2 ^ 131) (v := 4 / 2 ^ 256) (by norm_num)
  refine ((w.1 _ _ CipherLift.bun (fun _ => rfl) (CipherLift.sig.Rb fun _ _ => False) (fun fl κ => BadO ((dec fl.tail).rg κ)) _ _ 4 (by have := rho1; positivity) (by have := rho1; positivity) Sig.not_rb_empty (st _ (fun _ _ => Fmt.card_of_ex (by positivity) nofun) nofun)
    (fun _ _ => st _ (bad_card (by positivity)) fun _ _ b => b.elim (fun ⟨_, _, _, _, a, _⟩ => a.1.2.wf) And.left) fun D _ n => ⟨(D.biUnion (CipherLift.sig.forb none)).map eW.symm.toEmbedding, ?_, fun κ m b => m (Finset.mem_map.2 ⟨_, bad_key (n <| .inl ·) b, rfl⟩)⟩).or
    (w.2.2 fun u => { u with t := 0 })).mono ?_ (by norm_num; linarith) (by norm_num; linarith)
  · rw [Finset.card_map, mul_comm]; exact Finset.card_biUnion_le_card_mul _ _ _ fun e _ => CipherLift.wt.hw _ e
  rintro fl κ E C ⟨j, ok, n, z, m, t, g⟩; refine or_iff_not_imp_right.2 fun ea D ⟨ω, e, gr, b, c⟩ => by_contra fun nb => g ?_
  subst e; have s : CipherLift.Shows D (cf (cmp (res ω ·))) := CipherLift.shows gr
  refine text_reads cd j s b (fun u d ⟨a, y, p, q⟩ ⟨v, r, o⟩ => ?_) ok nb n z m t
  obtain ⟨x, e, k⟩ := c _ p; change zc u = (CipherLift.own x).1 at e; unfold CipherLift.own at e; split at e; swap; exact k _ e
  have z : u.t = 0 := congrArg (fun z : Rows.In => (⟨z.ct.c⟩ : U)) e; have o' := CipherLift.own0 (u := toCu u) fun _ => congrArg UInt64.toBitVec z; have := s (toCu u) y (by rw [o']; exact p); rw [o'] at this
  have x' := not_not.1 ea { u with t := ⟨x.ct.c⟩ } (k _ ((congrArg (fun z : Rows.In => { z with ct := { z.ct with c := x.ct.c } }) e).trans rfl)) v r
  rw [← z] at x'; exact x' ((eW.injective ((congrArg Rows.Out.lo this).symm.trans q) : _ = d) ▸ o)
#print axioms outStep
end ReadStatement
