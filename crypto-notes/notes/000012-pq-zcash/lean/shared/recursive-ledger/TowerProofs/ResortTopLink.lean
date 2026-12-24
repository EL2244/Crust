import TowerProofs.ResortTopLemmas
import TowerProofs.LiftTopLink
/-! The link for the re-sorting top: VMS follows refMS. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open IP Fmt IndexMaps WeightExact
attribute [local irreducible] instFintypeQ
namespace Cx
variable {Msg Cell α β γ σ τ : Type} [Fintype Cell] {C : Cx Msg Cell} {f : Fmt} {n : ℕ} {x : PV} {F : AV Q n} {sw : ℕ → ℕ} {sp : ℕ → ℕ → ℕ}
local notation "S0" => C.c.src f.X
attribute [local irreducible] treeT mptreeX mleT prT in
theorem sortT_tr {D lb la} {S : LV} (k : lb + 4 ≤ f.sp) (b : ∀ i < 2 * (2 ^ (f.gg + lb) + 2 ^ la + 2 ^ (f.gg + lb)), C.dK C.x i = C.D (g S i)) :
    C.Tr γ (f.sortT (fun i => brev f.sp (D.lw i)) (fun i j => brev f.sp (D.lp i j)) lb la S) (preS C.c C.dK f D lb la C.x) (C.RRT f.sp (fun a b => ∀ j, C.RM f (a j).1 (b j).1 ∧ C.RV f.sp (a j).2 (b j).2.1) (f.gg + lb + (4 + 0 + 1))) := by
  have p0 := Nat.two_pow_pos (f.gg + lb)
  unfold sortT preS msortX
  refine tr_raw fun d ld w hw => ?_
  have w0 := hw 0 (by omega); have w1 := hw 1 (by omega); have w2 := hw 2 (by omega)
  simp only [fac, Fin.val_zero, Fin.val_one, Fin.val_two, w0, w1, w2]
  generalize g d 1 = de
  have m : ∀ (r : LV) o j, r.length = j → o + 2 ^ j ≤ 2 ^ (f.gg + lb) + 2 ^ la → mle (C.dl r) (fun J => (prS C.dK C.x (o + brev j J)).1 + C.D de * (prS C.dK C.x (o + brev j J)).2) =
      C.D (mleT (fun i => dot [(de, S.toArray.getD (2 * i + 1) 0)] (S.toArray.getD (2 * i) 0)) r o) := fun r o j l u => by
    rw [D_mleT, l]; exact congrArg _ (funext fun J => by have := brev_lt j J; rw [prS, b _ (by omega), b _ (by omega)]; simp [g]; ring)
  refine (treeT_tr _ [] _ _ (.c ?_)).bR ?_
  · rw [D_prT]; exact prod_congr rfl fun i e => by
      have := mem_range.mp e; have := Nat.two_pow_pos la
      rw [zero_add, prS, prS]; dsimp only; rw [b _ (by omega), b _ (by omega), b _ (by omega)]; simp [g]; ring
  rintro ⟨c, o⟩ ⟨_, O⟩ ⟨rfl, lc, vo⟩
  replace lc : c.length = f.gg + lb := by simpa using lc
  refine tr_snd (n := 1) fun y _ => (pq_tr _ _ (.M y)).bind ?_
  rintro q ⟨_, V⟩ ⟨rfl, lq, z⟩
  refine tr_snd (n := 1) fun u _ => tr_res (j := 4 + 0) (z.add (.smul (m _ _ _ lq le_rfl) (.M u))) ((treeT_tr 4 c _ _ (.M u)).bR ?_)
  rintro t ⟨_, U⟩ ⟨rfl, lt, v⟩
  have E : ∀ e : Tm, C.RM f ⟨c.take f.gg, fun rho => eqp (List.replicate (f.sp - 4 - lb + 2) 0 ++ (c.drop f.gg ++ [e])) rho * dot [(g rho (f.sp - 1), de + 1)] 1, fun _ => 0⟩
      ⟨(C.dl c).take f.gg, tenE 0 (swT (f.sp - 4 - lb + 2) ((C.dl c).drop f.gg ++ [C.D e]) (C.D de)), fun _ => 0⟩ := fun e => ⟨(dl_take ..).symm, fun rho l => ⟨by
    have := tenE_last (C.D de) (C.dl (List.replicate (f.sp - 4 - lb + 2) 0 ++ (c.drop f.gg ++ [e]))) (C.dl rho) (by simp [dl_len, lc]; omega)
    rw [dl_len, show List.length _ = f.sp - 1 by simp [lc]; omega, ← D_g, ← D_eqp] at this
    simp only [D_dot, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, D_mul, D_add, D_1, add_zero, ← this]
    simp [swT, eqP, dl], rfl⟩⟩
  refine tr_0 fun j => ?_
  by_cases j0 : j = 0
  · rw [if_pos j0, if_pos j0]; exact ⟨⟨(E 0).1, fun rho l => ⟨((E 0).2 rho l).1, by simp only [D_mul, D_add, D_1, D_eqp, ← D_g]; simp [dl]⟩⟩, vo.add (.c (by rw [← D_g]; simp; ring))⟩
  rw [if_neg j0, if_neg j0]
  by_cases j1 : j = 1
  · rw [if_pos j1, if_pos j1]; exact ⟨E 1, .M y⟩
  rw [if_neg j1, if_neg j1]
  refine ⟨⟨(dl_take ..).symm, fun rho l => ⟨rfl, by simp [D_eqp, dl]⟩⟩, v.add (.c ?_)⟩
  rw [D_mleT, dl_drop, show List.length _ = 4 by simp [lt, lc]]
  exact congrArg _ (funext fun J => by rw [kc, zero_add]; split_ifs; exacts [by rw [D_add, D_g]; rfl, rfl, rfl])
variable {P TB D lb la q u r p v s} (h : GoodT f P TB D (lb + 4) q u r p v s) (y : GoodL f P.z12 lb la q) (t : Tabs f P.z12 TB C.tv)
include h y t
attribute [local irreducible] layersL sortT postL batchT mlayersX preS mpostGX mbatchX omega pw psum AV.sum in
theorem midS_tr {S : LV} {nv} (ls : f.nm ≤ S.length) (hL : ∀ i < f.ns, C.dK C.x i = C.D (g S i)) :
    C.Tr γ (f.midS D (P.cls.getD 12 0) lb la S) ((mkS C.c f P D lb).midX C.dK S0 f.X IndexMaps.ns (plH f P.z12).rot (slotH f P.z12 TB (C.dl S)) (KL.omS (kl f) P) (w1s (bmT f)) nv (pick 0 · [7, 6, 5, 2, 1, 0]) (pick 0 · [10, 9, 8, 4, 3]) tfQ
      (preS C.c C.dK f D lb la C.x)) (C.RRT nv (fun a b => b.2 = C.D a.2 ∧ ∀ u : LV, b.1 (C.dl u) = C.D (a.1 u)) (1 + 2)) := by
  have z := h.x.fit.n
  have A := hp (C := C) ⟨t.n, ⟨rfl, h.x.fit.e.2.2.2.2.2.1, rfl, y.num.2.1, le_trans (Nat.le_add_right _ _) z.2.2.2.1, z.2.2.1⟩, y.ct⟩ h.ok.2 y.num.1 h.x.nt
  have T := hT C h.x.fit h.ok.2 t.p [] ls
  have O := omT (C := C) h
  generalize KL.omS (kl f) P = om at O ⊢
  unfold midS
  show C.Tr γ _ (
  (chalL 0 (C.c.rd (5 + f.X) fun w (i : Fin (9 + f.NT + 13)) => w i) fun t => mlayersX (n := f.sp) C.dK S0 f.X (fun i => brev f.sp (D.lw i)) (fun i j => brev f.sp (D.lp i j)) (9 + f.NT) IndexMaps.ns (plH f P.z12).rot (klp f) 3 (List.ofFn t) (AV.c 0)).bind fun l => (preS C.c C.dK f D lb la C.x).bind fun t => send 8 fun u => check ((l.2 ++ t.2).length + 4 + 3 ≤ max f.sp (19 + f.gg + lb)) <| chalL 0 (C.c.rd (lg (f.gg + max f.sp (19 + f.gg + lb)) + f.X) fun w => ((w (f.sp + f.gg), fun i : Fin f.sp => w i), fun i : Fin f.gg => w (f.sp + i))) fun b =>
  let r := (l.2 ++ t.2).length; let F : AV Q f.sp := AV.sum (r + 4 + 3) fun i => b.1.1 ^ (i + 1) • if i < r then (l.2 ++ t.2).getD i (AV.c 0) else if i < r + 4 then (l.1 (i - r)).2 else (t.1 (i - (r + 4))).2
  bindR (mpostGX (n := nv) C.dK S0 f.X (fun i => 256 * bmT f + i) f.gg f.sp (10 + lg f.nu) (slotH f P.z12 TB (C.dl S)) (3 + 1) (fun k => if k < 3 then b.1.1 ^ (r + 4 + k + 1) else 1)
    (fun k => if k < 3 then (t.1 k).1 else ⟨List.ofFn b.2, om (List.ofFn b.1.2), fun p => F.1 (eqT p) + F.1 0⟩)
    (AV.c (F.1 0) + AV.sum (r + 4 + 3) fun i => b.1.1 ^ (i + 1) • if i < r then AV.c 0 else if i < r + 4 then AV.M (fun i => 256 * bmT f + i) 0 (C.dK u) (i - r) else AV.c 0)) fun y =>
  mbatchX C.dK S0 f.X (fun i => 256 * bmT f + i) (pick 0 · [7, 6, 5, 2, 1, 0]) (pick 0 · [10, 9, 8, 4, 3]) tfQ (26 + 3 * f.gg + 3 * f.sp + 2 * lg f.nu) 6 (fun i => if i = 0 then y.2 else if i = 1 then AV.c 0 else AV.M (fun i => 256 * bmT f + i) 0 (C.dK u) (i - 2))
    fun i => if i = 0 then y.1.1 else if i = 1 then ⟨0, fun _ => 0, w1s (bmT f) y.1.2, fun _ => 0⟩ else (l.1 (i - 2)).1) _
  refine Tr.bind (R := C.RRT f.sp (fun a b => ∀ j, C.RC f (a j).1 (b j).1 ∧ C.RV f.sp (a j).2 (b j).2.1) (2 * 3 + 1)) (tr_raw fun o l w hw => ?_) ?_
  · rw [ofFn_0 _ l hw le_rfl, List.take_of_length_le (by rw [dl_len, l])]; exact layersL_tr A 3 (by omega) o _ _ (.c rfl)
  rintro l l' ⟨y1, y2, y3⟩
  refine Tr.bind (sortT_tr y.num.2.2.2.2.2.2.1 (y.num.2.2.2.2.2.1 ▸ hL)) ?_
  rintro a a' ⟨z1, z2, z3⟩
  have ap := List.rel_append y2 z2
  have le : (l.2 ++ a.2).length + 4 + 3 ≤ max f.sp (19 + f.gg + lb) := le_trans (by rw [List.length_append, y3, z3]; omega) (le_max_right _ _)
  dsimp only
  rw [← ap.length_eq]
  generalize (l.2 ++ a.2).length = k at le ⊢
  refine tr_snd (n := 4) fun m _ => ?_
  rw [check, if_pos le]
  refine tr_raw fun d ld o ho => ?_
  simp only [ofFn_0 f.sp ld ho (by omega), ofFn_w f.sp f.gg ld ho (by omega), ho _ (Nat.lt_succ_self _)]
  have pt := fun i (e : i < k + 4 + 3) => (pw_tail (C := C) (g d (f.sp + f.gg)) (k + 4 + 3) e).symm
  have FV := RV.sum (N := k + 4 + 3) fun i e => RV.smul (pt i e) (.ite (c := i < k) (rv_get ap i) (.ite (c := i < k + 4) (y1 (i - k)).2 (z1 (i - (k + 4))).2))
  refine (postL_tr T (fun i => ?_) ((RV.c FV.zero).add (.sum fun i e => .smul (pt i e) (.ite (.c rfl) (.ite (.M m) (.c rfl)))))).bR ?_
  · by_cases e : i < 3
    · simp only [if_pos e]; exact ⟨pt _ (by omega), (z1 i).1⟩
    · simp only [if_neg e]; exact ⟨rfl, rfl, fun rho e => ⟨O d rho (by omega) e, FV.dual e⟩⟩
  rintro x ⟨⟨X, _⟩, U⟩ ⟨x1, rfl, x3⟩
  refine batchT_tr (k := ⟨f, false, 0, #[], #[]⟩) (fun i _ => by rw [TF, show f.CB = cbQ from h.ok.1]; rfl) (fun i => .ite x3 (.ite (.c rfl) (.M m))) fun i => ?_
  split_ifs; exacts [x1, ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => D_w1T ..⟩, (y1 _).1]
attribute [local irreducible] midS foldT levels pins MkG.midX mfoldX opnX LvX.comX LvX.qryX tl chalL wts ip dual in
theorem runMS_tk {nw xT un} (hx : ∀ (zs c : LV) Zm, zs.length = 7 → c.length = nw → mle (C.dl zs ++ [C.D Zm]) ((lvM C.c un f q p).dec (C.enc (C.dl c))) = C.D (xT zs Zm c)) (e : f.lv = q :: u :: r) :
    C.TK γ (f.runMS D (P.cls.getD 12 0) lb la q nw xT) (VMS C.c C.dK un f P TB D lb la q u r p v s).bind fun z o => o = (C.x,
      ((C.dl z.2.1).take 7 ++ [C.D z.1]) :: cutL ((lvs C.c C.dK f 1 (u :: r) (v :: s)).map (·.R)) ((C.dl z.2.1).drop 7), trunc f.mf (C.dK (C.enc (C.dl z.2.2)))) := by
  obtain ⟨-, -, l1, l2, -, nv, -, -, n1, n2, n3, -, n4, up⟩ := h.lv
  have HL := hLs C h.ok.1 1 7 u r s _ (hLU C h.ok.1 one_ne_zero ⟨n1.1, n2, n1.2.1, n1.2.2.1, n1.2.2.2.1, n3⟩ (by unfold Num at n1; omega)) up
  obtain ⟨-, -, y1, y2, y3, -⟩ := y.num
  show C.TK _ _ (fun k => IOP.bind (VMS C.c C.dK un f P TB D lb la q u r p v s) k) _
  simp only [VMS, MkG.VX, IOP.bind, com_bind, andThen_bind, OracleSection.assoc, qry_bind, bind_andThen]
  refine TK.bind (pinsT h y2 un) fun Pn d pd => TK.bind (tk_st _) ?_
  rintro S _ ⟨rfl, ls, es⟩
  have b : ∀ i < f.ns, C.dK C.x i = C.D (g S i) := fun i l => by rw [D_g, ← es]; simp [ReferenceVerifier.R, l]
  rw [show words C.dK f C.x = C.dl S from es]
  refine TK.bind (tk_lag 14) fun _ _ _ => TK.bind (midS_tr h y t (ls ▸ y3) b) ?_
  rintro ⟨⟨cj, v0⟩, rs⟩ ⟨⟨A0, _⟩, Fs⟩ ⟨⟨rfl, c2⟩, c3, c4⟩
  simp only [check, ← c3.length_eq, c4, le_refl, if_true, IP.andThen]
  refine TK.bind (foldT_tr y2.symm (by rw [← l2.2.2.2.1, ← l2.1]; rfl) pd.2 (rv_get c3)) ?_
  rintro ⟨zs, v3, cc, Zm, AL⟩ ⟨_, _, _, bl⟩ ⟨d1, rfl, ⟨F, d2, rfl⟩, rfl, d3⟩
  dsimp only at d1 d2 d3 c2 ⊢
  obtain ⟨π, e1, e2⟩ := qchT (C := C) h ⟨y1, y2⟩ un
  rw [← d1] at HL
  rw [e]
  refine TK.bind (pins_tk HL.hd) fun P' d' p' => ?_
  refine qryRead (k := ⟨f, false, 0, #[], #[]⟩) (r0 := 7) y2.symm l2.2.1 e1 e2 (fun c l => hx zs c Zm d1 l) ⟨pd.1, fun j l => (pd.2 j l).1.2.2⟩ d3 fun o w A' z => ?_
  refine TK.bind (levels_tk r _ 1 u _ P' d' zs _ A' _ _ HL p' ?_) ?_
  · rintro _ l ⟨w, rfl⟩
    have e8 : ∀ w, (C.dl zs ++ [C.D Zm] ++ w).drop 8 = w := fun w => List.drop_left' (by simp [dl_len, d1])
    rw [d1, z _ l, e8, SS_app, List.drop_left' d1, show C.dl zs ++ C.dl w = C.dl (zs ++ w) from List.map_append.symm, c2, CharTwo.sub_eq_add,
      d2.dual (by show _ = 8 + 2 + (p.nv - 10); rw [List.length_append] at l; omega)]
    simp only [SS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, D_add, D_1]; ring
  · rintro ⟨_, _⟩ _ ⟨⟨w, rfl⟩, rfl⟩ _ _ _ _ x
    refine x _ ?_
    show _ = (C.x, ((C.dl (zs ++ w)).take 7 ++ [C.D Zm]) :: _, _)
    simp only [d1]; rw [show (C.dl (zs ++ w)).take 7 = C.dl zs by simp [dl, ← d1]]; rfl
attribute [local irreducible] runMS VMS
/-- no sealed columns -/
theorem runMS0 (e : f.lv = q :: u :: r) : ∃ o, C.Run (VMS C.c C.dK (unK C.dK (C.enc (C.dl KY0))) f P TB D lb la q u r p v s) (f.refMS D (P.cls.getD 12 0) lb la false) (C.x, o) := by
  have := runMS_tk h y t (fun zs c Zm a b => dec0 (decM q p KY0 zs (c ++ List.replicate 5 0) Zm a (by simp [b])) b) e 0 .ret [] _ fun b x => by rw [show b = _ from x]; exact Run.ret
  rw [bind_ret', List.append_nil] at this; rw [refMS, e, if_neg Bool.false_ne_true]; exact ⟨_, this⟩
/-- sealed columns: the key comes first -/
theorem runMS1 (e : f.lv = q :: u :: r) : ∃ ky o, C.Run (.send 74 fun ky => (VMS C.c C.dK (unK C.dK ky) f P TB D lb la q u r p v s).bind fun o => .ret (ky, o)) (f.refMS D (P.cls.getD 12 0) lb la true) (ky, C.x, o) := by
  have := runMS_tk h y t (fun zs c Zm => decM q p (vars 0 37) zs c Zm) e 37 (fun o => .ret (C.enc (C.dl (vars 0 37)), o)) [] _ fun b x => by rw [show b = _ from x]; exact Run.ret
  rw [List.append_nil, dl_vars] at this; rw [refMS, e, if_pos rfl]; exact ⟨_, _, .snd (v := 0) (n := 37) this⟩
#print axioms runMS0
#print axioms runMS1
end Cx
end TowerProofs.ReferenceVerifier
