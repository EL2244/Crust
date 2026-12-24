import TowerProofs.MaskedTopFollows
/-! The masked TOP, assembled: VMT follows refMT. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open IP Fmt IndexMaps WeightExact
attribute [local irreducible] instFintypeQ
/-- further decidable facts -/
structure GoodU (f : Fmt) (P : SlotProgramsModel.Prog) (lb : ℕ) (q : Lv) : Prop where
  num : f.pl = true ∧ 0 < f.C ∧ q.fb = 1 ∧ q.np = 14 ∧ f.nm ≤ f.ns ∧ f.ns = 2 * 2 ^ (f.gg + lb)
  ct : ∀ l < 4, ∀ y < 128, ∀ t k, toK ((f.ct (8 * (128 * t + 2 * k + y / 32 % 2) + y / 64 * 4 + y % 4)).testBit (y % 32 / 4 * 4 + l)) = KL.cb P l t k y
namespace Cx
variable {Msg Cell γ : Type} [Fintype Cell] {C : Cx Msg Cell} {f : Fmt} {P TB D lb q u r p v s} (h : GoodT f P TB D lb q u r p v s) (y : GoodU f P.z12 lb q) (t : Tabs f P.z12 TB C.tv)
local notation "S0" => C.c.src f.X
include h
theorem omT (nu rho : LV) (a : f.sp ≤ nu.length) (b : rho.length = f.sp) : KL.omS (kl f) P ((C.dl nu).take f.sp) (C.dl rho) = C.D ({ f with cls := fun s => if s = 12 then P.cls.getD 12 0 else f.cls s }.omega nu rho) := by
  refine Eq.trans ?_ (d_omega C.tv C.ρ { f with cls := fun s => if s = 12 then P.cls.getD 12 0 else f.cls s } (L := kl f) (P := P) ⟨rfl, h.x.fit.p.2.1, fun s => ?_⟩ h.x.fit.n.1 (fun s l => ⟨?_, KL.up_le h.ok.2 s l⟩) a b.ge).symm
  · simp only [KL.omS, kl, List.take_take, min_eq_left (Nat.sub_le _ _)]; rfl
  · simp only [h.x.fit.p.2.2, z12_cls]; split_ifs with y; exacts [y ▸ rfl, rfl]
  · have := (h.ok.2.cls.2.2 s l).1; rw [z12_cls, z12_up _ l] at this; split_ifs at this with y; exacts [y ▸ h.num.2.2.2.2.2.2.1, this]
include y t
attribute [local irreducible] layersT treeT postT batchT mlayersX mptreeX mpostX mbatchX omega pw prT psum AV.sum in
theorem midM_tr {S : LV} {nv} {L : ℕ → Q × Q} (ls : f.nm ≤ S.length) (hL : ∀ i < 2 ^ (f.gg + lb), L i = (C.D (g S (2 * i)), C.D (g S (2 * i + 1)))) :
    C.Tr γ (f.midM D (P.cls.getD 12 0) lb S) ((mkT C.c f P D lb).midX C.dK S0 f.X IndexMaps.ns (plM f P.z12).rot (slotM f P.z12 TB (C.dl S)) (KL.omS (kl f) P) (w1s (bmT f)) nv (pick 0 · [7, 6, 5, 2, 1, 0]) (pick 0 · [10, 9, 8, 4, 3]) tfQ L)
      (C.RRT nv (fun a b => b.2 = C.D a.2 ∧ ∀ u : LV, b.1 (C.dl u) = C.D (a.1 u)) (1 + 2)) := by
  have z := h.x.fit.n; have n := h.num.1
  have A := hp (C := C) ⟨t.n, ⟨rfl, h.x.fit.e.2.2.2.2.2.1, rfl, y.num.2.1, le_trans (Nat.le_add_right _ _) z.2.2.2.1, z.2.2.1⟩, y.ct⟩ h.ok.2 y.num.1 h.x.nt
  have T := hT C h.x.fit h.ok.2 t.p [] ls
  have O := omT (C := C) h
  generalize KL.omS (kl f) P = om at O ⊢
  unfold midM
  show C.Tr γ _ (
  (chalL 0 (C.c.rd (5 + f.X) fun w (i : Fin (9 + f.NT + 13)) => w i) fun t => mlayersX (n := f.sp) C.dK S0 f.X (fun i => brev f.sp (D.lw i)) (fun i j => brev f.sp (D.lp i j)) (9 + f.NT) IndexMaps.ns (plM f P.z12).rot (klp f) 3 (List.ofFn t) (AV.c 0)).bind fun l => chalL 0 (C.c.rd (f.gg + lb + f.X) fun w (i : Fin 2) => w i) fun φ =>
  (mptreeX C.dK S0 f.X (fun i => brev f.sp (D.lw i)) (fun i j => brev f.sp (D.lp i j)) (ktT f lb) (kpT f lb) (f.gg + lb) [] (AV.c (∏ i ∈ range (2 ^ (f.gg + lb)), (φ 0 + (L i).1 + φ 1 * (L i).2)))).bind fun t => send 8 fun u => check ((l.2 ++ t.2).length + 5 ≤ nrT f lb) <| chalL 0 (C.c.rd (lg (f.gg + nrT f lb) + f.X) fun w => ((w (f.sp + f.gg), fun i : Fin f.sp => w i), fun i : Fin f.gg => w (f.sp + i))) fun b =>
  let r := (l.2 ++ t.2).length; let F : AV Q f.sp := AV.sum (r + 5) fun i => b.1.1 ^ (i + 1) • if i < r then (l.2 ++ t.2).getD i (AV.c 0) else if i < r + 4 then (l.1 (i - r)).2 else t.1.2 + AV.c (φ 0)
  bindR (mpostX (n := nv) C.dK S0 f.X (fun i => 256 * bmT f + i) f.gg f.sp (10 + lg f.nu) (slotM f P.z12 TB (C.dl S)) (List.ofFn b.2) (t.1.1.take f.gg) (om (List.ofFn b.1.2)) (tenE 0 (swT (f.sp - 1 - lb) (t.1.1.drop f.gg) (φ 1))) (fun p => F.1 (eqT p) + F.1 0) (b.1.1 ^ (r + 5))
    (AV.c (F.1 0) + AV.sum (r + 5) fun i => b.1.1 ^ (i + 1) • if i < r then AV.c 0 else if i < r + 4 then AV.M (fun i => 256 * bmT f + i) 0 (C.dK u) (i - r) else AV.c 0)) fun y =>
  mbatchX C.dK S0 f.X (fun i => 256 * bmT f + i) (pick 0 · [7, 6, 5, 2, 1, 0]) (pick 0 · [10, 9, 8, 4, 3]) tfQ (26 + 3 * f.gg + 3 * f.sp + 2 * lg f.nu) 6 (fun i => if i = 0 then y.2 else if i = 1 then AV.c 0 else AV.M (fun i => 256 * bmT f + i) 0 (C.dK u) (i - 2))
    fun i => if i = 0 then y.1.1 else if i = 1 then ⟨0, fun _ => 0, w1s (bmT f) y.1.2, fun _ => 0⟩ else (l.1 (i - 2)).1) _
  refine Tr.bind (R := C.RRT f.sp (fun a b => ∀ j, C.RC f (a j).1 (b j).1 ∧ C.RV f.sp (a j).2 (b j).2.1) (2 * 3 + 1)) (tr_raw fun o l w hw => ?_) ?_
  · rw [ofFn_0 _ l hw le_rfl, List.take_of_length_le (by rw [dl_len, l])]; exact layersT_tr A 3 (by omega) o _ _ (.c rfl)
  rintro l l' ⟨y1, y2, y3⟩
  refine tr_raw fun c _ w hw => Tr.bind (treeT_tr (f.gg + lb) [] _ _ (.c ?_)) ?_
  · rw [D_prT]; exact prod_congr rfl fun i m => by beta_reduce; rw [hL i (mem_range.mp m), hw _ (Fin.is_lt _), hw _ (Fin.is_lt _)]; simp [g]; ring
  rintro a ⟨⟨_, V⟩, t2⟩ ⟨⟨rfl, tl, z1⟩, z2, z3⟩
  have ap := List.rel_append y2 z2
  have le : (l.2 ++ a.2).length + 5 ≤ nrT f lb := le_trans (by rw [List.length_append, y3, z3]; omega) (le_max_right _ _)
  dsimp only at ap ⊢
  rw [← ap.length_eq]
  generalize (l.2 ++ a.2).length = k at le ⊢
  refine tr_snd (n := 4) fun m _ => ?_
  rw [check, if_pos le]
  refine tr_raw fun d ld o ho => ?_
  simp only [ofFn_0 f.sp ld ho (by omega), ofFn_w f.sp f.gg ld ho (by omega), ho _ (Nat.lt_succ_self _), hw _ (Fin.is_lt _)]
  have pt := fun i (e : i < k + 5) => (pw_tail (C := C) (g d (f.sp + f.gg)) (k + 5) e).symm
  have FV := RV.sum (N := k + 5) fun i e => RV.smul (pt i e) (.ite (c := i < k) (rv_get ap i) (.ite (c := i < k + 4) (y1 (i - k)).2 (z1.add (.c (t := g c 0) rfl))))
  rw [pt (k + 4) (Nat.lt_succ_self _), ← dl_take a.1.1]
  refine (postT_tr T (fun rho e => ⟨O d rho (by omega) e, ?_, FV.dual e⟩) ((RV.c FV.zero).add (.sum fun i e => .smul (pt i e) (.ite (.c rfl) (.ite (.M m) (.c rfl)))))).bR ?_
  · have := tenE_last (C.D (g c 1)) (C.dl (List.replicate (f.sp - 1 - lb) 0 ++ a.1.1.drop f.gg)) (C.dl rho) (by simp [dl_len, tl]; omega)
    rw [dl_len, show List.length _ = f.sp - 1 by simp [tl]; omega, ← D_g, ← D_eqp] at this
    simp only [D_dot, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, D_mul, D_add, D_1, add_zero, ← this]
    simp [swT, eqP, dl]
  rintro x ⟨⟨X, _⟩, U⟩ ⟨x1, rfl, x3⟩
  refine batchT_tr (k := ⟨f, false, 0, #[], #[]⟩) (fun i _ => by rw [TF, show f.CB = cbQ from h.ok.1]; rfl) (fun i => .ite x3 (.ite (.c rfl) (.M m))) fun i => ?_
  split_ifs; exacts [x1, ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => D_w1T ..⟩, (y1 _).1]
attribute [local irreducible] midM foldT levels pins MkT.midX mfoldX opnX LvX.comX LvX.qryX tl chalL wts ip dual in
theorem runMT_tk {nw xT un} (hx : ∀ (zs c : LV) Zm, zs.length = 7 → c.length = nw → mle (C.dl zs ++ [C.D Zm]) ((lvM C.c un f q p).dec (C.enc (C.dl c))) = C.D (xT zs Zm c)) (e : f.lv = q :: u :: r) :
    C.TK γ (f.runMT D (P.cls.getD 12 0) lb q nw xT) (VMT C.c C.dK un f P TB D lb q u r p v s).bind fun z o => o = (C.x,
      ((C.dl z.2.1).take 7 ++ [C.D z.1]) :: cutL ((lvs C.c C.dK f 1 (u :: r) (v :: s)).map (·.R)) ((C.dl z.2.1).drop 7), trunc f.mf (C.dK (C.enc (C.dl z.2.2)))) := by
  obtain ⟨-, -, l1, l2, -, nv, -, -, n1, n2, n3, -, n4, up⟩ := h.lv
  have HL := hLs C h.ok.1 1 7 u r s _ (hLU C h.ok.1 one_ne_zero ⟨n1.1, n2, n1.2.1, n1.2.2.1, n1.2.2.2.1, n3⟩ (by unfold Num at n1; omega)) up
  obtain ⟨-, -, y1, y2, y3, y4⟩ := y.num
  show C.TK _ _ (fun k => IOP.bind (VMT C.c C.dK un f P TB D lb q u r p v s) k) _
  simp only [VMT, MkT.VX, IOP.bind, com_bind, andThen_bind, OracleSection.assoc, qry_bind, bind_andThen]
  refine TK.bind (pinsT h y2 un) fun Pn d pd => TK.bind (tk_st _) ?_
  rintro S _ ⟨rfl, ls, es⟩
  have b : ∀ i < f.ns, C.dK C.x i = C.D (g S i) := fun i l => by rw [D_g, ← es]; simp [ReferenceVerifier.R, l]
  rw [show words C.dK f C.x = C.dl S from es]
  refine TK.bind (tk_lag 14) fun _ _ _ => TK.bind (midM_tr h y t (ls ▸ y3) fun i l => by rw [b _ (by omega), b _ (by omega)]) ?_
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
attribute [local irreducible] runMT VMT
/-- no sealed columns -/
theorem runMT0 (e : f.lv = q :: u :: r) : ∃ o, C.Run (VMT C.c C.dK (unK C.dK (C.enc (C.dl KY0))) f P TB D lb q u r p v s) (f.refMT D (P.cls.getD 12 0) lb false) (C.x, o) := by
  have := runMT_tk h y t (fun zs c Zm a b => dec0 (decM q p KY0 zs (c ++ List.replicate 5 0) Zm a (by simp [b])) b) e 0 .ret [] _ fun b x => by rw [show b = _ from x]; exact Run.ret
  rw [bind_ret', List.append_nil] at this; rw [refMT, e, if_neg Bool.false_ne_true]; exact ⟨_, this⟩
/-- sealed columns: the key comes first -/
theorem runMT1 (e : f.lv = q :: u :: r) : ∃ ky o, C.Run (.send 74 fun ky => (VMT C.c C.dK (unK C.dK ky) f P TB D lb q u r p v s).bind fun o => .ret (ky, o)) (f.refMT D (P.cls.getD 12 0) lb true) (ky, C.x, o) := by
  have := runMT_tk h y t (fun zs c Zm => decM q p (vars 0 37) zs c Zm) e 37 (fun o => .ret (C.enc (C.dl (vars 0 37)), o)) [] _ fun b x => by rw [show b = _ from x]; exact Run.ret
  rw [List.append_nil, dl_vars] at this; rw [refMT, e, if_pos rfl]; exact ⟨_, _, .snd (v := 0) (n := 37) this⟩
#print axioms runMT0
#print axioms runMT1
end Cx
end TowerProofs.ReferenceVerifier
