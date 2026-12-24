import TowerProofs.MaskedTopLink
/-! Masked formats without sealed columns: the verifier is VMX's body under the zero key. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open IP Fmt WeightExact
attribute [local irreducible] instFintypeQ
def Fmt.xU (f : Fmt) (zs : LV) (Zm : Tm) (c : LV) : Tm := let ms := (R 16).map fun j => mat fun i => if i / 8 % 8 = j % 8 then f.TF (j / 8 * 16 + i / 64 * 8 + i % 8) else 0
  let a := fun j i => Tm.view (ms.getD j #[]) (g c i); let x := ip ((R 128).map fun j => a (j % 8) (j / 8 * 2) + a (8 + j % 8) (j / 8 * 2 + 1)) (eql zs); dot [(Zm, x + g c 32)] x
namespace Mk
variable (k : Mk)
def secQ0 (q : Lv) (P : List LV) (cj : LV → Tm) (x : LV × M × LV × Tm × LV) : G (LV × LV × LV) := k.f.pins 1 x.1.length (k.f.lv.getD 1 q) >>= fun P' => raw q.gq (q.t + (q.t + 3) / 4 + q.np) >>= fun o =>
  new (33 * q.t) (.opn 0 33 ((qsT q o).map bitM)) >>= fun w => k.f.levels k.f.lv.tail 1 P' x.1 (ip ((R q.t).map fun i => k.f.xU x.1 x.2.2.2.1 (sl w (33 * i) 33)) o (ip (o.drop (q.t + (q.t + 3) / 4)) x.2.2.2.2 (Fmt.quad x.2.1.p x.2.2.1 x.2.2.2.1))) >>=
  k.tl2 (k.f.wts q x.1.length P o) fun GV => [(x.2.2.2.1 + 1, cj GV), (x.2.2.2.1 * k.f.emT (GV.drop 6), x.2.1.b)]
def runPins (q : Lv) (s : MS) : G (((LV × LV) × MS) × LV × Tm × LV × LV) := { k.f with LN := k.f.LN + 1 }.pins 0 0 q >>= fun P => new k.f.ns (.stm 1 · k.f.ns) >>= fun S => say (.lag 14) >>= fun _ =>
  k.secA s >>= fun a => k.secT a.1.2.2.1.1 (fun rho => dot [(k.f.e1T k.po rho, a.1.2.2.2.a)] (k.f.kapT a.1.2.2.1.2.1 a.1.2.2.1.2.2.1 rho)) a.1.2.2.2 a.2 >>= fun t => k.secB S a.1.1 a.1.2.1 t.1 t.2 >>= fun b =>
  k.secF q P (k.f.v0 b.1.2.2.1 b.1.2.2.2) b.2 >>= fun x => k.secQ0 q P.1 (k.f.cjM (a.1.1.map (·.1)) b.1.2.1 b.1.2.2.2 b.1.1 t.1.2.2.1) x.1 >>= fun u => pure (((t.1.1, u.1), x.2), [], x.1.2.2.2.1, u.2)
attribute [local irreducible] Mk.rounds Mk.plain Mk.rv Mk.az Mk.res Mk.ipm Mk.rpd Fmt.ch eqt eql pw tabT Mk.dt List.foldlM List.mapM pins levels Fmt.rounds coins ip dot ck prod in
theorem run_eq0 (c : k.cs = false) (s) : k.run s = k.runPins (k.f.lv.headD ⟨0, 0, 0, 0, 0, 0, 0⟩) s >>= fun z => pure z.1 := by
  simp (config := { maxSteps := 3000000 }) only [run, runPins, secA, secK, secT, secB, secF, secQ0, tl2, c, Bool.false_eq_true, if_false, gm_bind, gm_liftM, gm_pure, G.assoc, G.pure_bind, cjM, qsT, List.zipIdx_map, List.map_map]
  repeat (refine bc ?_ fun _ => ?_; first | with_reducible rfl | rfl)
  rfl
end Mk
def mk0 (f : Fmt) (po : ℕ) (a : (LV × LV) × MS) : Mk := ⟨f, false, po, (eqt (a.1.1.drop (f.sp - 11)) a.2.1.size).toArray, (eql (sl a.1.2 7 8) a.2.2.1).toArray⟩
def pass0 (f : Fmt) (po : ℕ) : (LV × LV) × MS := (Mk.run ⟨f, false, po, #[], #[]⟩ (#[], 0, []) 0).1
/-- decidable: both passes name the same coins; counts; slots of the pads -/
structure GoodR0 (f : Fmt) (TB : T2 Q) (D : Pads) (po : ℕ) (a : (LV × LV) × MS) : Prop where
  same : ((mk0 f po a).run (#[], 0, []) 0).1.1 = a.1
  len : a.1.1.length = f.sp ∧ a.1.2.length = f.LN + 16 ∧ a.2.1.size ≤ 2048 ∧ a.2.2.1 ≤ 256 ∧ 68 + 3 * f.sp + 2 * lg f.nu ≤ a.2.2.1 ∧ f.nm ≤ f.ns
  pg : Cx.PG (mk0 f po a) D (clms f TB) a.2.1.size (klp f) (fun l => klp f l + (3 - l)) (klp f 0 + 2 * (9 + f.NT) + 33)
def KY0 : LV := List.replicate 37 0
noncomputable def VM0 {Msg Cell : Type} [Fintype Cell] (c : Coin Cell) (dK : Msg → ℕ → Q) (ky : Msg) (f : Fmt) (P : SlotProgramsModel.Prog) (TB : T2 Q) (D : Pads) (q u : Lv) (r : List Lv) (p v : LvC) (s : List LvC) : IOP Msg Cell Msg (Msg × Msg × List (List Q) × (ℕ → Q)) :=
  ((mkV c f P TB D).VX dK (c.src f.X) f.X IndexMaps.ns (plM f P) (w1s (f.nU - 1)) (D.gb + f.X + 64) (IndexMaps.pick 0 · [7, 6, 5, 2, 1, 0]) (IndexMaps.pick 0 · [10, 9, 8, 4, 3]) tfQ (fun x => slotM f P TB (words dK f x))
    (lvM c (unK dK ky) f q p) (c.lvU v (u.lk + lg u.nco) fun m => decQ f 1 v.R (dK m)) (lvs c dK f 2 r s)).bind fun o => .ret (ky, o)
namespace Cx
open Mk
variable {Msg Cell γ : Type} [Fintype Cell] {C : Cx Msg Cell}
theorem xU_cg (f : Fmt) (zs Zm) {c c' : LV} (h : ∀ i < 33, C.D (g c i) = C.D (g c' i)) : C.D (f.xU zs Zm c) = C.D (f.xU zs Zm c') := by
  have v : ∀ m, ∀ i < 33, C.D (.view m (g c i)) = C.D (.view m (g c' i)) := fun m i u => congrArg (fun y => Q.apl (m.getD · 0) y 128) (h i u)
  have k : ∀ F F' : ℕ → Tm, (∀ j < 128, C.D (F j) = C.D (F' j)) → C.D (ip ((ReferenceVerifier.R 128).map F) (eql zs)) = C.D (ip ((ReferenceVerifier.R 128).map F') (eql zs)) := fun F F' e => by
    rw [D_ip _ _ _ _ 128 (by simp [ReferenceVerifier.R]), D_ip _ _ _ _ 128 (by simp [ReferenceVerifier.R])]
    exact congrArg (· + _) (sum_congr rfl fun j m => by rw [ReferenceVerifier.R, g_map _ (mem_range.mp m), g_map _ (mem_range.mp m), e j (mem_range.mp m)])
  simp only [xU, D_dot, List.map_cons, List.map_nil, D_add, h 32 (by omega)]
  refine congrArg (fun x => [C.D Zm * (x + C.D (g c' 32))].sum + x) (k _ _ fun j m => ?_)
  rw [D_add, D_add, v _ (j / 8 * 2) (by omega), v _ (j / 8 * 2 + 1) (by omega)]
theorem g0 (n j) : g (List.replicate n 0) j = 0 := by by_cases h : j < n <;> simp [g, h]
theorem dec0 {f : Fmt} {q p z zs Zm} {c : LV} (h : mle z ((lvM C.c (unK C.dK (C.enc (C.dl KY0))) f q p).dec (C.enc (C.dl (c ++ List.replicate 5 0)))) = C.D (f.xM KY0 zs Zm (c ++ List.replicate 5 0))) (l : c.length = 33) :
    mle z ((lvM C.c (unK C.dK (C.enc (C.dl KY0))) f q p).dec (C.enc (C.dl c))) = C.D (f.xU zs Zm c) := by
  have e : unK C.dK (C.enc (C.dl KY0)) (C.enc (C.dl c)) = unK C.dK (C.enc (C.dl KY0)) (C.enc (C.dl (c ++ List.replicate 5 0))) := by
    have : C.dK (C.enc (C.dl c)) = C.dK (C.enc (C.dl (c ++ List.replicate 5 0))) := funext fun i => by
      rw [dK_enc, dK_enc]; by_cases u : i < c.length
      · rw [g_left _ u]
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp u); rw [g_app, g0, g, List.getD_eq_default _ _ (Nat.le_add_right _ _)]
    unfold unK; rw [this]
  refine Eq.trans (congrArg (mle z) ?_) (h.trans (xU_cg f zs Zm fun i u => ?_))
  · simp only [lvM, Coin.lv, e]
  · rw [ReferenceVerifier.R, g_map _ u, List.drop_left' l, D_ip _ _ _ _ 5 (by simp), g_left _ (l ▸ u), sum_eq_zero fun j _ => by rw [g0, D_0, mul_zero], zero_add]
attribute [local irreducible] secA secT secB secF levels pins mlayersX mtailX mbatchX mfoldX opnX LvX.comX LvX.qryX tl2 cjM xM xU v0 Mk.run chalL wts ip emT in
theorem runM0 {f P TB D q u r p v s po} (h : GoodM f P TB D q u r p v s) (x : GoodX f P) (y : GoodH f P po q) (t : Tabs f P TB C.tv) (e : f.lv = q :: u :: r) (G : GoodR0 f TB D po (pass0 f po)) :
    ∃ o, C.Run (VM0 C.c C.dK (C.enc (C.dl KY0)) f P TB D q u r p v s) (refM f false po) (C.enc (C.dl KY0), C.x, o) := by
  show ∃ o, C.Run _ ((mk0 f po (pass0 f po)).run (#[], 0, []) 0).2.2 _
  generalize pass0 f po = a at G
  obtain ⟨f, rfl⟩ : ∃ f' : Fmt, f = { f' with gg := 0 } := ⟨f, by rw [← h.num.1]⟩
  obtain ⟨g1, ⟨l1, l2, l3, l4, l5, l6⟩, g3⟩ := G
  have HM := fun S : LV => hM C (S := S) h x y t
  have h0 := HM (List.replicate f.ns 0) (by simpa using l6)
  obtain ⟨-, -, -, -, -, nv, -, -, n1, n2, n3, -, n4, up⟩ := h.lv
  have HL := hLs C h.ok.1 1 7 u r s _ (hLU C h.ok.1 one_ne_zero ⟨n1.1, n2, n1.2.1, n1.2.2.1, n1.2.2.2.1, n3⟩ (by unfold Num at n1; omega)) up
  let S1 := fun s : (ℕ → Q) × Q × Q => (s.1 = 0 ∧ s.2.1 = 0) ∨ (s.1 = eqT (C.dl a.1.1) ∧ s.2.1 = C.D (f.e1T po a.1.1))
  let S2 := fun s : (ℕ → Q) × Q × Q => s = (0, 0, 0) ∨ s = (eqT (C.dl (a.1.2.drop 7)), 0, C.D ((mk0 { f with gg := 0 } po a).f.emT (a.1.2.drop 6)))
  have H1 : ∀ c < a.2.1.size, ∀ s, S1 s → trunc (2 ^ f.sp) s.1 (IndexMaps.brev f.sp (po + c)) = C.wt (mk0 { f with gg := 0 } po a) s 1 c := by
    rintro c l ⟨_, _, _⟩ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [by simp [trunc, wt], h0.p1 _ _ c l1 l l3]
  have H2 : ∀ ky, C.PadOK (lvM C.c (unK C.dK ky) { f with gg := 0 } q p).nv S2 (mk0 { f with gg := 0 } po a) (fun i => 256 * (f.nU - 1) + i) 0 2 0 a.2.2.1 := by
    rintro ky c l _ (rfl | rfl); exacts [by simp [trunc, wt], by rw [(h0.lv ky).2.2.2.1, zero_add]; exact h0.p2 _ _ c l2 l l4]
  rw [Mk.run_eq0 _ rfl, show (mk0 _ po a).f.lv = _ from e] at g1 ⊢
  refine ⟨_, (?_ : C.TC _ (fun z => z.1.1 = a.1) ((mk0 { f with gg := 0 } po a).runPins q (#[], 0, [])) (VM0 C.c C.dK (C.enc (C.dl KY0)) { f with gg := 0 } P TB D q u r p v s).bind fun z o => o = (C.enc (C.dl KY0), C.x,
    ((C.dl z.2.2.2.1).take 7 ++ [C.D z.2.2.1]) :: cutL ((lvs C.c C.dK { f with gg := 0 } 1 (u :: r) (v :: s)).map (·.R)) ((C.dl z.2.2.2.1).drop 7), trunc f.mf (C.dK (C.enc (C.dl z.2.2.2.2))))) 0 .ret [] _ g1
      (fun b x => by rw [show b = _ from x]; exact Run.ret) |> (congrArg (C.Run · _ _) (bind_ret' _)).mp⟩
  show C.TC _ _ _ (fun k => IOP.bind (VM0 C.c C.dK (C.enc (C.dl KY0)) { f with gg := 0 } P TB D q u r p v s) k) _
  simp only [VM0, TowerProofs.Mk.VX, IOP.bind, com_bind, andThen_bind, OracleSection.assoc, qry_bind, bind_andThen]
  refine TC.bind (mpins (k := mk0 _ po a) h0 _) fun Pn d pd => TC.bind (tk_st _) ?_
  rintro S _ ⟨rfl, ls, es⟩
  have hm := HM S (ls ▸ l6)
  have H2 := H2 (C.enc (C.dl KY0))
  rw [show words C.dK { f with gg := 0 } C.x = C.dl S from es]
  refine TC.bind (tk_lag 14) fun _ _ _ => ?_
  have sa := secA_tr (γ := Msg × Msg × List (List Q) × (ℕ → Q)) (k := mk0 _ po a) hm (ln := 0) (lab := 5 + f.X + 64 * (9 + lg f.neu + 13)) (lb := D.gb + f.X + 64) H1 g3 H2 (by omega)
    (by rintro _ (rfl | rfl) <;> exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩) ⟨.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩⟩
  generalize eY : chalL _ _ _ = Y at sa
  have md : (mkV C.c { f with gg := 0 } P TB D).midX C.dK (C.c.src f.X) f.X IndexMaps.ns (plM { f with gg := 0 } P) (slotM { f with gg := 0 } P TB (C.dl S)) (w1s (f.nU - 1)) (D.gb + f.X + 64)
      (lvM C.c (unK C.dK (C.enc (C.dl KY0))) { f with gg := 0 } q p).nv (IndexMaps.pick 0 · [7, 6, 5, 2, 1, 0]) (IndexMaps.pick 0 · [10, 9, 8, 4, 3]) tfQ = Y.bind fun z =>
      bindR (mtailX C.dK (C.c.src f.X) f.X (fun i => 256 * (f.nU - 1) + i) f.sp (10 + lg f.nu) (slotM { f with gg := 0 } P TB (C.dl S)) 4 z.2.1 z.2.2.1 z.2.2.2.1) fun y =>
      mbatchX C.dK (C.c.src f.X) f.X (fun i => 256 * (f.nU - 1) + i) (IndexMaps.pick 0 · [7, 6, 5, 2, 1, 0]) (IndexMaps.pick 0 · [10, 9, 8, 4, 3]) tfQ (26 + 3 * f.sp + 2 * lg f.nu) 6
        (fun i => if i = 0 then y.2 else if i = 1 then AV.c 0 else AV.M (fun i => 256 * (f.nU - 1) + i) 0 (C.dK z.2.2.2.2) (i - 2))
        fun i => if i = 0 then y.1.1 else if i = 1 then ⟨0, fun _ => 0, w1s (f.nU - 1) y.1.2, fun _ => 0⟩ else (z.1 (i - 2)).1 := by
    subst eY; simp only [chal_bind, PrePcsSections.assoc, IP.bind, check_bind]; rfl
  simp only [md, bindR, bind_andThen, IP.andThen]
  refine TC.bind sa ?_
  rintro ⟨⟨_, _, ⟨c, pt, bp, v0⟩, v1⟩, t1, _⟩ ⟨l, _, κ, V, m⟩ ⟨⟨x0, x1, x2, x3, u0, u1, u2, u3, rfl, rfl⟩, a1, a2, a3, rfl, a4, rfl, a5⟩
  refine TC.bind (mtail_tr (k := mk0 _ po a) hm H2 (Φ := (· = a.1.1)) a3 a4 ⟨rfl, by omega, by show 4 + 3 * f.sp + 22 + 2 * lg f.nu ≤ _; dsimp only at l5; omega⟩ fun rho l e => (a5 rho l (by rw [e])).trans (by subst e; simp; exact .inl rfl)) ?_
  rintro ⟨⟨rho, _, rc, v2⟩, t2, _⟩ ⟨⟨_, V2⟩, _⟩ ⟨o, r0, F0, b1, rfl, b2, b3, rfl, b4, rfl, rfl, b5⟩
  refine tc_use (H := rho = a.1.1) (fun n c => congrArg Prod.fst c) fun er => ?_
  refine TC.bind (mbatch_tr (k := mk0 _ po a) hm H2 (fun i _ => by rw [TF, show (mk0 _ po a).f.CB = cbQ from h.ok.1]; rfl) ⟨by show 4 + 3 * f.sp + 22 + 2 * lg f.nu = _; omega, by dsimp only at l5; omega⟩ ⟨b1, b2, b3⟩
    (fun i l => by interval_cases i; exacts [b4, ⟨Z_pub _, fun s _ => (ev_z s).symm⟩, a2 0 (by omega), a2 1 (by omega), a2 2 (by omega), a2 3 (by omega)]) rfl rfl (a1 0 _ rfl) (a1 1 _ rfl) (a1 2 _ rfl) (a1 3 _ rfl)) ?_
  rintro ⟨⟨xi, NK, s32, si⟩, t3, _⟩ ⟨⟨A0, _⟩, _⟩ ⟨rfl, c2, r1, r2, F1, F2, rfl, rfl, c3, c4⟩
  simp only [check, List.cons_append, List.nil_append, List.length_cons, List.length_nil, Nat.reduceAdd, le_refl, if_true, IP.andThen]
  refine TC.bind (mfold_tr (k := mk0 _ po a) (r0 := r0) (r1 := r1) (r2 := r2) hm H2 rfl y.num.2.2.2.2.1 ⟨Prod.ext (by show _ = 54 + 3 * f.sp + 2 * lg f.nu; dsimp only; omega) rfl, by show 54 + 3 * f.sp + 2 * lg f.nu + 14 ≤ _; dsimp only at l5; omega⟩
    (.inl rfl) pd.2 fun i l => by interval_cases i; exacts [b5 er, c3, c4]) ?_
  rintro ⟨⟨zs, v3, cc, Zm, AL⟩, t4⟩ ⟨_, _, _, bl⟩ ⟨d1, rfl, ⟨F, d2, rfl⟩, rfl, d3⟩
  dsimp only at d1 d2 d3 c2
  obtain ⟨π, e1, e2⟩ := hm.qch (C.enc (C.dl KY0))
  rw [← d1] at HL
  rw [secQ0, show (mk0 _ po a).f.lv = _ from e, G.assoc]
  refine TC.bind (pins_tk HL.hd) fun P' d' p' => ?_
  simp only [G.assoc, List.tail_cons, List.map_cons, List.map_nil]
  refine qryRel (k := mk0 _ po a) (r0 := 7) (hm.lv _).2.1 (hm.lv _).2.2.1 e1 e2 (fun c l => dec0 (hm.dec KY0 zs (c ++ List.replicate 5 0) Zm rfl d1 (by simp [l])) l) ⟨pd.1, fun j l => (pd.2 j l).1.2.2⟩ d3 fun o w A' z => ?_
  rw [← G.assoc]
  refine tl2_tc (k := mk0 { f with gg := 0 } po a) (b' := fun GV => [(Zm + 1, (mk0 { f with gg := 0 } po a).f.cjM [x0.1, x1.1, x2.1, x3.1] NK si xi rc GV), (Zm, .con (F (eqT (C.dl (GV.drop 7))) + F 0))]) (levels_tk r _ 1 u _ P' d' zs _ A' _ _ HL p' ?_) (fun w c => ?_) ?_
  · rintro _ l ⟨w, rfl⟩
    have e8 : ∀ w, (C.dl zs ++ [C.D Zm] ++ w).drop 8 = w := fun w => List.drop_left' (by simp [dl_len, d1])
    rw [d1, z _ l, e8, SS_app, List.drop_left' d1, show C.dl zs ++ C.dl w = C.dl (zs ++ w) from List.map_append.symm, c2 _ l, CharTwo.sub_eq_add]
    simp only [SS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, D_add, D_1, D_con]; ring
  · rw [show w.1 = a.1.2 from congrArg Prod.snd c]
    simp only [SS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, D_mul, D_con, show F (eqT _) = _ from d2 _ (.inr rfl), show F 0 = _ from d2 _ (.inl rfl), ev]
    congr 2; rw [mul_assoc]; congr 1; linear_combination (-C.D v3.p) * tw
  · rintro ⟨_, _, _⟩ _ ⟨⟨w, rfl⟩, rfl⟩
    simp only [d1]; rw [show (C.dl (zs ++ w)).take 7 = C.dl zs by simp [dl, ← d1]]; rfl
#print axioms runM0
end Cx
end TowerProofs.ReferenceVerifier
