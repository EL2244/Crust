import TowerProofs.MaskedRunEquation
import TowerProofs.MaskedEvaluators
/-! The link for the masked top: VMX follows refM. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open IP Fmt WeightExact
attribute [local irreducible] instFintypeQ
def mk2 (f : Fmt) (po : ℕ) (a : (LV × LV) × MS) : Mk := ⟨f, true, po, (eqt (a.1.1.drop (f.sp - 11)) a.2.1.size).toArray, (eql (sl a.1.2 7 8) a.2.2.1).toArray⟩
def pass1 (f : Fmt) (po : ℕ) : (LV × LV) × MS := (Mk.run ⟨f, true, po, #[], #[]⟩ (#[], 0, []) 0).1
/-- decidable: both passes name the same coins; counts; slots of the pads -/
structure GoodR (f : Fmt) (TB : T2 Q) (D : Pads) (po : ℕ) (a : (LV × LV) × MS) : Prop where
  same : ((mk2 f po a).run (#[], 0, []) 0).1.1 = a.1
  len : a.1.1.length = f.sp ∧ a.1.2.length = f.LN + 16 ∧ a.2.1.size ≤ 2048 ∧ a.2.2.1 ≤ 256 ∧ 68 + 3 * f.sp + 2 * lg f.nu ≤ a.2.2.1 ∧ f.nm ≤ f.ns
  pg : Cx.PG (mk2 f po a) D (clms f TB) a.2.1.size (klp f) (fun l => klp f l + (3 - l)) (klp f 0 + 2 * (9 + f.NT) + 33)
namespace Cx
open Mk
variable {Msg Cell γ : Type} [Fintype Cell] {C : Cx Msg Cell}
theorem tk_rcv (n) : C.TK γ (rcv n) (.send (2 * n)) fun m M => m.length = n ∧ M = C.enc (C.dl m) := fun v _ _ _ x => .snd (x _ ⟨by simp [rcv, new, vars], congrArg _ (dl_vars v n).symm⟩)
theorem tk_lag (n) : C.TK γ (say (.lag n)) (.send (2 * n)) fun _ _ => True := fun _ _ _ _ x => .lag fun _ => x _ trivial
theorem tk_st (n) : C.TK γ (new n (.stm 1 · n)) (fun k => .commit 1 (.read 1 0 k)) fun S x => x = C.x ∧ S.length = n ∧ (ReferenceVerifier.R n).map (C.dK C.x) = C.dl S :=
  fun v _ _ _ x => .stm fun s => x _ ⟨rfl, by simp [new, vars], (List.ext_getElem (by simp [ReferenceVerifier.R, vals]) fun i l _ => by simp [ReferenceVerifier.R, vals, s i (by simpa [ReferenceVerifier.R] using l)]).trans (dl_vars v n).symm⟩
theorem bind_ret' {β} (p : IOP Msg Cell Msg β) : p.bind .ret = p := by induction p <;> simp only [IOP.bind, *]
theorem qry_bind {β} (L : LvX Q Cell Msg) (t d zs A v al) (q : _ → _ → IOP Msg Cell Msg β) (k : β → IOP Msg Cell Msg γ) : (L.qryX t d zs A v al q).bind k = L.qryX t d zs A v al fun a u => (q a u).bind k := by
  simp only [LvX.qryX, andThen_bind, reads_bind]
theorem qryRel {α β} {R : α → β → Prop} {k : Mk} {Cn} {L : LvX Q Cell Msg} {q : Lv} {nw t r0} {P : List LV} {d A zs} {al : LV} {bl v} {xT : LV → Tm} {π : (ℕ → Q) → L.Q} (n2 : L.np = q.np) (n3 : L.t = q.t)
    (e : L.qch = C.c.rd q.gq (fun w => (π w, fun j : Fin (L.np + L.t) => w (if j < L.np then L.t + (L.t + 3) / 4 + j else j - L.np))))
    (s : ∀ (o : LV) (w : ℕ → Q), o.length = q.t + (q.t + 3) / 4 + q.np → (∀ i < o.length, w i = C.D (g o i)) → (qsT q o).length = q.t ∧
      List.Forall₂ (fun x (u : Fin L.c.n) => C.pos (bitM x) = u ∧ ∀ GV : LV, GV.length = k.f.LN + 16 → L.ge u (C.dl (GV.drop r0)) = C.D (k.f.geT r0 GV x)) (qsT q o) (L.ps (π w)))
    (hx : ∀ c : LV, c.length = nw → mle zs (L.dec (C.enc (C.dl c))) = C.D (xT c)) (p : P.length = q.np ∧ ∀ j < q.np, ∀ GV : LV, GV.length = k.f.LN + 16 →
      tenE 0 (eqP ((d.eta j).drop L.R)) (C.dl (GV.drop r0)) = C.D (prod 1 ((List.range' r0 (k.f.LN + 16 - r0)).map fun i => g GV i + g (P.getD j []) i + 1))) (b : ∀ j < q.np, bl j = C.D (g al j))
    {F : LV → LV → G α} {K : Ev Q → Q → (β → _) → _} (c : ∀ o w A', (∀ GV : LV, GV.length = k.f.LN + 16 → A' (C.dl (GV.drop r0)) = A (zs ++ C.dl (GV.drop r0)) + C.SS (k.f.wts q r0 P o GV)) →
      C.TC γ Cn (F o w) (K A' (C.D (ip ((ReferenceVerifier.R q.t).map fun i => xT (sl w (nw * i) nw)) o (ip (o.drop (q.t + (q.t + 3) / 4)) al v)))) R) :
    C.TC γ Cn (raw q.gq (q.t + (q.t + 3) / 4 + q.np) >>= fun o => new (nw * q.t) (.opn t nw ((qsT q o).map bitM)) >>= F o) (fun k => L.qryX t d zs A (C.D v) bl fun A' u => K A' u k) R := by
  have := TC.bind (Cn := Cn) (R' := R) (f := fun z => F z.1 z.2) (Q := fun b => K b.1 b.2) (qryRead (γ := γ) (t := t) (A := A) (v := v) n2 n3 e s hx p b (F := fun o w => pure (o, w)) (K := fun A u k => k (A, u))
    (R := fun z b => (∀ GV : LV, GV.length = k.f.LN + 16 → b.1 (C.dl (GV.drop r0)) = A (zs ++ C.dl (GV.drop r0)) + C.SS (k.f.wts q r0 P z.1 GV)) ∧
      b.2 = C.D (ip ((ReferenceVerifier.R q.t).map fun i => xT (sl z.2 (nw * i) nw)) z.1 (ip (z.1.drop (q.t + (q.t + 3) / 4)) al v))) fun o w A' z _ _ _ _ x => x _ ⟨z, rfl⟩) (by rintro ⟨o, w⟩ ⟨A', _⟩ ⟨z, rfl⟩; exact c o w A' z)
  simp only [G.assoc, G.pure_bind] at this; exact this
attribute [local irreducible] secA secT secB secF levels pins mlayersX mtailX mbatchX mfoldX opnX LvX.comX LvX.qryX tl2 cjM xM v0 Mk.run chalL wts ip emT in
theorem runM {f P TB D q u r p v s po} (h : GoodM f P TB D q u r p v s) (x : GoodX f P) (y : GoodH f P po q) (t : Tabs f P TB C.tv) (e : f.lv = q :: u :: r) (G : GoodR f TB D po (pass1 f po)) :
    ∃ ky o, C.Run (VMX C.c C.dK (unK C.dK) f P TB D q u r p v s) (refM f true po) (ky, C.x, o) := by
  show ∃ ky o, C.Run _ ((mk2 f po (pass1 f po)).run (#[], 0, []) 0).2.2 _
  generalize pass1 f po = a at G
  obtain ⟨f, rfl⟩ : ∃ f' : Fmt, f = { f' with gg := 0 } := ⟨f, by rw [← h.num.1]⟩
  obtain ⟨g1, ⟨l1, l2, l3, l4, l5, l6⟩, g3⟩ := G
  have HM := fun S : LV => hM C (S := S) h x y t
  have h0 := HM (List.replicate f.ns 0) (by simpa using l6)
  obtain ⟨-, -, -, -, -, nv, -, -, n1, n2, n3, -, n4, up⟩ := h.lv
  have HL := hLs C h.ok.1 1 7 u r s _ (hLU C h.ok.1 one_ne_zero ⟨n1.1, n2, n1.2.1, n1.2.2.1, n1.2.2.2.1, n3⟩ (by unfold Num at n1; omega)) up
  let S1 := fun s : (ℕ → Q) × Q × Q => (s.1 = 0 ∧ s.2.1 = 0) ∨ (s.1 = eqT (C.dl a.1.1) ∧ s.2.1 = C.D (f.e1T po a.1.1))
  let S2 := fun s : (ℕ → Q) × Q × Q => s = (0, 0, 0) ∨ s = (eqT (C.dl (a.1.2.drop 7)), 0, C.D ((mk2 { f with gg := 0 } po a).f.emT (a.1.2.drop 6)))
  have H1 : ∀ c < a.2.1.size, ∀ s, S1 s → trunc (2 ^ f.sp) s.1 (IndexMaps.brev f.sp (po + c)) = C.wt (mk2 { f with gg := 0 } po a) s 1 c := by
    rintro c l ⟨_, _, _⟩ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [by simp [trunc, wt], h0.p1 _ _ c l1 l l3]
  have H2 : ∀ ky, C.PadOK (lvM C.c (unK C.dK ky) { f with gg := 0 } q p).nv S2 (mk2 { f with gg := 0 } po a) (fun i => 256 * (f.nU - 1) + i) 0 2 0 a.2.2.1 := by
    rintro ky c l _ (rfl | rfl); exacts [by simp [trunc, wt], by rw [(h0.lv ky).2.2.2.1, zero_add]; exact h0.p2 _ _ c l2 l l4]
  rw [Mk.run_eq _ rfl, show (mk2 _ po a).f.lv = _ from e] at g1 ⊢
  refine ⟨_, _, (?_ : C.TC _ (fun z => z.1.1 = a.1) ((mk2 { f with gg := 0 } po a).run2 q (#[], 0, [])) (VMX C.c C.dK (unK C.dK) { f with gg := 0 } P TB D q u r p v s).bind fun z o => o = (C.enc (C.dl z.2.1), C.x,
    ((C.dl z.2.2.2.1).take 7 ++ [C.D z.2.2.1]) :: cutL ((lvs C.c C.dK { f with gg := 0 } 1 (u :: r) (v :: s)).map (·.R)) ((C.dl z.2.2.2.1).drop 7), trunc f.mf (C.dK (C.enc (C.dl z.2.2.2.2))))) 0 .ret [] _ g1
      (fun b x => by rw [show b = _ from x]; exact Run.ret) |> (congrArg (C.Run · _ _) (bind_ret' _)).mp⟩
  show C.TC _ _ _ (fun k => IOP.bind (VMX C.c C.dK (unK C.dK) { f with gg := 0 } P TB D q u r p v s) k) _
  simp only [VMX, TowerProofs.Mk.VX, IOP.bind, com_bind, andThen_bind, OracleSection.assoc, qry_bind, bind_andThen]
  refine TC.bind (tk_rcv 37) ?_
  rintro KY _ ⟨lk, rfl⟩
  refine TC.bind (tk_lag 3) fun _ _ _ => TC.bind (mpins (k := mk2 _ po a) h0 _) fun Pn d pd => TC.bind (tk_st _) ?_
  rintro S _ ⟨rfl, ls, es⟩
  have hm := HM S (ls ▸ l6)
  have H2 := H2 (C.enc (C.dl KY))
  rw [show words C.dK { f with gg := 0 } C.x = C.dl S from es]
  refine TC.bind (tk_lag 14) fun _ _ _ => ?_
  have sa := secA_tr (γ := Msg × Msg × List (List Q) × (ℕ → Q)) (k := mk2 _ po a) hm (ln := 0) (lab := 5 + f.X + 64 * (9 + lg f.neu + 13)) (lb := D.gb + f.X + 64) H1 g3 H2 (by omega)
    (by rintro _ (rfl | rfl) <;> exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩) ⟨.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩⟩
  generalize eY : chalL _ _ _ = Y at sa
  have md : (mkV C.c { f with gg := 0 } P TB D).midX C.dK (C.c.src f.X) f.X IndexMaps.ns (plM { f with gg := 0 } P) (slotM { f with gg := 0 } P TB (C.dl S)) (w1s (f.nU - 1)) (D.gb + f.X + 64)
      (lvM C.c (unK C.dK (C.enc (C.dl KY))) { f with gg := 0 } q p).nv (IndexMaps.pick 0 · [7, 6, 5, 2, 1, 0]) (IndexMaps.pick 0 · [10, 9, 8, 4, 3]) tfQ = Y.bind fun z =>
      bindR (mtailX C.dK (C.c.src f.X) f.X (fun i => 256 * (f.nU - 1) + i) f.sp (10 + lg f.nu) (slotM { f with gg := 0 } P TB (C.dl S)) 4 z.2.1 z.2.2.1 z.2.2.2.1) fun y =>
      mbatchX C.dK (C.c.src f.X) f.X (fun i => 256 * (f.nU - 1) + i) (IndexMaps.pick 0 · [7, 6, 5, 2, 1, 0]) (IndexMaps.pick 0 · [10, 9, 8, 4, 3]) tfQ (26 + 3 * f.sp + 2 * lg f.nu) 6
        (fun i => if i = 0 then y.2 else if i = 1 then AV.c 0 else AV.M (fun i => 256 * (f.nU - 1) + i) 0 (C.dK z.2.2.2.2) (i - 2))
        fun i => if i = 0 then y.1.1 else if i = 1 then ⟨0, fun _ => 0, w1s (f.nU - 1) y.1.2, fun _ => 0⟩ else (z.1 (i - 2)).1 := by
    subst eY; simp only [chal_bind, PrePcsSections.assoc, IP.bind, check_bind]; rfl
  simp only [md, bindR, bind_andThen, IP.andThen]
  refine TC.bind sa ?_
  rintro ⟨⟨_, _, ⟨c, pt, bp, v0⟩, v1⟩, t1, _⟩ ⟨l, _, κ, V, m⟩ ⟨⟨x0, x1, x2, x3, u0, u1, u2, u3, rfl, rfl⟩, a1, a2, a3, rfl, a4, rfl, a5⟩
  refine TC.bind (mtail_tr (k := mk2 _ po a) hm H2 (Φ := (· = a.1.1)) a3 a4 ⟨rfl, by omega, by show 4 + 3 * f.sp + 22 + 2 * lg f.nu ≤ _; dsimp only at l5; omega⟩ fun rho l e => (a5 rho l (by rw [e])).trans (by subst e; simp; exact .inl rfl)) ?_
  rintro ⟨⟨rho, _, rc, v2⟩, t2, _⟩ ⟨⟨_, V2⟩, _⟩ ⟨o, r0, F0, b1, rfl, b2, b3, rfl, b4, rfl, rfl, b5⟩
  refine tc_use (H := rho = a.1.1) (fun n c => congrArg Prod.fst c) fun er => ?_
  refine TC.bind (mbatch_tr (k := mk2 _ po a) hm H2 (fun i _ => by rw [TF, show (mk2 _ po a).f.CB = cbQ from h.ok.1]; rfl) ⟨by show 4 + 3 * f.sp + 22 + 2 * lg f.nu = _; omega, by dsimp only at l5; omega⟩ ⟨b1, b2, b3⟩
    (fun i l => by interval_cases i; exacts [b4, ⟨Z_pub _, fun s _ => (ev_z s).symm⟩, a2 0 (by omega), a2 1 (by omega), a2 2 (by omega), a2 3 (by omega)]) rfl rfl (a1 0 _ rfl) (a1 1 _ rfl) (a1 2 _ rfl) (a1 3 _ rfl)) ?_
  rintro ⟨⟨xi, NK, s32, si⟩, t3, _⟩ ⟨⟨A0, _⟩, _⟩ ⟨rfl, c2, r1, r2, F1, F2, rfl, rfl, c3, c4⟩
  simp only [check, List.cons_append, List.nil_append, List.length_cons, List.length_nil, Nat.reduceAdd, le_refl, if_true, IP.andThen]
  refine TC.bind (mfold_tr (k := mk2 _ po a) (r0 := r0) (r1 := r1) (r2 := r2) hm H2 rfl y.num.2.2.2.2.1 ⟨Prod.ext (by show _ = 54 + 3 * f.sp + 2 * lg f.nu; dsimp only; omega) rfl, by show 54 + 3 * f.sp + 2 * lg f.nu + 14 ≤ _; dsimp only at l5; omega⟩
    (.inl rfl) pd.2 fun i l => by interval_cases i; exacts [b5 er, c3, c4]) ?_
  rintro ⟨⟨zs, v3, cc, Zm, AL⟩, t4⟩ ⟨_, _, _, bl⟩ ⟨d1, rfl, ⟨F, d2, rfl⟩, rfl, d3⟩
  dsimp only at d1 d2 d3 c2
  obtain ⟨π, e1, e2⟩ := hm.qch (C.enc (C.dl KY))
  rw [← d1] at HL
  rw [secQ, show (mk2 _ po a).f.lv = _ from e, G.assoc]
  refine TC.bind (pins_tk HL.hd) fun P' d' p' => ?_
  simp only [G.assoc, List.tail_cons, List.map_cons, List.map_nil]
  refine qryRel (k := mk2 _ po a) (r0 := 7) (hm.lv _).2.1 (hm.lv _).2.2.1 e1 e2 (fun c l => hm.dec KY zs c Zm lk d1 l) ⟨pd.1, fun j l => (pd.2 j l).1.2.2⟩ d3 fun o w A' z => ?_
  rw [← G.assoc]
  refine tl2_tc (k := mk2 { f with gg := 0 } po a) (b' := fun GV => [(Zm + 1, (mk2 { f with gg := 0 } po a).f.cjM [x0.1, x1.1, x2.1, x3.1] NK si xi rc GV), (Zm, .con (F (eqT (C.dl (GV.drop 7))) + F 0))]) (levels_tk r _ 1 u _ P' d' zs _ A' _ _ HL p' ?_) (fun w c => ?_) ?_
  · rintro _ l ⟨w, rfl⟩
    have e8 : ∀ w, (C.dl zs ++ [C.D Zm] ++ w).drop 8 = w := fun w => List.drop_left' (by simp [dl_len, d1])
    rw [d1, z _ l, e8, SS_app, List.drop_left' d1, show C.dl zs ++ C.dl w = C.dl (zs ++ w) from List.map_append.symm, c2 _ l, CharTwo.sub_eq_add]
    simp only [SS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, D_add, D_1, D_con]; ring
  · rw [show w.1 = a.1.2 from congrArg Prod.snd c]
    simp only [SS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, D_mul, D_con, show F (eqT _) = _ from d2 _ (.inr rfl), show F 0 = _ from d2 _ (.inl rfl), ev]
    congr 2; rw [mul_assoc]; congr 1; linear_combination (-C.D v3.p) * tw
  · rintro ⟨_, _, _⟩ _ ⟨⟨w, rfl⟩, rfl⟩
    simp only [d1]; rw [show (C.dl (zs ++ w)).take 7 = C.dl zs by simp [dl, ← d1]]; rfl
#print axioms runM
end Cx
end TowerProofs.ReferenceVerifier
