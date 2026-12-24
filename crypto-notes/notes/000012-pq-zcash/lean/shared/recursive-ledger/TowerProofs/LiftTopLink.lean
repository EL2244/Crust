import TowerProofs.LiftTop
import TowerProofs.MaskedTopAssembled
/-! The link for the top: VML follows refML. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open IP Fmt IndexMaps WeightExact
attribute [local irreducible] instFintypeQ
structure GoodL (f : Fmt) (P : SlotProgramsModel.Prog) (lb la : ℕ) (q : Lv) : Prop where
  num : f.pl = true ∧ 0 < f.C ∧ q.fb = 1 ∧ q.np = 14 ∧ f.nm ≤ f.ns ∧ f.ns = 2 * (2 ^ (f.gg + lb) + 2 ^ la + 2 ^ (f.gg + lb)) ∧ lb + 4 ≤ f.sp ∧ la ≤ 15 ∧ lg (f.gg + max f.sp 19) ≤ 64
  ct : ∀ l < 4, ∀ y < 128, ∀ t k, toK ((f.ct (8 * (128 * t + 2 * k + y / 32 % 2) + y / 64 * 4 + y % 4)).testBit (y % 32 / 4 * 4 + l)) = KL.cb P l t k y
namespace Cx
variable {Msg Cell α β γ σ τ : Type} [Fintype Cell] {C : Cx Msg Cell} {f : Fmt} {n : ℕ} {x : PV} {F : AV Q n} {sw : ℕ → ℕ} {sp : ℕ → ℕ → ℕ}
local notation "S0" => C.c.src f.X
theorem D_mleT (F) : ∀ (r : LV) i, C.D (mleT F r i) = mle (C.dl r) fun J => C.D (F (i + brev r.length J))
  | [], _ => rfl
  | t :: r, i => by
    have := mle_lin (C.dl r) (fun J => C.D (F (i + brev r.length J))) (fun J => C.D (F (i + 2 ^ r.length + brev r.length J))) (1 + C.D t) (C.D t)
    rw [← D_mleT F r, ← D_mleT F r] at this
    refine Eq.trans (by simp [mleT]; ring) (this.symm.trans (congrArg (mle _) (funext fun J => ?_)))
    simp [fold, brev, show (2 * J + 1) / 2 = J by omega, add_assoc, CharTwo.sub_eq_add]; ring
theorem D_wKH (c rp j p) : wKh f.gg f.C f.H (lg f.nu) (shU f) (C.dl c) (C.dl rp) j (C.dl p) = C.D (f.wKH c rp j p) := by
  simp only [wKh, wKH, D_mul, D_eeT, D_sum, List.map_map, sum_R, dl_rev, dl_take, dl_drop, ic_eq, Function.comp_def, D_fr, D_eqb, et]
  exact congrArg _ (sum_congr rfl fun u _ => congrArg _ (by cases unit .. <;> simp only [Option.elim, D_eqb, dl_drop, D_0]))
theorem D_wPH (r b j p) : wPh f.gg f.C f.NT (shU f) (C.dl r) (C.dl b) j (C.dl p) = C.D (f.wPH r b j p) := by
  simp only [wPh, wEh, wPH, D_mul, D_eeT, D_sum, List.map_map, sum_R, dl_rev, dl_app, dl_take, dl_drop, ic_eq, Function.comp_def, D_fr, D_eqb, et, List.length_take, List.length_drop, dl_len]
section
variable {P : SlotProgramsModel.Prog} (h : C.HP f (plE (kl f) P f.NT))
include h
theorem frontL_tr {l} (hl : l < 4) (k) (c : LV) (a : C.RV n x F.1) : C.Tr γ (f.frontT sw sp k l c x) (mfrontX C.dK S0 f.X sw sp (9 + f.NT) (plH f P).rot k l (C.dl c) F)
    (C.RRT n (fun a b => a.1.1.length = 9 + f.NT + 13 ∧ b.1 = ((C.dl a.1.1).take (9 + f.NT), (C.dl a.1.1).drop (9 + f.NT), C.D a.1.2) ∧ C.RV n a.2 b.2.1) 1) :=
  (pe_tr _ _ _ c a).bind (by
    rintro s ⟨_, V⟩ ⟨rfl, e, z⟩
    exact tr_snd (n := 3) fun m _ => tr_res (z.add ((RV.mul m).add (.M m))) (tr_ch fun al => tr_0 ⟨e, rfl, ((RV.M m).add (.smul rfl ((RV.M m).add (.smul rfl (.M m))))).add (.c ((rotP h e).1 l hl al))⟩))
theorem slotL_tr {l} (hl : l < 4) (k) {s : LV × Tm} (e : s.1.length = 9 + f.NT + 13) (a : C.RV n x F.1) : C.Tr γ (f.slotL sw k l s x)
    (mslotX C.dK S0 f.X sw IndexMaps.ns (plH f P).rot k l ((C.dl s.1).take (9 + f.NT), (C.dl s.1).drop (9 + f.NT), C.D s.2) F) (C.RRT n (fun a b => C.RC f a.1 b.1 ∧ C.RV n a.2 b.2.1) 0) :=
  (pq_tr _ _ a).bind (by
    rintro b ⟨_, V⟩ ⟨rfl, u, z⟩
    obtain ⟨r1, r2, r3⟩ := rot_ok (C := C) e
    exact tr_0 ⟨⟨fun r v => ⟨by have := ((h.fin l hl s.2 _ b.1 0 r1 u).2.1 r v).1; rw [r2] at this; exact this, rfl⟩, fun j p => by rw [← D_wPH, dl_take, r3]; rfl⟩, z⟩)
theorem layersL_tr : ∀ l < 4, ∀ (c : LV) x (F : AV Q n), C.RV n x F.1 → C.Tr γ (f.layersL sw sp l c x) (mlayersX C.dK S0 f.X sw sp (9 + f.NT) IndexMaps.ns (plH f P).rot (klp f) l (C.dl c) F)
    (C.RRT n (fun a b => ∀ j, C.RC f (a j).1 (b j).1 ∧ C.RV n (a j).2 (b j).2.1) (2 * l + 1))
  | 0, hl, c, x, F, a => by
    rw [layersL, mlayersX]
    exact (frontL_tr h hl _ c a).bR (j := 0 + 0) (by rintro s ⟨_, V⟩ ⟨e, rfl, z⟩; exact (slotL_tr h hl _ e z).bR fun _ _ y => tr_0 fun _ => y)
  | l + 1, hl, c, x, F, a => by
    rw [layersL, mlayersX, show 2 * (l + 1) + 1 = 1 + (0 + (2 * l + 1 + 0) + 1) by omega]
    refine (frontL_tr h hl _ c a).bR ?_
    rintro s ⟨_, V⟩ ⟨e, rfl, z⟩
    refine tr_snd (n := 1) fun m _ => (pq_tr _ _ (.M m)).bind ?_
    rintro q ⟨_, W⟩ ⟨rfl, u, w⟩
    refine tr_snd (n := 1) fun b _ => tr_res (w.add (.smul (by have := (rotP h e).2 _ hl l.succ_pos s.1.2 _ u; simp only [plH, PlE.rot] at this ⊢; exact this) (.M b))) ((slotL_tr h hl _ e (z.add (.M m))).bR fun _ _ y => ?_)
    have := layersL_tr l (by omega) (s.1.1.take (9 + f.NT) ++ q.1) _ _ (RV.M (sw := sw) (k := klp f (l + 1) + 2 * (9 + f.NT) + 29 + 27) (i := 0) b rfl)
    rw [dl_app, dl_take] at this
    exact this.bR fun _ _ o => tr_0 fun j => by by_cases e : j = l + 1; exacts [by rw [if_pos e, if_pos e]; exact y, by rw [if_neg e, if_neg e]; exact o j]
end
variable (C f) in
def RM (a : CmT) (b : CmX Q) : Prop := b.c = C.dl a.c ∧ ∀ r : LV, r.length = f.sp → b.o (C.dl r) = C.D (a.o r) ∧ b.κ (C.dl r) = C.D (a.κ r)
theorem postL_tr {S P TB t b B X Y} (h : C.HT f [] S (slotE f (kl f) P TB (C.dl S))) (e : ∀ i, B i = C.D (b i) ∧ C.RM f (X i) (Y i)) (a : C.RV n x F.1) :
    C.Tr γ (f.postL sw S t b X x) (mpostGX C.dK S0 f.X sw f.gg f.sp (10 + lg f.nu) (slotH f P TB (C.dl S)) t B Y F) (C.RRT n (fun a b => C.RC f a.1.1 b.1.1 ∧ b.1.2 = C.dl a.1.2 ∧ C.RV n a.2 b.2.1) 1) := by
  refine (pcub_tr _ _ _ a).bind ?_
  rintro y ⟨_, V⟩ ⟨rfl, l, z⟩
  refine (pcub_tr _ _ _ z).bind ?_
  rintro r ⟨_, W⟩ ⟨rfl, u, w⟩
  have k : ∀ (a : ℕ → Q) (c : ℕ → Tm), (∀ i, a i = C.D (c i)) → ∑ i ∈ range t, B i * ee 0 (Y i).c (C.dl y.1) * a i = C.D (sum ((ReferenceVerifier.R t).map fun i => b i * eqp (X i).c y.1 * c i)) := fun a c o => by
    simp only [D_sum, List.map_map, sum_R, Function.comp_def, D_mul, D_eqp, o, (e _).1, (e _).2.1]
  refine tr_snd (n := 4) fun m _ => tr_res (w.add ((RV.smul (k _ _ fun i => ((e i).2.2 _ u).1) ((RV.c (by rw [dK_enc, dK_enc, D_mul])).add (.M m))).add (.smul (k _ _ fun i => ((e i).2.2 _ u).2) (.M m))))
    (tr_raw (b := 1 + f.X) (n := 2) (π := fun w (i : Fin 2) => w (if 1 = 1 then 2 - 1 - i else i)) fun o l2 w hw => ?_)
  have e : (List.ofFn fun i : Fin 2 => w (if 1 = 1 then 2 - 1 - i else i)) = (C.dl o).reverse := by
    obtain ⟨p, q, rfl⟩ := List.length_eq_two.mp l2; simp [hw, dl, g]
  rw [e]
  refine (pq_tr _ _ (.sum fun i _ => .smul (by rw [D_eqb, dl_rev]) (.ite (.c (dK_enc ..)) (.M m)))).bind ?_
  rintro c ⟨_, U⟩ ⟨rfl, v, t⟩
  exact tr_0 ⟨⟨fun p k => ((h.out o r.1 c.1 y.1 0 l2 u v l).2.1 p k).imp_right (·.trans (D_mul ..).symm), fun j p => D_wKH ..⟩, rfl, t⟩
attribute [local irreducible] treeT mptreeX mleT in
theorem liftT_tr {D lb la} {S : LV} (k : lb + 4 ≤ f.sp) (b : ∀ i < 2 * (2 ^ (f.gg + lb) + 2 ^ la), C.dK C.x i = C.D (g S i)) :
    C.Tr γ (f.liftT (fun i => brev f.sp (D.lw i)) (fun i j => brev f.sp (D.lp i j)) lb la S) (preL C.c C.dK f D lb la C.x) (C.RRT f.sp (fun a b => ∀ j, C.RM f (a j).1 (b j).1 ∧ C.RV f.sp (a j).2 (b j).2.1) (4 + 0 + 1)) := by
  unfold liftT preL mliftX
  refine tr_raw fun d ld w hw => ?_
  simp only [ofFn_0 (f.gg + lb) ld hw (by omega), hw _ (Nat.lt_succ_self _), ← dl_take d]
  have lc : (d.take (f.gg + lb)).length = f.gg + lb := by simp [ld]
  generalize d.take (f.gg + lb) = c, g d (f.gg + lb) = de at lc ⊢
  have m : ∀ (r : LV) o j, r.length = j → o + 2 ^ j ≤ 2 ^ (f.gg + lb) + 2 ^ la → mle (C.dl r) (fun J => (prS C.dK C.x (o + brev j J)).1 + C.D de * (prS C.dK C.x (o + brev j J)).2) =
      C.D (mleT (fun i => dot [(de, S.toArray.getD (2 * i + 1) 0)] (S.toArray.getD (2 * i) 0)) r o) := fun r o j l u => by
    rw [D_mleT, l]; exact congrArg _ (funext fun J => by have := brev_lt j J; rw [prS, b _ (by omega), b _ (by omega)]; simp [g]; ring)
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
  · rw [if_pos j0, if_pos j0]; exact ⟨E 0, .c (by simpa only [zero_add] using m c 0 _ lc (by simp))⟩
  rw [if_neg j0, if_neg j0]
  by_cases j1 : j = 1
  · rw [if_pos j1, if_pos j1]; exact ⟨E 1, .M y⟩
  rw [if_neg j1, if_neg j1]
  refine ⟨⟨(dl_take ..).symm, fun rho l => ⟨rfl, by simp [D_eqp, dl]⟩⟩, v.add (.c ?_)⟩
  rw [D_mleT, dl_drop, show List.length _ = 4 by simp [lt, lc]]
  exact congrArg _ (funext fun J => by rw [kc, zero_add]; split_ifs; exacts [by rw [D_add, D_g]; rfl, rfl, rfl])
variable {P TB D lb la q u r p v s} (h : GoodT f P TB D 4 q u r p v s) (y : GoodL f P.z12 lb la q) (t : Tabs f P.z12 TB C.tv)
include h y t
attribute [local irreducible] layersL liftT postL batchT mlayersX preL mpostGX mbatchX omega pw psum AV.sum in
theorem midL_tr {S : LV} {nv} (ls : f.nm ≤ S.length) (hL : ∀ i < f.ns, C.dK C.x i = C.D (g S i)) :
    C.Tr γ (f.midL D (P.cls.getD 12 0) lb la S) ((mkL C.c f P D).midX C.dK S0 f.X IndexMaps.ns (plH f P.z12).rot (slotH f P.z12 TB (C.dl S)) (KL.omS (kl f) P) (w1s (bmT f)) nv (pick 0 · [7, 6, 5, 2, 1, 0]) (pick 0 · [10, 9, 8, 4, 3]) tfQ
      (preL C.c C.dK f D lb la C.x)) (C.RRT nv (fun a b => b.2 = C.D a.2 ∧ ∀ u : LV, b.1 (C.dl u) = C.D (a.1 u)) (1 + 2)) := by
  have z := h.x.fit.n
  have A := hp (C := C) ⟨t.n, ⟨rfl, h.x.fit.e.2.2.2.2.2.1, rfl, y.num.2.1, le_trans (Nat.le_add_right _ _) z.2.2.2.1, z.2.2.1⟩, y.ct⟩ h.ok.2 y.num.1 h.x.nt
  have T := hT C h.x.fit h.ok.2 t.p [] ls
  have O := omT (C := C) h
  generalize KL.omS (kl f) P = om at O ⊢
  unfold midL
  show C.Tr γ _ (
  (chalL 0 (C.c.rd (5 + f.X) fun w (i : Fin (9 + f.NT + 13)) => w i) fun t => mlayersX (n := f.sp) C.dK S0 f.X (fun i => brev f.sp (D.lw i)) (fun i j => brev f.sp (D.lp i j)) (9 + f.NT) IndexMaps.ns (plH f P.z12).rot (klp f) 3 (List.ofFn t) (AV.c 0)).bind fun l => (preL C.c C.dK f D lb la C.x).bind fun t => send 8 fun u => check ((l.2 ++ t.2).length + 4 + 3 ≤ max f.sp 19) <| chalL 0 (C.c.rd (lg (f.gg + max f.sp 19) + f.X) fun w => ((w (f.sp + f.gg), fun i : Fin f.sp => w i), fun i : Fin f.gg => w (f.sp + i))) fun b =>
  let r := (l.2 ++ t.2).length; let F : AV Q f.sp := AV.sum (r + 4 + 3) fun i => b.1.1 ^ (i + 1) • if i < r then (l.2 ++ t.2).getD i (AV.c 0) else if i < r + 4 then (l.1 (i - r)).2 else (t.1 (i - (r + 4))).2
  bindR (mpostGX (n := nv) C.dK S0 f.X (fun i => 256 * bmT f + i) f.gg f.sp (10 + lg f.nu) (slotH f P.z12 TB (C.dl S)) (3 + 1) (fun k => if k < 3 then b.1.1 ^ (r + 4 + k + 1) else 1)
    (fun k => if k < 3 then (t.1 k).1 else ⟨List.ofFn b.2, om (List.ofFn b.1.2), fun p => F.1 (eqT p) + F.1 0⟩)
    (AV.c (F.1 0) + AV.sum (r + 4 + 3) fun i => b.1.1 ^ (i + 1) • if i < r then AV.c 0 else if i < r + 4 then AV.M (fun i => 256 * bmT f + i) 0 (C.dK u) (i - r) else AV.c 0)) fun y =>
  mbatchX C.dK S0 f.X (fun i => 256 * bmT f + i) (pick 0 · [7, 6, 5, 2, 1, 0]) (pick 0 · [10, 9, 8, 4, 3]) tfQ (26 + 3 * f.gg + 3 * f.sp + 2 * lg f.nu) 6 (fun i => if i = 0 then y.2 else if i = 1 then AV.c 0 else AV.M (fun i => 256 * bmT f + i) 0 (C.dK u) (i - 2))
    fun i => if i = 0 then y.1.1 else if i = 1 then ⟨0, fun _ => 0, w1s (bmT f) y.1.2, fun _ => 0⟩ else (l.1 (i - 2)).1) _
  refine Tr.bind (R := C.RRT f.sp (fun a b => ∀ j, C.RC f (a j).1 (b j).1 ∧ C.RV f.sp (a j).2 (b j).2.1) (2 * 3 + 1)) (tr_raw fun o l w hw => ?_) ?_
  · rw [ofFn_0 _ l hw le_rfl, List.take_of_length_le (by rw [dl_len, l])]; exact layersL_tr A 3 (by omega) o _ _ (.c rfl)
  rintro l l' ⟨y1, y2, y3⟩
  refine Tr.bind (liftT_tr y.num.2.2.2.2.2.2.1 fun i l => hL i (y.num.2.2.2.2.2.1 ▸ l.trans_le (Nat.mul_le_mul_left _ (Nat.le_add_right ..)))) ?_
  rintro a a' ⟨z1, z2, z3⟩
  have ap := List.rel_append y2 z2
  have le : (l.2 ++ a.2).length + 4 + 3 ≤ max f.sp 19 := le_trans (by rw [List.length_append, y3, z3]) (le_max_right _ _)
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
attribute [local irreducible] midL foldT levels pins MkG.midX mfoldX opnX LvX.comX LvX.qryX tl chalL wts ip dual in
theorem runML_tk {nw xT un} (hx : ∀ (zs c : LV) Zm, zs.length = 7 → c.length = nw → mle (C.dl zs ++ [C.D Zm]) ((lvM C.c un f q p).dec (C.enc (C.dl c))) = C.D (xT zs Zm c)) (e : f.lv = q :: u :: r) :
    C.TK γ (f.runML D (P.cls.getD 12 0) lb la q nw xT) (VML C.c C.dK un f P TB D lb la q u r p v s).bind fun z o => o = (C.x,
      ((C.dl z.2.1).take 7 ++ [C.D z.1]) :: cutL ((lvs C.c C.dK f 1 (u :: r) (v :: s)).map (·.R)) ((C.dl z.2.1).drop 7), trunc f.mf (C.dK (C.enc (C.dl z.2.2)))) := by
  obtain ⟨-, -, l1, l2, -, nv, -, -, n1, n2, n3, -, n4, up⟩ := h.lv
  have HL := hLs C h.ok.1 1 7 u r s _ (hLU C h.ok.1 one_ne_zero ⟨n1.1, n2, n1.2.1, n1.2.2.1, n1.2.2.2.1, n3⟩ (by unfold Num at n1; omega)) up
  obtain ⟨-, -, y1, y2, y3, -⟩ := y.num
  show C.TK _ _ (fun k => IOP.bind (VML C.c C.dK un f P TB D lb la q u r p v s) k) _
  simp only [VML, MkG.VX, IOP.bind, com_bind, andThen_bind, OracleSection.assoc, qry_bind, bind_andThen]
  refine TK.bind (pinsT h y2 un) fun Pn d pd => TK.bind (tk_st _) ?_
  rintro S _ ⟨rfl, ls, es⟩
  have b : ∀ i < f.ns, C.dK C.x i = C.D (g S i) := fun i l => by rw [D_g, ← es]; simp [ReferenceVerifier.R, l]
  rw [show words C.dK f C.x = C.dl S from es]
  refine TK.bind (tk_lag 14) fun _ _ _ => TK.bind (midL_tr h y t (ls ▸ y3) b) ?_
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
attribute [local irreducible] runML VML
/-- no sealed columns -/
theorem runML0 (e : f.lv = q :: u :: r) : ∃ o, C.Run (VML C.c C.dK (unK C.dK (C.enc (C.dl KY0))) f P TB D lb la q u r p v s) (f.refML D (P.cls.getD 12 0) lb la false) (C.x, o) := by
  have := runML_tk h y t (fun zs c Zm a b => dec0 (decM q p KY0 zs (c ++ List.replicate 5 0) Zm a (by simp [b])) b) e 0 .ret [] _ fun b x => by rw [show b = _ from x]; exact Run.ret
  rw [bind_ret', List.append_nil] at this; rw [refML, e, if_neg Bool.false_ne_true]; exact ⟨_, this⟩
/-- sealed columns: the key comes first -/
theorem runML1 (e : f.lv = q :: u :: r) : ∃ ky o, C.Run (.send 74 fun ky => (VML C.c C.dK (unK C.dK ky) f P TB D lb la q u r p v s).bind fun o => .ret (ky, o)) (f.refML D (P.cls.getD 12 0) lb la true) (ky, C.x, o) := by
  have := runML_tk h y t (fun zs c Zm => decM q p (vars 0 37) zs c Zm) e 37 (fun o => .ret (C.enc (C.dl (vars 0 37)), o)) [] _ fun b x => by rw [show b = _ from x]; exact Run.ret
  rw [List.append_nil, dl_vars] at this; rw [refML, e, if_pos rfl]; exact ⟨_, _, .snd (v := 0) (n := 37) this⟩
#print axioms runML0
#print axioms runML1
end Cx
end TowerProofs.ReferenceVerifier
