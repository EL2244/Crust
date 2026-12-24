import TowerProofs.MaskedSections
import TowerProofs.MaskedVerifier
/-! HM for the evaluators of the masked format. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open IndexMaps WeightExact Fmt
attribute [local irreducible] instFintypeQ
/-- further decidable facts on the masked format -/
structure GoodH (f : Fmt) (P : SlotProgramsModel.Prog) (po : ℕ) (q : Lv) : Prop where
  num : f.pl = true ∧ 0 < f.C ∧ 4 * f.C + f.H + 4 ≤ f.nU ∧ f.nU ≤ 2 ^ (f.LN + 1) ∧ q.fb = 1 ∧ q.np = 14 ∧ po % 2048 = 0 ∧ po + 2048 ≤ 2 ^ f.sp
  nd : (f.clm.map (·.2)).eraseDups.Nodup
  ct : ∀ l < 4, ∀ y < 128, ∀ t k, toK ((f.ct (8 * (128 * t + 2 * k + y / 32 % 2) + y / 64 * 4 + y % 4)).testBit (y % 32 / 4 * 4 + l)) = KL.cb P l t k y
namespace Cx
variable {Msg Cell : Type} [Fintype Cell] {C : Cx Msg Cell} {f : Fmt} {RS : LV}
theorem dl_drop (l : LV) (n) : C.dl (l.drop n) = (C.dl l).drop n := List.map_drop
theorem dl_take (l : LV) (n) : C.dl (l.take n) = (C.dl l).take n := List.map_take
theorem t0m (d : RS.length = f.LN + 10 ∧ 1 ≤ f.LN) {u} (h : u < (f.nU + 3) / 4) : C.D (g (f.T0m RS) u) = eqT ((C.dl RS).drop 11) u := by
  rw [T0m, eql_k _ h, sl, List.take_of_length_le (l := RS.drop _) (by simp; omega), dl_drop]
theorem unit_m (d : RS.length = f.LN + 10 ∧ 1 ≤ f.LN) {U a b} (h : U < f.nU) (e : a = U / 4 ∧ b = U % 4) : C.D (g (f.T0m RS) a * g (eql (sl RS 9 2)) b) = eqT ((C.dl RS).drop 9) U := by
  have := eqT_app (((C.dl RS).drop 9).take 2) (((C.dl RS).drop 9).drop 2) U
  rw [List.take_append_drop, List.length_take_of_le (by simp [dl_len]; omega), List.drop_drop] at this
  rw [D_mul, t0m d (by omega), eql_k _ (by rw [show (sl RS 9 2).length = 2 by simp [sl]; omega]; omega), this, mul_comm, sl, dl_take, dl_drop, e.1, e.2]; rfl
theorem slot_m {l} {s : LV} (j) (b : s.length = IndexMaps.ns l) (d : 11 ≤ RS.length) : ∑ i ∈ range (2 ^ (C.dl s).length), et (C.dl s) i ^ 2 ^ j * eqT (((C.dl RS).drop 9).take 2) i = C.E j [g s 0, g s 1] (RS.drop 9) := by
  have lp := dl_len (C := C) RS
  rw [E, dl_drop]; unfold IndexMaps.ns at b; split_ifs at b
  · obtain ⟨p, q, rfl⟩ := List.length_eq_two.mp b
    rw [ee_sum j rfl (by simp [dl_len]; omega), WeightExact.ee_take _ _ _ (by simp [dl_len])]; rfl
  · rw [List.length_eq_zero_iff.mp b, TowerProofs.Lv.drop_cons (η := C.dl RS) (by omega), TowerProofs.Lv.drop_cons (η := C.dl RS) (j := 9 + 1) (by omega)]; simp [dl, g, ee, eqP, tenE, et, eqT, CharTwo.sub_eq_add]
theorem grM {P TB D} {c : Coin Cell} (x : Fits f (kl f) P) (nd : (f.clm.map (·.2)).eraseDups.Nodup) (ht : ∀ t v, (∀ i < 8, (v.getD (go i) []).length ≤ 2 ^ f.gb (go i)) → C.tv t v = KL.tv (clms f TB) TB t v)
    (a : ℕ → LV) (η : LV) (φ : ℕ × List (ℕ × ℕ) → Q) (l : ∀ i < 8, (a i).length = (clms f TB).gb i) (k : η.length = lg f.clm.length) :
    ∑ i ∈ range (2 ^ lg f.clm.length), eqT (C.dl η) i * ((mkV c f P TB D).zc i (C.dl ((List.range 8).flatMap a)) * φ ((mkV c f P TB D).fl i)) =
    (f.GS.map fun t => C.D (f.cfT [a 2, a 1, a 0, a 5, a 4, a 3, a 7, a 6, η] η t) * φ ((ksT t).headD 0, chain D ((ksT t).take 1) (ksT t).tail)).sum := by
  obtain ⟨c1, c2, c3⟩ := chunk_eq (clms f TB) (fun i => C.dl (a i)) 8 fun i k => by simp [dl, l i k]
  rw [show C.dl ((List.range 8).flatMap a) = (List.range 8).flatMap fun i => C.dl (a i) from List.map_flatMap]
  generalize (List.range 8).flatMap (fun i => C.dl (a i)) = pt at *
  have hT : ∀ t < 48, C.D (g ((R 48).map (tabT · (([a 2, a 1, a 0, a 5, a 4, a 3, a 7, a 6, η].take 8).map fun l => eqt l))) t) = mle pt (TB t) := fun t m => by
    have v : ∀ i < 8, ((([a 2, a 1, a 0, a 5, a 4, a 3, a 7, a 6, η].take 8).map fun l => eqt l).map C.dl).getD (go i) [] = C.dl (eqt (a i)) := fun i k => by interval_cases i <;> rfl
    rw [R, g_map _ m, D_tab, ht _ _ fun i k => by rw [v i k, dl_len, (eqt_full (C := C) _).1, l i k]; rfl, mle_eq, c1, ip_comm]
    refine sum_congr rfl fun y hy => congrArg _ ((KL.tens_congr _ 8 (fun i k y b => ?_) y (mem_range.mp hy)).trans (c3 y (mem_range.mp hy)))
    rw [v i k, ← D_g, eqt_k _ (l i k) (brev_lt _ _)]; exact ProgramTables.et_brev ((dl_len _).trans (l i k)) b
  have hZ : ∀ i < 8, C.D (g ((ZT [a 2, a 1, a 0, a 5, a 4, a 3, a 7, a 6, η]).getD (go i) []) 0) = mle ((clms f TB).chunk pt i) (eqT []) := fun i k => by
    rw [c2 i k, show (ZT [a 2, a 1, a 0, a 5, a 4, a 3, a 7, a 6, η]).getD (go i) [] = (a i).foldl (fun z x => g z 0 * (x + 1) :: z) [1] by interval_cases i <;> rfl, Cx.D, d_Z _ _ _ _ (Nat.zero_le _),
      List.take_of_length_le (by simp), ← et_brev rfl (by positivity), KL.brev_zero, mle_eq, TowerProofs.ip, sum_eq_single 0 (fun _ _ n => by simp [eqT, n]) (by simp)]; simp [eqT, dl]
  have mem : ∀ i < f.clm.length, f.clm.getD i default ∈ f.clm := fun i k => by simp [k]
  let F := fun t : List (Option ℕ) => (∏ j ∈ range 8, (t.getD (go j) none).elim (mle ((clms f TB).chunk pt j) (eqT [])) fun _ => 1) * φ ((ksT t).headD 0, chain D ((ksT t).take 1) (ksT t).tail)
  rw [List.map_congr_left (g := fun t => (∑ i ∈ range f.clm.length, if (f.clm.getD i default).2 = t then et (C.dl η) i * mle pt (TB (f.clm.getD i default).1) else 0) * F t) fun t _ => ?_,
    grp_sum f.GS ((List.mergeSort_perm _ _).nodup_iff.mpr nd) _ _ fun i k => by simpa [GS] using ⟨_, mem i k⟩]
  · refine Eq.trans (sum_congr rfl fun i _ => ?_) ((sum_et (C.dl η) ((dl_len _).trans k) fun v c => v * (f.clm[c]?).elim 0 fun q => mle pt (TB q.1) * F q.2).trans ?_)
    · simp only [mkV, facs, clms, F]
      cases f.clm[brev (lg f.clm.length) i]? with
      | none => simp [mle_eq, TowerProofs.ip]
      | some q => rw [mul_assoc, prod_congr rfl fun j m => by rw [Option.bind_some, if_pos (mem_range.mp m)]]; rfl
    · rw [← sum_subset (range_mono x.k.1) fun c _ m => by rw [List.getElem?_eq_none (not_lt.mp (mt mem_range.mpr m))]; simp]
      exact sum_congr rfl fun c m => by simp only [List.getD_eq_getElem?_getD (l := f.clm), List.getElem?_eq_getElem (mem_range.mp m), Option.getD_some, Option.elim_some, mul_assoc]
  · rw [cfT, D_prod, ← mul_assoc]
    refine congrArg (· * _) (congrArg₂ _ ((fm_sum C.tv C.ρ (default : ℕ × List (Option ℕ)) (·.2 = t) (fun q i => (g (eqt η f.clm.length) i, g _ q.1)) _).trans (sum_congr rfl fun i m => ?_)) ?_)
    · exact if_congr Iff.rfl (congrArg₂ _ (d_eqt _ _ _ (mem_range.mp m)) (hT _ (x.c _ (mem i (mem_range.mp m))).1)) rfl
    · have : ∀ (Z : ℕ → Tm) (o : List ℕ), ((o.filterMap fun i => if t.getD i none = none then some (Z i) else none).map C.D).prod = (o.map fun i => (t.getD i none).elim (C.D (Z i)) fun _ => 1).prod := fun Z o => by
        induction o with
        | nil => rfl
        | cons i o ih => rw [List.map_cons, List.prod_cons, ← ih, List.filterMap_cons]; cases t.getD i none <;> simp
      rw [this, prod_congr rfl fun j k => by rw [← hZ j (mem_range.mp k)]]
      simp only [prod_range_succ, prod_range_zero, go, List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
theorem pinM (cb : f.CB = cbQ) {nv} (e : nv = f.LN + 9 ∧ 10 ≤ nv) (o : LV) (w : ℕ → Q) (a : o.length = 14 * (f.LN + 1 + 16 - 0)) (b : ∀ i < o.length, w i = C.D (g o i)) (p) (k : p < 14) :
    C.Eta f (etaC 14 (8 + 8) (nv - 10) (TowerProofs.om cbQ) (fun a => (fun i => w (pix nv i + (8 + nv) * a), fun i => w (17 + i + (8 + nv) * a))) p) ({ f with LN := f.LN + 1 }.ptT 0 0 o p) := by
  have s := pinC C (f := { f with LN := f.LN + 1 }) cb (np := 14) (nv := nv + 1) ⟨by show f.LN + 1 + 16 = _; omega, by omega, by omega⟩ o w a b p k
  generalize ({ f with LN := f.LN + 1 } : Fmt).ptT 0 0 o p = h at s ⊢
  obtain ⟨x, rfl⟩ : ∃ x, nv = x + 10 := ⟨nv - 10, by omega⟩
  have lh : h.length = f.LN + 17 := by have := congrArg List.length s; simp [etaC, k, dl_len] at this; omega
  have z : f.LN = x + 1 := by omega
  simp only [etaC, dif_pos k, List.drop_zero, show 7 + (x + 10 + 1) = 8 + (x + 10) by omega] at s
  refine ⟨fun i l => ?_, ?_, fun V l => ?_⟩
  · rw [D_g, ← s]; interval_cases i <;> simp [etaC, k, pix]
  · rw [D_g, ← s, z, List.getD_append_right _ _ _ (x + 1 + 16) (by simp), List.getD_eq_getElem _ _ (n := _ - _) (by simp), List.getElem_ofFn]; simp [etaC, k, pix, List.ofFn_succ]; congr 1; omega
  · rw [List.map_congr_left (g := fun j => g V j + g (h.take (f.LN + 16)) j + 1) fun j m => by simp at m; simp [g, List.getD, List.getElem?_take_of_lt (show j < f.LN + 16 by omega)], Cx.D,
      d_pin _ _ _ _ _ _ (by omega) (by simp; omega), dl_drop, List.map_take, show h.map _ = C.dl h from rfl, ← s, z]
    refine congrArg (fun t => tenE 0 (eqP t) _) ?_
    simp [etaC, k, pix, List.ofFn_succ]
    exact List.ext_getElem (by simp) fun i _ _ => by cases i <;> simp
theorem decM (q p) (KY zs c : LV) (Zm) (a : zs.length = 7) (b : c.length = 38) : mle (C.dl zs ++ [C.D Zm]) ((lvM C.c (unK C.dK (C.enc (C.dl KY))) f q p).dec (C.enc (C.dl c))) = C.D (f.xM KY zs Zm c) := by
  have u : ∀ j < 33, unK C.dK (C.enc (C.dl KY)) (C.enc (C.dl c)) j = C.D (g ((R 33).map fun j => ip (KY.drop j) (c.drop 33) (g c j)) j) := fun j l => by
    rw [R, g_map _ l, D_ip _ _ _ _ 5 (by simp [b]), unK, add_comm]; simp [dK_enc, g]
  have o := sum_eq1 (C.dl zs)
  simp only [xM]
  generalize (R 33).map _ = y at u
  generalize hx : ip _ (eql zs) = t
  have e0 : folds (C.dl zs) ((lvM C.c (unK C.dK (C.enc (C.dl KY))) f q p).dec (C.enc (C.dl c))) (2 * 0) = C.D t := by
    rw [← hx, D_ip _ _ _ _ 128 (by simp [R]), D_0, add_zero, folds_eq, dl_len, a]
    refine sum_congr rfl fun i m => (mul_comm ..).trans (congrArg₂ (· * ·) ((if_pos (mem_range.mp m)).trans ?_) (eql_k zs (by simpa [a] using m)).symm)
    have m : i < 128 := mem_range.mp m
    rw [pow_zero, pow_one, show R 128 = List.range 128 from rfl, g_map _ m, decQ, if_pos rfl, mul_zero, mul_zero, add_zero]; beta_reduce; rw [u _ (by omega), u _ (by omega)]; rfl
  have e1 : folds (C.dl zs) ((lvM C.c (unK C.dK (C.enc (C.dl KY))) f q p).dec (C.enc (C.dl c))) (2 * 0 + 1) = C.D (g y 32) := by
    rw [folds_eq, ← one_mul (C.D _), ← o, sum_mul]
    exact sum_congr rfl fun i _ => congrArg _ ((if_neg (by rw [dl_len, a]; omega)).trans (u 32 (by omega)))
  rw [mle, folds_snoc, fold, e0, e1]; simp [CharTwo.sub_eq_add]; ring
variable (C) in
theorem hM {P TB D q u r p v s po} {S : LV} (h : GoodM f P TB D q u r p v s) (x : GoodX f P) (y : GoodH f P po q) (t : Tabs f P TB C.tv) (hs : f.nm ≤ S.length) :
    C.HM f D po S (plM f P) (slotM f P TB (C.dl S)) (w1s (f.nU - 1)) (clms f TB) (mkV C.c f P TB D).zc (mkV C.c f P TB D).fl q fun ky => lvM C.c (unK C.dK ky) f q p := by
  obtain ⟨f, rfl⟩ : ∃ f' : Fmt, f = { f' with gg := 0 } := ⟨f, by rw [← h.num.1]⟩
  have n := y.num; have z := x.fit.n; have ne : f.neu = f.C := x.fit.e.2.2.2.2.2.1; have nu := h.ok.2.1.nu; obtain ⟨-, -, l1, l2, l3, l4, -⟩ := h.lv
  dsimp only [kl, Num] at n z nu l2 l4
  have F : C.Fit { f with gg := 0 } (kl { f with gg := 0 }) P := ⟨t.n, ⟨rfl, ne, rfl, n.2.1, by show 4 * f.C ≤ f.nU; omega, z.2.2.1⟩, y.ct⟩
  have A := hp F h.ok.2.1 n.1 x.nt; have T := hT C x.fit h.ok.2.1 t.p [] hs; have K := hK C x.fit y.nd t.ml [] (C.dl S)
  refine ⟨A.c, A.W, fun l a al rho s b c => ⟨(A.fin l a al rho s 0 b c).2.1, fun j _ RS d => ?_⟩, ⟨rfl, rfl, fun _ _ => rfl⟩, grM x.fit y.nd t.ml, K.kap, T.om,
    fun a rho rc r b c d e => ((T.out a rho rc [] 0 b c d rfl).2.1 r e).imp_left (·.trans (congrArg C.D (if_pos x.fit.e.2.2.2.2.2.2))), fun j _ rc RS a d => ⟨?_, ?_⟩,
    fun _ => ⟨rfl, n.2.2.2.2.2.1.symm, l2.2.1, by show 8 + 2 + (p.nv - 10) = f.LN + 9; omega, by omega, by dsimp only; rw [← l2.2.2.2.1, ← l2.1]; rfl⟩,
    fun _ => ⟨fun w a => (fun i => w (pix p.nv i + (8 + p.nv) * a), fun i => w (17 + i + (8 + p.nv) * a)), by dsimp only; rw [← l2.2.2.2.1, ← l2.1]; rfl, by rw [n.2.2.2.2.2.1]; exact pinM h.ok.1 ⟨l4, l1⟩⟩, fun ky => ?_, fun KY zs c Zm _ a b => decM q p KY zs c Zm a b, fun rho m c a b d => ?_, fun V m c a b d => ?_⟩
  · dsimp only at b d
    have lr : ((((C.dl rho).take (9 + lg f.neu)).drop 3).take (lg f.neu)).length = lg f.neu := by simp [dl_len]; omega
    show wPm 0 f.C (lg f.neu) ((C.dl rho).take (9 + lg f.neu)) _ _ _ = _
    rw [wPm, wEm, slot_m j c (by omega), Nat.sub_zero, List.drop_length, List.take_length, show ee j ([] : List Q).reverse _ = 1 from rfl, one_mul, ← mul_assoc, mul_comm (ee _ _ _), D_ip _ _ _ _ f.C ((min_le_left ..).trans (ne ▸ (eu_ok F).1)), D_0, add_zero (M := Q)]
    refine congrArg₂ _ (congrArg _ ?_) (sum_congr rfl fun i m => congrArg₂ _ (congrArg (· ^ 2 ^ j) ?_) ?_)
    · rw [E, ic_eq, List.drop_take, List.take_take, min_eq_left (by omega), show 9 + lg f.neu - (3 + lg f.neu) = 6 by omega]; simp only [clM, dl, sl, List.map_append, List.map_take, List.map_drop]
    · refine Eq.trans ?_ ((eu_ok F).2 i ((mem_range.mp m).trans_eq ne.symm)).symm; rw [List.drop_take, List.take_take, min_eq_left (by omega), sl, dl_take, dl_drop]
    · have := mem_range.mp m; exact ((t0m (f := f) ⟨d, by omega⟩ (by omega)).symm.trans (by simp [g]; rfl))
  · dsimp only at a d
    show wKm 0 f.C f.H (lg f.nu) _ _ _ _ = _
    rw [wKm, show ee j ([] : List Q).reverse _ = 1 from rfl, one_mul, D_ip _ _ _ _ (2 * f.C + f.H) (by simp [TPT, R]), D_0, add_zero (M := Q),
      ← sum_subset (range_mono (show 2 * f.C + f.H ≤ 2 ^ (lg f.nu + 1) by rw [pow_succ]; omega)) fun u _ m => by have := mt mem_range.mpr m; rw [unit, if_neg (by omega), if_neg this]; simp]
    refine congrArg₂ _ ?_ (sum_congr rfl fun i m => ?_)
    · rw [E, E, dl_drop, ic_eq]
      iterate 9 (obtain _ | ⟨_, rc⟩ := rc; (simp at a <;> omega))
      simp [dl, sl, ee, eqP, tenE, ic, IndexMaps.pick, mul_assoc]
    · have m := mem_range.mp m
      rw [show unit f.C f.H 0 (4 * f.C) i = some (if i < 2 * f.C then 4 * (i / 2) + i % 2 else 4 * f.neu + i - 2 * f.C) by unfold unit; split_ifs <;> congr 1 <;> omega]
      exact congrArg₂ _ (congrArg (· ^ 2 ^ j) (d_tp _ _ (nu := f.nu) a m (by omega)).symm) ((unit_m (f := f) ⟨d, by omega⟩ (by split_ifs <;> omega) ⟨(Nat.add_div_right _ (by decide)).symm, (Nat.add_mod_right ..).symm⟩).symm.trans (by rw [ETm, R, g_map _ m]; rfl))
  · rw [w1s, mul_assoc (C.E _ _ _), D_mul, D_mul, emT, unit_m (U := f.nU - 1) ⟨d, by show 1 ≤ f.LN; omega⟩ (by show _ < f.nU; omega) ⟨rfl, rfl⟩, E, sl, dl_take, dl_drop]; simp only [D_g, ic_eq]
  · obtain ⟨_, nco, lk, _, _, _, _⟩ := q; obtain ⟨_, _, nv, k, _, _, _, _, _, _, _, _, _, _, _⟩ := p
    dsimp only at n l1 l2 l3 l4; obtain ⟨rfl, rfl, rfl, rfl, l2⟩ := l2; obtain ⟨-, -, -, -, rfl, rfl, -⟩ := n
    obtain ⟨π, a, b⟩ := (hL C (f := { f with gg := 0 }) (q := ⟨1, nco, lk, _, _, _, 14⟩) (a0 := 0) (d := 0) (D := 0) (G := 0) h.ok.1 ⟨by show 0 + 7 + (8 + 2 + (nv - 10)) = f.LN + 16; omega, l2.2.2.2.2.2.1, l2.2.1, l2.2.2.1, fun _ => rfl⟩
      (pinC C h.ok.1 (nv := nv) ⟨by show f.LN + 16 = _; omega, l1, by norm_num⟩)).qch
    refine ⟨π, a, fun o w c d => ⟨(b o w c d).1, ((List.forall₂_and_left _ _).mpr ⟨fun x m => (?_ : bitM x = bitsT x), (b o w c d).2⟩).imp fun _ _ e => e.1 ▸ e.2⟩⟩
    obtain ⟨⟨y, i⟩, m', rfl⟩ := List.mem_map.mp m
    obtain ⟨gi, -, m⟩ := List.mem_flatMap.mp (List.fst_mem_of_mem_zipIdx m')
    split_ifs at m; swap; · cases m
    obtain ⟨_, -, e⟩ := List.mem_map.mp m; cases e
    exact congrArg (_, ·) (List.map_congr_left fun j l => by simp only [R, List.mem_range] at l; simp [show 32 * (i % 4) + j < 128 by omega])
  · dsimp only at a
    have e := et_blk (r := C.dl rho) (s := 11) (by rw [dl_len]; omega) c (po / 2048) (by omega)
    rw [show c + 2 ^ 11 * (po / 2048) = po + c by omega, dl_len, a] at e
    rw [trunc, if_pos (brev_lt _ _), et_brev ((dl_len _).trans a) (by show _ < 2 ^ f.sp; omega), e, mul_comm, ← dl_take, ← dl_drop]
    exact congrArg₂ _ (d_eqt _ _ _ (by omega)).symm ((d_eqt _ _ _ b).symm.trans (by simp [g]))
  · dsimp only at a
    have e := eqT_add (((C.dl V).drop 7).take 8) (((C.dl V).drop 7).drop 8) (n := 8) (by simp [dl_len]; omega) (show c < 2 ^ 8 by omega) (f.nU - 1)
    rw [List.take_append_drop, show c + 2 ^ 8 * (f.nU - 1) = 256 * (f.nU - 1) + c by omega] at e
    rw [trunc, if_pos (by show _ < 2 ^ (f.LN + 1 + 8); rw [pow_add]; dsimp only; omega), dl_drop, e, mul_comm, emT, unit_m (U := f.nU - 1) ⟨by simp; omega, by show 1 ≤ f.LN; omega⟩ (by show _ < f.nU; omega) ⟨rfl, rfl⟩, dl_drop, List.drop_drop, List.drop_drop,
      ← dl_drop V 7, ← dl_take]
    exact congrArg _ ((eql_k _ b).symm.trans (by simp [g]; rfl))
#print axioms hM
end Cx
end TowerProofs.ReferenceVerifier
