import Authority.AuthorityProofs.ApprovalInterface
import Authority.AuthorityProofs.CellWeightAdjoint
import Join.ApprovalRow
/-! Places and the words by their pieces. -/
open Finset Polynomial LoggedLedger.ApprovalProof
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
namespace ByteValidator.ApprovalWords
open _root_.ByteValidator.Core
attribute [local irreducible] tab ByteValidator.sum lagx Xt WT KA dot dotAt gvs cws qws rhos des ByteValidator.words
theorem arrN_eq' (X : ℕ → Fin (2 ^ 32)) : ∀ i ≤ 64, ∀ j : Fin 64, arrN (X ·) i j = Draw.arr red X i j
  | 0, _, _ => rfl
  | i + 1, h, j => by
    have r : red (64 - i) (X i) < 64 - i := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (X i).2 (by omega))
    rw [Draw.arr, Equiv.Perm.mul_apply, ← arrN_eq' X i (by omega), arrN, Equiv.swap_apply_def]
    congr 1
    simp only [Fin.ext_iff, apply_ite Fin.val, Draw.val_of (show i < 64 by omega), Draw.val_of (show i + red (64 - i) (X i) < 64 by omega)]
def XF (s : Str) (i : ℕ) : Fin (2 ^ 32) := ⟨val (sl s (6 * i) 4), (val_lt _).trans_le (Nat.pow_le_pow_right (n := 256) (j := 4) (by decide) (List.length_take_le _ _))⟩
def rawP (s : Str) (i : ℕ) : ℕ := 16 * arrN (XF s ·) (i + 1) i + val (sl s (6 * i + 4) 1) % 16
theorem ap_eq (s) : apPlaces s = ((List.range 37).map (rawP s)).mergeSort := congrArg (List.mergeSort · _) (List.map_congr_left fun i m =>
  congrArg (16 * · + _) (arrN_congr _ (fun k l => tab_get _ (by have := List.mem_range.1 m; omega)) _))
theorem str_eq (s) (i : Fin 37) : rawP s i / 16 = Draw.str (S := 64) red (fun j : Fin 37 => XF s j) i := by
  rw [Draw.str, Draw.pick, ← arrN_eq' _ _ (by omega), Draw.val_of (by omega), arrN_congr (Y := (XF s ·)) _ fun k l => by rw [dif_pos (by omega)], rawP]; omega
theorem mem_ap {s p} : p ∈ apPlaces s ↔ ∃ i < 37, rawP s i = p := by simp [ap_eq]
theorem sorted (l : List ℕ) : l.mergeSort.Pairwise (· ≤ ·) :=
  (List.pairwise_mergeSort (fun a b c => by simp; omega) (fun a b => by simp; omega) l).imp of_decide_eq_true
theorem rise (s) : (apPlaces s).Pairwise fun a b => a / 16 < b / 16 := by
  rw [ap_eq]
  refine ((sorted _).and (((List.mergeSort_perm ..).pairwise_iff (R := fun a b => a / 16 ≠ b / 16) Ne.symm).2 (List.pairwise_map.2
    (List.nodup_range.imp_of_mem fun {a b} x y n e => n ?_)))).imp fun h => by omega
  exact congrArg Fin.val (Draw.str_inj Draw.shift (by decide) _ (Fin.ext ((str_eq s ⟨a, List.mem_range.1 x⟩).symm.trans (e.trans (str_eq s ⟨b, List.mem_range.1 y⟩)))))
theorem places_ok (s : Str) : (apPlaces s).length = 37 ∧ (apPlaces s).Nodup ∧ ∀ p ∈ apPlaces s, p < 1024 :=
  ⟨by simp [ap_eq], (rise s).imp fun h e => by omega, fun p m => by
    obtain ⟨i, l, rfl⟩ := mem_ap.1 m
    have : rawP s i / 16 < 64 := (str_eq s ⟨i, l⟩).trans_lt (Fin.is_lt _)
    omega⟩
theorem pl_lt (s) {q} (l : q < 37) : (apPlaces s).getD q 0 < 1024 := by
  rw [List.getD_eq_getElem _ _ (l.trans_eq (places_ok s).1.symm)]; exact (places_ok s).2.2 _ (List.getElem_mem _)
theorem pl_up (s q) : ∀ d, q + d < 37 → (apPlaces s).getD q 0 / 16 + d ≤ (apPlaces s).getD (q + d) 0 / 16
  | 0, _ => le_rfl
  | d + 1, l => by
    have n := (places_ok s).1
    have := List.pairwise_iff_getElem.1 (rise s) (q + d) (q + (d + 1)) (by omega) (by omega) (by omega)
    have := pl_up s q d (by omega)
    rw [List.getD_eq_getElem _ _ (by omega : q + d < _)] at this
    rw [List.getD_eq_getElem _ _ (by omega : q + (d + 1) < _)]; omega
noncomputable def v2 : (Fin 2 → Byte) ≃ Fin (4096 * 16) := (valE 2).trans (finCongr (by norm_num))
/-- The third coin's draw. -/
theorem law3 : ∃ k : Ans → (Fin 37 → Fin (2 ^ 32)) × (Fin 37 → Fin (4096 * 16)), Draws 0 (fun _ => True) k ∧
    ∀ a i, 16 * (Draw.str (S := 64) (fun m w => w * m / 2 ^ 32) (k a).1 i).1 + ((k a).2 i).modNat.1 ∈ apPlaces (acoin 2 a) := by
  let n : Fin 37 × Fin 4 ⊕ Fin 37 × Fin 2 → ℕ := Sum.elim (fun z => 64 * 1 + 6 * z.1 + z.2) fun z => 64 * 1 + (6 * z.1 + 4) + z.2
  have inj : Function.Injective fun x => ((Fin.ofNat 512 (n x / 64), Fin.ofNat 64 (n x)) : Fin 512 × Fin 64) := by
    have b : ∀ x, n x < 512 := by rintro (x | x) <;> simp only [n, Sum.elim_inl, Sum.elim_inr] <;> omega
    intro x y e
    simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat] at e
    have : n x = n y := by have := b x; have := b y; omega
    clear e; revert x y
    rintro (⟨x, t⟩ | ⟨x, t⟩) (⟨y, u⟩ | ⟨y, u⟩) e <;> simp only [n, Sum.elim_inl, Sum.elim_inr] at e <;> simp [Fin.ext_iff] <;> omega
  let e : (Fin 37 × Fin 4 ⊕ Fin 37 × Fin 2 → Byte) ≃ (Fin 37 → Fin (2 ^ 32)) × (Fin 37 → Fin (4096 * 16)) := (Equiv.sumArrowEquivProdArrow _ _ _).trans
    (.prodCongr ((Equiv.curry _ _ _).trans (.piCongrRight fun _ => Tables.v4)) ((Equiv.curry _ _ _).trans (.piCongrRight fun _ => v2)))
  refine ⟨fun a => e fun x => byN a (n x), fun E => ?_, fun a i => mem_ap.2 ⟨i, i.2, ?_⟩⟩
  · rw [P_unif, pow_zero, div_one, one_mul]
    exact (PolyMultLevels.Pr_mono fun _ x => x.2).trans_eq ((Pr_inst _ _ _).trans ((Pr_slice inj fun x => E (e x)).trans (PolyMultLevels.Pr_equiv e E)))
  · rw [show (e fun x => byN a (n x)).1 = fun j : Fin 37 => XF (acoin 2 a) j from _root_.funext fun j => Fin.ext (congrArg val (sl_out (n := 222) (o := 6 * j) (w := 4) a 1 (by
      show _ ≤ 222; omega)).symm), ← str_eq, show (((e fun x => byN a (n x)).2 i).modNat : ℕ) =
        val (List.ofFn fun t : Fin 2 => byN a (64 * 1 + (6 * i + 4) + t)) % 16 from rfl, rawP, acoin, sl_out (o := 6 * i + 4) (w := 1) a 1 (by show _ ≤ 222; omega)]
    simp only [List.ofFn_succ, List.ofFn_zero, val, Fin.val_zero]; omega
theorem num_eq (s : Str) (o n) : (s.toArray.extract o (o + n)).toList = sl s o n := by simp [sl, List.extract]
def Jf (ac : Str) : List ℕ := ((List.range 37).foldl (fun (u : Array Nat × List Nat) i =>
  let a := u.1.swapIfInBounds i (i + val (ac.toArray.extract (1232 + 6 * i) (1232 + 6 * i + 4)).toList * (64 - i) / 2 ^ 32)
  (a, (16 * a[i]! + val (ac.toArray.extract (1236 + 6 * i) (1236 + 6 * i + 1)).toList % 16) :: u.2)) (Array.range 64, [])).2.mergeSort
theorem swaps_eq (s : Str) : ∀ n ≤ 37, (List.range n).foldl (fun (u : Array Nat × List Nat) i => let a := u.1.swapIfInBounds i (i + XF s i * (64 - i) / 2 ^ 32)
    (a, (16 * a[i]! + val (sl s (6 * i + 4) 1) % 16) :: u.2)) (Array.range 64, []) = (tab 64 (arrN (XF s ·) n), ((List.range n).map (rawP s)).reverse)
  | 0, _ => Prod.ext (Array.ext (by simp) fun i a b => by rw [← getElem!_pos (tab _ _), tab_get _ (by simpa using a)]; simp [arrN]) rfl
  | n + 1, l => by
    have r : XF s n * (64 - n) / 2 ^ 32 < 64 - n := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (XF s n).2 (by omega))
    have : (tab 64 (arrN (XF s ·) n)).swapIfInBounds n (n + XF s n * (64 - n) / 2 ^ 32) = tab 64 (arrN (XF s ·) (n + 1)) := by
      rw [Array.swapIfInBounds, dif_pos (by simp; omega), dif_pos (by simp only [tab_size]; omega)]
      refine Array.ext (by simp) fun i a b => ?_
      rw [tab_size] at b
      rw [← getElem!_pos (tab _ _), tab_get _ b, arrN, Array.getElem_swap]
      split_ifs <;> rw [← getElem!_pos (tab _ _), tab_get _ (by omega)]
    rw [List.range_succ, List.foldl_append, swaps_eq s n (by omega), List.foldl_cons, List.foldl_nil, this]; simp [rawP, tab_get _ (by omega : n < 64)]
theorem Jf_eq (ac) : Jf ac = apPlaces (ac.drop 1232) := by
  have := swaps_eq (ac.drop 1232) 37 le_rfl
  simp only [XF, sl, List.drop_drop, show ∀ i, 1232 + (6 * i + 4) = 1236 + 6 * i by omega] at this
  simp only [Jf, num_eq, sl, this, ap_eq]
  exact ((List.mergeSort_perm ..).trans ((List.reverse_perm _).trans (List.mergeSort_perm ..).symm)).eq_of_pairwise (fun _ _ _ _ => le_antisymm) (sorted _) (sorted _)
def Wd (T : ApTab) (ds : Str) (Ga r th : V) (J : Array ℕ) : ApW := let Zg := J.map fun j => lagx WT[j + 32]! 5 #[1]
  { a2 := (ByteValidator.words ds 15).push (Y1 * (gvs T r th)[T.nw]!) ++ tab 148 (fun i => F.ofBool (J[i / 4]!.testBit (i % 4))) ++
      tab 1036 (fun i => F.ofBool (J[i / 28]! / 16 = i / 28 + i % 28)) ++ rhos r ++ des th ++ J.map (fun j => WT[(j + 32) / 32]!) ++ #[0, 0, 0]
    wr := tab 5587 fun i => if i % 151 < 68 then dotAt (cws r th (gvs T r th)) (32 * (i % 151)) Zg[i / 151]! 0 32 else if i % 151 < 135 then
      dotAt (qws r th) (4 * (i % 151 - 68)) (tab 148 fun i => dot Zg[i / 4]! (r.map (Xt · 1 5))[i % 4]! 32) (4 * (i / 151)) 4 else 0
    gw := tab 604 fun i => if i % 4 < 3 then (tab 176 fun i => dotAt Ga i KA 0 8)[8 * (i % 4) + i / 4]! else dotAt Ga (24 + i / 4) KA 0 2
    N := J.flatMap fun j => Xt WT[j + 32]! 1 7 }
theorem words_Wd (T : ApTab) (as m g ac) : T.words as m g ac = Wd T ((List.range 3).flatMap (fun i => (as.drop (60 * i)).take 60 ++ zero 4) ++ m ++ le 16 (g * 2 ^ 36))
    (Gam ac) (rs ac) (ths (ac.drop 416)) (apPlaces (ac.drop 1232)).toArray := by
  rw [← Jf_eq]; unfold ApTab.words Wd gvs cws qws rhos des Las Zs; rfl
theorem a2_get (T ds Ga r th) {J : Array ℕ} (n : J.size = 37) (i : ℕ) : (Wd T ds Ga r th J).a2[i]! = if i < 15 then F.word ds i else if i = 15 then (wts T r th).2 else
    if i < 164 then .ofBool (J[(i - 16) / 4]!.testBit ((i - 16) % 4)) else if i < 1200 then .ofBool (J[(i - 164) / 28]! / 16 = (i - 164) / 28 + (i - 164) % 28) else
    if i < 1228 then (rhos r)[i - 1200]! else if i < 1364 then (des th)[i - 1228]! else if i < 1401 then WT[(J[i - 1364]! + 32) / 32]! else #[0, 0, 0][i - 1401]! := by
  have a : (rhos r).size = 28 := by unfold rhos; simp
  have b : (des th).size = 136 := by unfold des; simp
  simp only [Wd, get_append, Array.push_eq_append, Array.size_append, words_eq, tab_size, a, b, Array.size_map, n, Array.size_singleton, Nat.reduceAdd]
  split_ifs <;> first | omega | rfl | exact tab_get _ (by omega) | exact get_map _ (by omega) | (subst i; rfl)
theorem word_cut (s : Str) {N o i} (h : o + 16 * i + 16 ≤ N) : F.word ((s.take N).drop o) i = F.word (s.drop o) i := by
  rw [word_take, word_take (s.drop o), List.drop_drop, List.drop_drop, List.drop_take, List.take_take, min_eq_left (by omega)]
theorem tab_ext' {α n} {f g : ℕ → α} (h : ∀ i < n, f i = g i) : tab n f = tab n g := by unfold tab; exact congrArg _ (_root_.funext fun i => h i i.2)
theorem flat_at (f : ℕ → V) (n : ∀ j, (f j).size = 128) {i} (h : i < 128) : ∀ (l : List ℕ) q, q < l.length → (l.toArray.flatMap f)[128 * q + i]! = (f (l.getD q 0))[i]!
  | a :: l, q, k => by
    rw [show (a :: l).toArray.flatMap f = f a ++ l.toArray.flatMap f by simp [← Array.toList_inj], get_append, n]
    cases q with
    | zero => rw [if_pos (by omega)]; simp
    | succ q => rw [if_neg (by omega), show 128 * (q + 1) + i - 128 = 128 * q + i by omega, flat_at f n h l q (by simpa using k)]; rfl
theorem lagx5 (y) {c} (h : c < 32) : (lagx y 5 #[1])[c]! = Lg wt 32 c y := by
  rw [lagx_get y 5 _ c (by simpa using h) (by simp), show c >>> 5 = 0 by omega, show (#[1] : V)[0]! = 1 from rfl, one_mul]
  exact pd_eq (pd_el 5 c) (pd_lg (by decide) h ClaimLayer.LayerProofs.PD.id') (range 32) (fun p m => have := mem_range.1 m
    ⟨by omega, (el_at (by omega) 5 (by omega)).trans (lg_at (by decide) h this).symm⟩) (by simp) y
theorem p5_col (W : ApW) {q e q' i} (l : e < 5) (a : q' < 37) (b : i < 151) : W.p5 (5 * q + e) (256 * q' + i) =
    if q' ≠ q then 0 else if e < 4 then W.gw[4 * i + e]! else W.wr[151 * q + i]! := by
  rw [ApW.p5, ApW.a5, tab_get _ (by omega)]
  simp only [show (256 * q' + i) / 256 = q' by omega, show (256 * q' + i) % 256 = i by omega, a, b, and_self, if_true, sum_eq, Pi.single_apply, ite_mul, one_mul, zero_mul]
  by_cases x : q' = q
  · subst x; interval_cases e <;> simp [sum_range_succ]
  · rw [if_pos x, if_neg (by omega), zero_add, sum_eq_zero fun u m => if_neg (by have := mem_range.1 m; omega)]
theorem p5_msg (W : ApW) {q e e' i} (k : q < 37) (l : e < 5) (a : e' < 5) (b : i < 101) : W.p5 (5 * q + e) (256 * (40 + e') + i) =
    if e' = e then W.N[128 * q + i]! else 0 := by
  rw [ApW.p5, ApW.a5, tab_get _ (by omega)]
  simp only [show (256 * (40 + e') + i) / 256 = 40 + e' by omega, show (256 * (40 + e') + i) % 256 = i by omega, sum_eq, Pi.single_apply, ite_mul, one_mul, zero_mul]
  rw [if_neg (by omega), if_pos (by omega), sum_eq_single_of_mem q (mem_range.2 k) fun u _ n => if_neg (by omega)]
  exact if_congr (by omega) rfl rfl
variable (T : ApTab) {as m ac : Str} (g : ℕ) (h : as.length = 180 ∧ m.length = 32 ∧ ac.length = 1454)
include h
theorem low : ApLow ((T.words as m g ac).a2[·]!) as m g ((apPlaces (ac.drop 1232)).getD · 0) := by
  have n : (apPlaces (ac.drop 1232)).toArray.size = 37 := (places_ok _).1
  have J : ∀ q : ℕ, (apPlaces (ac.drop 1232)).toArray[q]! = (apPlaces (ac.drop 1232)).getD q 0 := fun q => by simp
  have l0 : ∀ i < 3, ((as.drop (60 * i)).take 60 ++ zero 4).length = 8 * 8 := fun i l => by simp; omega
  have e : ∀ j, lane ((List.range 3).flatMap (fun i => (as.drop (60 * i)).take 60 ++ zero 4) ++ m ++ le 16 (g * 2 ^ 36)) j = if j < 24 then lane (sl as (60 * (j / 8)) 60) (j % 8)
      else if j < 28 then lane m (j - 24) else lane (le 16 (g * 2 ^ 36)) (j - 28) := fun j => by
    rw [(by simp [List.range_succ] : ∀ (f : ℕ → Str) a b, (List.range 3).flatMap f ++ a ++ b = f 0 ++ (f 1 ++ (f 2 ++ (a ++ b)))), lane_append _ (l0 0 (by omega)), lane_append _ (l0 1 (by omega)), lane_append _ (l0 2 (by omega)), lane_append (k := 4) _ h.2.1]
    simp only [lane_fill, sl]
    split_ifs <;> first | omega | exact congrArg _ (by omega) | (congr 4 <;> omega)
  refine ⟨fun i l k a => ?_, fun k l => ?_, ?_, fun q l => ⟨⟨by simpa using (Nat.le_add_left ..).trans (pl_up _ 0 q (by omega)), ?_⟩, fun j a => ?_, fun j a => ?_⟩⟩
  pick_goal 4
  · have := pl_up (ac.drop 1232) q (36 - q) (by omega)
    have := pl_lt (ac.drop 1232) (q := q + (36 - q)) (by omega)
    omega
  all_goals simp (disch := omega) only [words_Wd, a2_get _ _ _ _ _ n, if_pos, if_neg, J]
  · rw [F.word, F.word, e, e, if_pos (by omega), if_pos (by omega)]; congr 4 <;> omega
  · rw [F.word, F.word, e, e, if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]; congr 2 <;> omega
  · rw [F.word, e, e]
    exact (show F.word (le 16 (g * 2 ^ 36)) 0 = _ from F.toNat_inj (by rw [word_eq, F.toNat_ofNat, F.toNat_ofNat, List.drop_zero, val_le]; omega))
  · congr 3 <;> omega
  · rw [show (164 + 28 * q + j - 164) / 28 = q by omega, show (164 + 28 * q + j - 164) % 28 = j by omega]; simp [F.ofBool, eq_comm]
theorem pieces : let W := T.words as m g ac; let co := ac.take 1232; let r := rs co; let th := ths (co.drop 416); let w := wts T r th
    let y := fun q => wt ((apPlaces (ac.drop 1232)).getD q 0 + 32)
    W.a2[15]! = w.2 ∧ (∀ i < 28, W.a2[1200 + i]! = (rhos r)[i]!) ∧ (∀ i < 136, W.a2[1228 + i]! = (des th)[i]!) ∧
    ∀ q < 37, W.a2[1364 + q]! = sb (y q) 5 ∧ ∀ e < 5, (∀ q' < 37, ∀ i < 151, W.p5 (5 * q + e) (256 * q' + i) = if q' ≠ q then 0 else
      if e < 4 then ∑ j ∈ range (min 8 (26 - 8 * e)), KA[j]! * sym co (2 * (8 * e + j + i))
      else if i < 135 then ∑ c ∈ range 32, w.1[32 * i + c]! * Lg wt 32 c (y q) else 0) ∧
      ∀ e' < 5, ∀ i < 101, W.p5 (5 * q + e) (256 * (40 + e') + i) = if e' = e then aeval (y q) (Xp i) else 0 := by
  intro W co r th w y
  have n : (apPlaces (ac.drop 1232)).toArray.size = 37 := (places_ok _).1
  have J : ∀ q : ℕ, (apPlaces (ac.drop 1232)).toArray[q]! = (apPlaces (ac.drop 1232)).getD q 0 := fun q => by simp
  have er : rs ac = r := tab_ext' fun s l => by rw [word_cut _ (by omega)]
  have et : ths (ac.drop 416) = th := congrArg (Array.map _) (by rw [words_eq, words_eq]; exact tab_ext' fun s l => (word_cut _ (by omega)).symm)
  have G : ∀ i < 176, (Gam ac)[i]! = sym co (2 * i) := fun i l => by
    rw [Gam, tab_get _ (by omega), if_pos l, num_eq, sym, sl, sl, List.drop_take, List.take_take, min_eq_left (by omega)]
  obtain ⟨ds, eW⟩ : ∃ ds, W = Wd T ds (Gam ac) r th _ := ⟨_, er ▸ et ▸ words_Wd T as m g ac⟩
  have yq : ∀ q < 37, WT[(apPlaces (ac.drop 1232)).getD q 0 + 32]! = y q := fun q l => WT_get (by have := pl_lt (ac.drop 1232) l; omega)
  refine ⟨?_, fun i l => ?_, fun i l => ?_, fun q l => ⟨?_, fun e k => ⟨fun q' a i b => ?_, fun e' a i b => ?_⟩⟩⟩
  · rw [eW, a2_get _ _ _ _ _ n]; rfl
  iterate 2 simp (disch := omega) only [eW, a2_get _ _ _ _ _ n, if_pos, if_neg, Nat.add_sub_cancel_left]
  · have := pl_lt (ac.drop 1232) l
    simp (disch := omega) only [eW, a2_get _ _ _ _ _ n, if_pos, if_neg, J, Nat.add_sub_cancel_left]
    rw [wt_sb (by omega), WT_get (by omega), Nat.shiftRight_eq_div_pow]
  · have z : ∀ c < 32, (((apPlaces (ac.drop 1232)).toArray.map fun j => lagx WT[j + 32]! 5 #[1])[q]!)[c]! = Lg wt 32 c (y q) := fun c x => by
      rw [get_map _ (by omega), J, yq q l, lagx5 _ x]
    rw [p5_col _ k a b, eW]
    refine if_congr Iff.rfl rfl (ite_congr rfl (fun x => ?_) fun _ => ?_) <;> simp only [Wd] <;> rw [tab_get _ (by omega)]
    · rw [show (4 * i + e) % 4 = e by omega, show (4 * i + e) / 4 = i by omega]
      split
      · rw [tab_get _ (by omega), dotAt_eq, min_eq_left (by omega)]
        exact sum_congr rfl fun j u => by have := mem_range.1 u; rw [G _ (by omega), zero_add, mul_comm, add_right_comm]
      · rw [dotAt_eq, show e = 3 by omega]
        exact sum_congr rfl fun j u => by have : j < 2 := mem_range.1 u; rw [G _ (by omega), zero_add, mul_comm, add_right_comm]
    · rw [show (151 * q + i) % 151 = i by omega, show (151 * q + i) / 151 = q by omega]
      split_ifs
      · rw [dotAt_eq]
        exact sum_congr rfl fun c u => by have := mem_range.1 u; rw [zero_add, z c this]; simp only [w, wts]; rw [tab_get _ (by omega), if_pos (by omega)]
      · omega
      · rw [dotAt_eq, sum_congr rfl fun s u => by
          have := mem_range.1 u; rw [tab_get _ (by omega), dot_eq, show (4 * q + s) / 4 = q by omega, show (4 * q + s) % 4 = s by omega, mul_sum], sum_comm]
        refine sum_congr rfl fun c u => ?_
        have := mem_range.1 u
        simp only [w, wts, z c this]
        rw [tab_get _ (by omega), if_neg (by omega), sum_eq, sum_mul, show (32 * i + c) / 32 = i by omega, show (32 * i + c) % 32 = c by omega]
        exact sum_congr rfl fun s _ => by ring
      · rfl
  · rw [p5_msg _ l k a b, eW]
    simp only [Wd]
    rw [flat_at _ (fun _ => Xt_size ..) (by omega) _ q (l.trans_eq n.symm), yq q l, Xt_get _ _ (by omega), one_mul]
end ByteValidator.ApprovalWords
#print axioms ByteValidator.ApprovalWords.law3
#print axioms ByteValidator.ApprovalWords.pieces
#print axioms ByteValidator.ApprovalWords.low
