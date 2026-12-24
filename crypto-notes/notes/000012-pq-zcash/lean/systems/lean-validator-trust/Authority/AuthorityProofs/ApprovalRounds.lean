import Validator.ValidatorProofs.Join
import Validator.ValidatorProofs.CoinLengths
import Authority.ApprovalTables.RoundPoints
/-! The rounds of an approval: back, early; clashes on effective tapes. -/
open Finset Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
def Apx.rd (o : Apx) (i : ℕ) : Rnd := o.rs.getD i default
namespace CallFormat
open TapeTheorems ByteValidator.Core SealLevels
variable {g g0 g' : Log} {aty aty' : Str} {x x' : Stmt} {R R' : ℕ → Rnd}
def AStp (g : Log) (aty : Str) (x : Stmt) (R : ℕ → Rnd) (i : ℕ) : Prop := ∃ ds,
  gb g 4 rQa (aq aty x (lkOf R i) i) = some ((R i).pt, ds) ∧ g (R i).pt = some (R i).ans ∧ (R i).deps = ds ++ ddOf [] R i
theorem apx_spec {o} (h : apx g aty x = some o) : o.x = x ∧ o.rs = [o.rd 0, o.rd 1, o.rd 2] ∧ ∀ i < 3, AStp g aty x o.rd i := by
  simp only [apx, arnds, Option.bind_some, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
  obtain ⟨_, ⟨_, ⟨_, ⟨z0, a0, y0, b0, rfl⟩, z1, a1, y1, b1, rfl⟩, z2, a2, y2, b2, rfl⟩, rfl⟩ := h
  refine ⟨rfl, rfl, fun i l => ?_⟩
  interval_cases i
  exacts [⟨_, a0, b0, rfl⟩, ⟨_, a1, b1, rfl⟩, ⟨_, a2, b2, rfl⟩]
/-- Lengths that V tests. -/
def Wf (aty : Str) (x : Stmt) : Prop := aty.length = 32 ∧ x.m.length = 32 ∧ x.as.length = 180 ∧ x.g < 2 ^ 16
theorem rQa_len : rQa.length = 40 := by decide +kernel
theorem ads_len {s : Str} (l : s.length = 180) : ∀ {i}, i < 3 → (ads s i).length = 60 + 64 * i
  | 0, _ => sl_len (by omega)
  | i + 1, h => by simp only [ads, List.length_append, ads_len l (by omega : i < 3), zero_len, sl_len (s := s) (o := 60 * (i + 1)) (n := 60) (by omega)]; omega
theorem aq_len (w : Wf aty x) {lk i} (k : lk.length = 32) (h : i < 3) : (aq aty x lk i).length = 188 + 64 * i := by
  simp only [aq, List.length_append, w.1, w.2.1, k, le_len, ads_len w.2.2.1 h]; omega
theorem ads_inj {s s' : Str} (l : s.length = 180) (l' : s'.length = 180) : ∀ {i}, i < 3 → ads s i = ads s' i → ∀ j ≤ i, ads s j = ads s' j
  | 0, _, e, _, u => Nat.le_zero.1 u ▸ e
  | i + 1, h, e, j, u => u.lt_or_eq.elim (fun u => ads_inj l l' (by omega) (List.append_inj ((List.append_assoc ..).symm.trans (e.trans (List.append_assoc ..)))
      ((ads_len l (by omega)).trans (ads_len l' (by omega)).symm)).1 j (by omega)) (· ▸ e)
theorem aq_inj (w : Wf aty x) (w' : Wf aty' x') {lk lk' i i'} (k : lk.length = 32) (k' : lk'.length = 32) (h : i < 3) (h' : i' < 3)
    (e : aq aty x lk i = aq aty' x' lk' i') : i = i' ∧ aty = aty' ∧ x.m = x'.m ∧ x.g = x'.g ∧ ∀ j ≤ i, ads x.as j = ads x'.as j := by
  obtain rfl : i = i' := by have := congrArg List.length e; rw [aq_len w k h, aq_len w' k' h'] at this; omega
  obtain ⟨e, a⟩ := List.append_inj' e ((ads_len w.2.2.1 h).trans (ads_len w'.2.2.1 h).symm)
  obtain ⟨e, b⟩ := List.append_inj' e (by simp)
  obtain ⟨c, d⟩ := List.append_inj (List.append_inj' (List.append_inj' e rfl).1 (k.trans k'.symm)).1 (w.1.trans w'.1.symm)
  exact ⟨rfl, c, d, le_inj (w.2.2.2.trans (by norm_num)) (w'.2.2.2.trans (by norm_num)) b, ads_inj w.2.2.1 w'.2.2.1 h a⟩
theorem aq_tail (w : Wf aty x) {lk i z} (h : i < 3) (e : gb g 4 rQa (aq aty x lk i) = some z) : z.1.drop 68 = sl x.as (60 * i) 60 := by
  obtain ⟨s, t, u, l, v⟩ : ∃ s t : Str, aq aty x lk i = s ++ (t ++ sl x.as (60 * i) 60) ∧ t.length = 4 ∧ 16 < s.length := by
    cases i
    · exact ⟨aty ++ x.m ++ lk ++ le 4 1 ++ (le 28 x.g).take 24, (le 28 x.g).drop 24, by rw [← List.append_assoc, List.append_assoc _ (List.take _ _), List.take_append_drop]; rfl,
        by simp, by simp; omega⟩
    · exact ⟨_, zero 4, by rw [aq, ads, List.append_assoc (ads _ _), ← List.append_assoc], rfl, by simp; omega⟩
  have := w.2.2.1
  rw [show 68 = 64 + 4 from rfl, ← List.drop_drop, gb_tail (u ▸ e) rQa_len v (by rw [List.length_append, l, sl_len (by omega)]), List.drop_left' l]
/-- One last point, two roles: one input. -/
theorem gb_inj' (b : Inj g) {a ro ro' s s' z z'} (l : ro.length = 40) (l' : ro'.length = 40) (h : gb g a ro s = some z) (h' : gb g a ro' s' = some z')
    (e : z.1 = z'.1) : s = s' := by
  obtain ⟨_, _, _, _, u, v⟩ := gb_abs h l
  obtain ⟨_, _, _, _, u', v'⟩ := gb_abs h' l'
  exact v.uniq b v' le_rfl (u.symm.trans (e.trans u'))
theorem add_sub (h : ∀ i < 3, AStp g aty x R i) {i j} (l : j ≤ i) (lt : i < 3) : ddOf [] R j ⊆ (R i).deps := by
  induction l with
  | refl => obtain ⟨_, -, -, e⟩ := h _ lt; exact fun _ m => e ▸ List.mem_append_right _ m
  | step _ ih => obtain ⟨_, -, -, e⟩ := h _ lt; exact fun _ m => e ▸ List.mem_append_right _ (.tail _ (ih (by omega) m))
theorem astp_loc (h : ∀ i < 3, AStp g aty x R i) {i} (lt : i < 3) (e : ∀ p ∈ (R i).deps, g0 p = g p) : (∀ j < i, g0 (R j).pt = some (R j).ans) ∧
    ∀ j ≤ i, ∃ ds, gb g0 4 rQa (aq aty x (lkOf R j) j) = some ((R j).pt, ds) := by
  refine ⟨fun j l => (e _ (add_sub h (j := j + 1) l lt (.head _))).trans (h j (by omega)).choose_spec.2.1, fun j l => ?_⟩
  obtain ⟨ds, a, -, b⟩ := h j (by omega)
  refine ⟨ds, go_loc a fun p m => e p ?_⟩
  have : p ∈ (R j).deps := b ▸ List.mem_append_left _ m
  exact l.lt_or_eq.elim (fun l => add_sub h (j := j + 1) l lt (.tail _ this)) (· ▸ this)
theorem aback (b : Inj g0) (h : ∀ i < 3, AStp g aty x R i) (h' : ∀ i < 3, AStp g' aty' x' R' i) (w : Wf aty x) (w' : Wf aty' x') {i i'} (lt : i < 3) (lt' : i' < 3)
    (e : ∀ p ∈ (R i).deps, g0 p = g p) (e' : ∀ p ∈ (R' i').deps, g0 p = g' p) (u : (R i).pt = (R' i').pt) :
    i = i' ∧ aty = aty' ∧ (∀ j ≤ i, (R j).pt = (R' j).pt) ∧ ∀ j < i, (R j).ans = (R' j).ans := by
  obtain ⟨a1, a2⟩ := astp_loc h lt e
  obtain ⟨b1, b2⟩ := astp_loc h' lt' e'
  obtain ⟨rfl, rfl, m, n, q⟩ := aq_inj w w' (lk_len _ _) (lk_len _ _) lt lt' (gb_inj b rQa_len (a2 i le_rfl).choose_spec (b2 i' le_rfl).choose_spec u)
  have an : ∀ j < i, (R j).pt = (R' j).pt → (R j).ans = (R' j).ans := fun j u v => Option.some.inj ((a1 j u).symm.trans (v ▸ b1 j u))
  have pt : ∀ j ≤ i, lkOf R j = lkOf R' j → (R j).pt = (R' j).pt := fun j u v => by
    obtain ⟨_, c⟩ := a2 j u
    obtain ⟨_, d⟩ := b2 j u
    rw [aq, v, q j u, m, n, ← aq, d] at c
    exact (Prod.mk.inj (Option.some.inj c)).1.symm
  have all : ∀ j ≤ i, (R j).pt = (R' j).pt := fun j => by
    induction j with
    | zero => exact fun u => pt 0 u rfl
    | succ j ih => exact fun u => pt _ u (congrArg lnk (an j u (ih (by omega))))
  exact ⟨rfl, rfl, all, fun j u => an j u (all j u.le)⟩
/-- Links that lie across two calls: 28 + 4 and 12 + 20 bytes; a digest, 28 + 4. -/
def OrdCross (g : Log) (Bf : Pt → Pt → Prop) : Prop := ∀ {p y q q0 z}, g p = some y → g q0 = some z → (q.drop 8).take 32 = lab z →
  q0.drop 100 ++ (q.drop 48).take 4 = lnk y ∨ (q0.drop 112).take 12 ++ (q.drop 48).take 20 = lnk y ∨ (q0.drop 48).take 28 ++ (q.drop 48).take 4 = lab y → Bf p q
theorem gb_str2 {Bf} (O : Ord g Bf) (O2 : OrdCross g Bf) {a ro s z p y} (h : gb g a ro s = some z) (l : ro.length = 40) (e : g p = some y)
    (ls : s.length = 252 ∨ s.length = 316) (k : (s.drop 64).take 32 = lnk y) : Bf p z.1 := by
  rcases ls with ls | ls
  · refine go_at O h (t := 1) (by omega) l fun q0 _ _ _ u v => O2 e u (cv_lab ..) (.inl ?_)
    rw [show 100 = 48 + 52 from rfl, ← List.drop_drop, v, gpt_48 _ _ _ _ (cv_len _), if_neg one_ne_zero, zf_self (by simp; omega), zf_self (by simp; omega), ← k, ls]
    simp only [List.drop_take, List.take_take, List.drop_drop]
    exact (List.take_add (i := 28) (j := 4)).symm ▸ by simp [List.drop_drop]
  · refine go_at O h (t := 0) (by omega) l fun q0 _ _ _ u v => O2 e u (cv_lab ..) (.inr (.inl ?_))
    rw [show 112 = 48 + 64 from rfl, ← List.drop_drop, v, gpt_48 _ _ _ _ (cv_len _), if_pos rfl, zf_self (n := 80) (s := List.take 80 _) (by simp; omega), ← k, ls, zf,
      List.drop_append_of_le_length (by simp; omega), List.take_append_of_le_length (by simp; omega)]
    simp only [List.drop_take, List.take_take, List.drop_drop]
    exact (List.take_add (i := 12) (j := 20)).symm ▸ by simp [List.drop_drop]
theorem gb_str3 {Bf} (O : Ord g Bf) (O2 : OrdCross g Bf) {a ro s z p y} (h : gb g a ro s = some z) (l : ro.length = 40) (e : g p = some y)
    (ls : s.length = 188) (k : s.take 32 = lab y) : Bf p z.1 := by
  refine go_at O h (t := 0) (by omega) l fun q0 _ _ _ u v => O2 e u (cv_lab ..) (.inr (.inr ?_))
  rw [v, gpt_48 _ _ _ _ (cv_len _), if_pos rfl, zf_self (n := 80) (s := List.take 80 _) (by simp; omega), ← k, ls, zf, List.take_append_of_le_length (by simp; omega)]
  simp only [List.take_take, List.drop_drop]
  exact (List.take_add (i := 28) (j := 4)).symm
theorem aq_lk (w : Wf aty x) {lk i} (k : lk.length = 32) : ((aq aty x lk i).drop 64).take 32 = lk := by
  simp only [aq, List.append_assoc]
  rw [← List.append_assoc, List.drop_left' (by simp [w.1, w.2.1]), List.take_left' k]
theorem aearly {Bf} (O : Ord g Bf) (O2 : OrdCross g Bf) (h : ∀ i < 3, AStp g aty x R i) (w : Wf aty x) : ∀ i < 3, ∀ p ∈ (R i).deps, Bf p (R i).pt := by
  intro i lt
  induction i with
  | zero => obtain ⟨ds, a, -, e⟩ := h 0 lt; rw [e]; exact List.forall_mem_append.2 ⟨fun p m => (go_all O a p m).resolve_left nofun, nofun⟩
  | succ i ih =>
    obtain ⟨ds, a, -, e⟩ := h _ lt
    have b : Bf (R i).pt (R (i + 1)).pt := gb_str2 O O2 a rQa_len (h i (by omega)).choose_spec.2.1 (by rw [aq_len w (lk_len _ _) lt]; omega) (aq_lk w (lk_len _ _))
    rw [e]
    exact List.forall_mem_append.2 ⟨fun p m => (go_all O a p m).resolve_left nofun, List.forall_mem_cons.2 ⟨b, fun p m => O.trans (ih (by omega) p m) b⟩⟩
variable {T : ℕ} (ask : List Ans → Pt)
noncomputable def fldsCross (g : Log) (q : Pt) : Finset Str := let q0 := if h : ∃ p y, g p = some y ∧ (q.drop 8).take 32 = lab y then h.choose else []
  {q0.drop 100 ++ (q.drop 48).take 4, (q0.drop 112).take 12 ++ (q.drop 48).take 20, (q0.drop 48).take 28 ++ (q.drop 48).take 4}
noncomputable def seenFull (j : Fin T) (ω : Run Ans T) : Finset Str := seen ask j ω ∪ univ.biUnion fun i : Fin T => if i ≤ j then fldsCross (Core.tab ask ω j) (pt ask ω i) else ∅
def CleanLinks (ω : Run Ans T) : Prop := ∀ j, lab (ω j) ∉ seenFull ask j ω ∧ lnk (ω j) ∉ seenFull ask j ω
theorem hit_le {f : Ans → Str} (u : ∀ k, (U Ans).P (f · = k) ≤ 1 / 2 ^ 256) {S : Finset Str} {n : ℕ} (h : #S ≤ n) : (U Ans).P (f · ∈ S) ≤ n * (1 / 2 ^ 256) :=
  (Law.P_mono _ fun a x => ⟨_, x, rfl⟩).trans ((Law.P_exists _ S fun k a => f a = k).trans ((sum_le_card_nsmul _ _ _ fun k _ => u k).trans
    ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (by positivity)))))
/-- e is causal and keeps block 0. -/
theorem cleanLinks_le {e : Run Ans T → Run Ans T} (loc : ∀ j ω ω', Same j ω ω' → Same j (e ω) (e ω')) (b0 : ∀ ω j, e ω j 0 = ω j 0) :
    (U (Run Ans T)).P (fun ω => ¬ CleanLinks ask (e ω)) ≤ 24 * T ^ 2 / 2 ^ 256 := by
  have few : ∀ j (ω : Run Ans T), #(seen ask j ω) ≤ T * 9 := fun j ω => (card_biUnion_le_card_mul _ _ 9 fun i _ => (card_union_le _ _).trans
    (Nat.add_le_add (b := 8) (d := 1) (by split_ifs; exacts [(card_insert_le _ _).trans (Nat.succ_le_succ (List.toFinset_card_le _)), Nat.zero_le _])
      (by split_ifs <;> simp))).trans_eq (by simp)
  have few2 : ∀ j (ω : Run Ans T), #(seenFull ask j ω) ≤ T * 9 + T * 3 := fun j ω => (card_union_le _ _).trans (Nat.add_le_add (few j ω)
    ((card_biUnion_le_card_mul _ _ 3 fun i _ => by split_ifs; exacts [card_le_three, Nat.zero_le _]).trans_eq (by simp)))
  refine (Law.P_mono _ fun ω h => ?_).trans ((union (fun j ω a => lab a ∈ seenFull ask j (e ω) ∨ lnk a ∈ seenFull ask j (e ω)) (fun j ω ω' u => ?_) fun j ω =>
    (Law.P_or _ _ _).trans (add_le_add (hit_le (fun k => (P_unif _).trans_le (lab_law k)) (few2 j _)) (hit_le lnk_law (few2 j _)))).trans_eq ?_)
  · exact (not_forall.1 h).imp fun _ x => by rwa [not_and_or, not_not, not_not, lab, lnk, b0] at x
  · replace u := loc _ _ _ u
    have s : seen ask j (e ω) = seen ask j (e ω') := congrArg univ.biUnion (funext fun i => by
      rw [u.tab]
      congr 1 <;> split_ifs with l
      exacts [by rw [(u.mono l).pt], rfl, by rw [u i l], rfl])
    have s2 : seenFull ask j (e ω) = seenFull ask j (e ω') := congrArg₂ (· ∪ ·) s (congrArg univ.biUnion (funext fun i => by
      split_ifs with l
      exacts [by rw [u.tab, (u.mono l).pt], rfl]))
    rw [s2]
  · rw [sum_const, card_fin, nsmul_eq_mul]; push_cast; ring
variable {ask} {ω : Run Ans T} (h : CleanLinks ask ω)
include h
theorem CleanLinks.one : Clean ask ω := fun j => ⟨fun m => (h j).1 (mem_union_left _ m), fun m => (h j).2 (mem_union_left _ m)⟩
theorem CleanLinks.ord : OrdCross (Core.tab ask ω T) fun p q => ∀ n, Core.tab ask ω (n + 1) q ≠ none → Core.tab ask ω n p ≠ none := by
  intro p y q q0 z a b c d n u
  obtain ⟨_, u⟩ := Option.ne_none_iff_exists'.1 u
  obtain ⟨j', -, rfl, rfl, a'⟩ := tab_src a
  obtain ⟨j, l, rfl, rfl, u'⟩ := tab_src u
  rcases lt_or_ge j' j with t | t
  · rw [tab_mono (by omega : j'.1 + 1 ≤ n) (tab_new a')]; nofun
  · have v := (tab_ne j'.2.le (h.one.ord.win 8 b (by simp) (.inl c) j' (by rw [tab_mono (Nat.succ_le_succ t) (tab_new u')]; nofun))).symm.trans b
    have x : ∃ p y, Core.tab ask ω j' p = some y ∧ ((pt ask ω j).drop 8).take 32 = lab y := ⟨_, _, v, c⟩
    obtain ⟨y', s, r⟩ := x.choose_spec
    have f : ∀ k ∈ fldsCross (Core.tab ask ω j') (pt ask ω j), k ∈ seenFull ask j' ω := fun k m => mem_union_right _ (mem_biUnion.2 ⟨j, mem_univ _, by rwa [if_pos t]⟩)
    rw [fldsCross, dif_pos x, h.one.inj j' _ _ _ _ s v (r.symm.trans c)] at f
    rcases d with d | d | d
    exacts [((h j').2 (f _ (by simp [d]))).elim, ((h j').2 (f _ (by simp [d]))).elim, ((h j').1 (f _ (by simp [d]))).elim]
end CallFormat
end ByteValidator
