import FeeChannel.MemoBuild
import FeeChannel.PressCredits
/-! The parser inverts the printer; Check, which runs no parser, implies FeePay.chk; a byte instance. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 400
namespace LedgerRules.ChainCircuits.PS
open List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Y : PS W}
variable (o Y) in
/-- words are the numbers below 2^256 -/
structure Wd : Prop extends Law o Y where
  num : ∀ w, o.num (Y.un w) = w
  lt : ∀ w, Y.un w < 2 ^ 256
variable (L : Wd o Y)
include L
theorem nW_wN (l : List W) (r) : nW o l.length (Y.wN l r) = l ∧ Y.wN l r / 2 ^ (256 * l.length) = r := by
  induction l with
  | nil => simp [nW, wN]
  | cons a l ih =>
    have := L.lt a
    have e1 : (Y.un a + 2 ^ 256 * Y.wN l r) % 2 ^ 256 = Y.un a := by omega
    have e2 : (Y.un a + 2 ^ 256 * Y.wN l r) / 2 ^ 256 = Y.wN l r := by omega
    rw [show Y.wN (a :: l) r = Y.un a + 2 ^ 256 * Y.wN l r from rfl, length_cons, nW, e1, e2, ih.1, L.num, Nat.mul_succ, Nat.add_comm (256 * _), Nat.pow_add,
      ← Nat.div_div_eq_div_mul, e2, ih.2]
    exact ⟨rfl, rfl⟩
theorem wN_nW (k n) (h : n < 2 ^ (256 * k)) : Y.wN (nW o k n) 0 = n ∧ (nW o k n).length = k := by
  induction k generalizing n with
  | zero => exact ⟨by simp at h; simp [nW, wN, h], rfl⟩
  | succ k ih =>
    obtain ⟨a, b⟩ := ih (n / 2 ^ 256) (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_succ, Nat.add_comm, Nat.pow_add] at h))
    refine ⟨?_, congrArg (· + 1) b⟩
    show Y.un (o.num (n % 2 ^ 256 : Nat)) + 2 ^ 256 * Y.wN _ 0 = n
    rw [a, L.un _ (Nat.mod_lt _ (by decide)), Nat.mod_add_div]
theorem nE_eN (t) (l : List (Fat W)) (h : ∀ e ∈ l, e.tau < 2 ^ 64 ∧ e.j < 2 ^ 128 ∧ e.p < 2 ^ 16 ∧ e.p' < 2 ^ 16 ∧ e.bx.1 < 2 ^ 80 ∧ e.ov.length = 2 ∧
    e.bx.2.length = t ∧ e.y.length = Y.len) : Y.nE o t l.length (l.foldr Y.eN 0) = l ∧ l.foldr Y.eN 0 < 2 ^ (l.length * (8 * (166 + 32 * (t + Y.len)))) := by
  induction l with
  | nil => simp [nE]
  | cons e l ih =>
    obtain ⟨i1, i2⟩ := ih fun x m => h x (.tail _ m)
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h e (.head _)
    obtain ⟨a, b⟩ := nW_wN L (e.om :: e.u :: (e.ov ++ (e.bx.2 ++ e.y))) (l.foldr Y.eN 0)
    rw [show length _ = 4 + t + Y.len by simp [h6, h7, h8]; omega] at a b
    rw [foldr_cons, length_cons, nE]
    have e0 : Y.eN e (l.foldr Y.eN 0) / 2 ^ 304 = Y.wN (e.om :: e.u :: (e.ov ++ (e.bx.2 ++ e.y))) (l.foldr Y.eN 0) := by unfold eN; omega
    refine ⟨?_, ?_⟩
    · rw [e0, a, b, i1]
      have d : (e.om :: e.u :: (e.ov ++ (e.bx.2 ++ e.y))).drop 4 = e.bx.2 ++ e.y := drop_left' h6
      rw [d, take_left' h7, drop_left' h7, show drop 2 _ = e.ov ++ _ from rfl, take_left' h6]
      congr 1
      show _ = (⟨e.tau, e.j, e.p, e.p', e.om, e.u, e.ov, (e.bx.1, e.bx.2), e.y⟩ : Fat W)
      unfold eN; congr 1 <;> first | omega | (congr 1; omega)
    · rw [← e0, Nat.div_div_eq_div_mul, ← Nat.pow_add] at b
      rw [Nat.succ_mul, Nat.pow_add, show 8 * (166 + 32 * (t + Y.len)) = 304 + 256 * (4 + t + Y.len) by omega, ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), b]
      rwa [show 8 * (166 + 32 * (t + Y.len)) = 304 + 256 * (4 + t + Y.len) by omega] at i2
omit L in
theorem tw_tc {t} (h : tc t < 4) : tw (tc t) = t := by
  have : t ∈ [0, 1, 4, 16] := idxOf_lt_length_iff.1 h
  simp only [mem_cons, not_mem_nil, or_false] at this
  obtain rfl | rfl | rfl | rfl := this <;> rfl
/-- CODEC: a memo of fixed widths is filed and read as written -/
theorem parse_putF {h : Hd W} {m} (f : Y.fitsF h.n.toNat m = true) (e : h.memo = Y.putF o m) : Y.parseF o h = some m := by
  simp only [fitsF, Bool.and_eq_true, decide_eq_true_eq, all_eq_true, beq_iff_eq, and_assoc] at f
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := f
  obtain ⟨a, b⟩ := nE_eN L _ _ f8
  obtain ⟨c, d⟩ := wN_nW L (Y.tail (fw m) m.fat.length) _ (Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) (by
    rw [tail, Nat.mul_left_comm]; omega)))
  have := L.ver
  rw [parseF, e, putF]; dsimp only
  rw [L.un _ (by omega)]
  generalize hn : Y.ver + 2 ^ 8 * (tc m.bx.2.length + 4 * tc (fw m)) + 2 ^ 16 * m.fat.length + 2 ^ 32 * m.p + 2 ^ 48 * m.bx.1 + 2 ^ 128 * m.rc = n
  rw [show n / 2 ^ 8 % 4 = tc m.bx.2.length by omega, show n / 2 ^ 10 % 4 = tc (fw m) by omega, show n / 2 ^ 16 % 2 ^ 16 = m.fat.length by omega,
    show n % 2 ^ 8 = Y.ver by omega, show n / 2 ^ 32 % 2 ^ 16 = m.p by omega, show n / 2 ^ 48 % 2 ^ 80 = m.bx.1 by omega, show n / 2 ^ 128 = m.rc by omega,
    tw_tc f4, tw_tc f5, take_left' rfl, drop_left' rfl, c, a, ite_eq_left rfl, ite_eq_left ⟨f6, by rw [length_append, d]⟩]
omit L in
theorem wd_bytes {o : Ops W4} (e : o.num = numW) {K q} : Wd o (pfB o K q).toPS :=
  have l := law_bytes e (g := 1) (t := 0) (K := K) (by decide)
  ⟨⟨l.1, l.2, l.3, show 7 < 128 by decide⟩, fun w => by
    show o.num (W4.toNat w) = w
    rw [e, show numW (W4.toNat w : Nat) = .ofNat (W4.toNat w) from congrArg W4.ofNat (by have := w.toNat_lt; omega)]; exact W4.ofNat_toNat w, fun w => w.toNat_lt⟩
end LedgerRules.ChainCircuits.PS
namespace LedgerRules.ChainCircuits.FeePay
open List PS
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {X : FeePay W}
theorem mapM_fst {α β : Type} {f : α → Option (α × β)} (k : ∀ x y, f x = some y → y.1 = x) : ∀ {l : List α} {m : List (α × β)}, l.mapM f = some m → l = m.map (·.1) ∧ ∀ y ∈ m, f y.1 = some y
  | [], _, h => by cases h; exact ⟨rfl, nofun⟩
  | a :: l, _, h => by
    simp only [mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, u, m, v, rfl⟩ := h
    obtain ⟨e, w⟩ := mapM_fst k v
    exact ⟨by rw [map_cons, k _ _ u, ← e], forall_mem_cons.2 ⟨k _ _ u ▸ u, w⟩⟩
theorem mem_idx {α β} (f : α × Nat → β) {y} : ∀ {l : List α} (k), y ∈ l → ∃ r, (f (y, r), r) ∈ ((l.zipIdx k).map f).zipIdx k
  | _ :: _, k, .head _ => ⟨k, .head _⟩
  | _ :: _, k, .tail _ m => let ⟨r, u⟩ := mem_idx f (k + 1) m; ⟨r, .tail _ u⟩
theorem order_perm {k l} : X.order o k l ~ l.filterMap fun y => y.2.2.getLeft?.map (y, ·) := (filter_append_perm ..).trans (srt_perm ..)
theorem one_of {α} {l : List α} {a b} (h : l.length ≤ 1) (x : a ∈ l) (y : b ∈ l) : a = b := by
  match l, h with
  | [c], _ => rw [mem_singleton.1 x, mem_singleton.1 y]
/-- Check, which recomputes the memo and runs no parser, implies the check of the theorems. -/
theorem runs_strict (on : ∀ c, P.off c = false) (L : Wd o X.toPS) (hp : X.prs = X.parseF o) (ys) : Runs o P X ys (X.chkS o P ys) := fun au vr q r h => by
  simp only [chkS, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, Option.pure_def, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, all_eq_true] at h
  obtain ⟨n, en, c, ec, ls, el, _, ⟨⟨⟨⟨⟨⟨pl, w1, w2⟩, ft⟩, em⟩, hw⟩, ld⟩, fe⟩, rfl⟩ := h
  generalize hm : X.want o P au vr q n.v c (X.gs o au vr ls) = m at ft em
  have pm : X.prs q.hd = some m := hp ▸ parse_putF L ft em
  have mi : (X.mine o vr q.hd m).1 = n.v ∧ (X.mine o vr q.hd m).2.1 = c.1.v ∧ (X.mine o vr q.hd m).2.2.1 = c.2 := by
    simp only [← hm, mine, want, hide_hide, ← UInt64.toNat_inj, UInt64.toNat_ofNat']; omega
  obtain ⟨eo, lk⟩ := mapM_fst (fun x y e => by
    split at e; cases e; rfl; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e; rfl) el
  have mg {x y} (u : (x, some y) ∈ ls) : (X.go o au vr y x.1.psi, x.2, y.how) ∈ X.gs o au vr ls := mem_filterMap.2 ⟨_, u, rfl⟩
  have ent {e r} (u : (e, r) ∈ m.fat.zipIdx 1) : (e, N o q.hd (e.nix r)) ∈ X.ents o q.hd := mem_flatMap.2 ⟨m, Option.mem_toList.2 pm, mem_map.2 ⟨_, u, rfl⟩⟩
  have ln : ∀ l ∈ ls, X.line o P ys au vr q m l.1 = some (l.2.map (X.go o au vr · l.1.1.psi)) := fun ⟨x, y⟩ u => by
    have e := lk _ u
    simp only [line, mi.2.1, mi.2.2, on, Bool.false_or]
    split at e
    · next t => cases e; exact ite_eq_left t
    · next t =>
      obtain ⟨y, fy, ⟨⟩⟩ := Option.map_eq_some_iff.1 e
      refine (ite_eq_right t).trans (Option.map_eq_some_iff.2 ⟨y, Option.filter_eq_some_iff.2 ⟨fy, ?_⟩, rfl⟩)
      have a := hw _ (mg u); have b := mg u
      generalize y.how = v at a b
      cases v with
      | inl v =>
        obtain ⟨r, k⟩ := mem_idx (fun z : ((GoF W × Nat × (AdF W ⊕ Ev W)) × AdF W) × Nat => X.fatE o (X.ovk o vr) (N o q.hd z.2) z.1.2 z.1.1.1 z.1.1.2.1) 1
          ((order_perm (o := o) (X := X) (k := X.ck o vr)).symm.subset (mem_filterMap.2 ⟨_, b, rfl⟩))
        simp only [how, Bool.and_eq_true] at a
        simp only [entry, cks_cons on, cks_nil, a, Bool.and_self, true_and, and_true, any_eq_true, beq_iff_eq]
        exact ⟨_, ent (by rw [← hm]; simp only [want, zipIdx_append]; exact mem_append_left _ k), rfl⟩
      | inr v =>
        obtain ⟨z, fz⟩ := Option.isSome_iff_exists.1 (find?_isSome (p := fun y : GoF W × Nat × (AdF W ⊕ Ev W) => y.2.2.isRight).2 ⟨_, b, rfl⟩)
        cases one_of ld (mem_filter.2 ⟨mem_of_find?_eq_some fz, by simp [find?_some fz]⟩) (mem_filter.2 ⟨b, rfl⟩)
        simp only [how, Bool.and_eq_true] at a
        simp only [entry, cks, on, all_cons, all_nil, Bool.false_or, Bool.and_true, a, ← hm, want, fz, Option.map_some, Option.getD_some, beq_self_eq_true, Bool.and_self,
          Bool.false_eq_true, ite_false]
  have zp : (q.outsAt P).zip (ls.map fun l => l.2.map (X.go o au vr · l.1.1.psi)) = ls.map fun l => (l.1, l.2.map (X.go o au vr · l.1.1.psi)) := by
    rw [eo, zip_map']
  have mm : (q.outsAt P).mapM (X.line o P ys au vr q m) = some (ls.map fun l => l.2.map (X.go o au vr · l.1.1.psi)) :=
    mapM_zip.2 ⟨by simp [eo], by rw [zp]; exact forall_mem_map.2 ln⟩
  simp only [chk, pm, mm, en, zp, mi.1, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, gd, pl, cks_cons on, cks_nil, Option.pure_def, Option.some.injEq,
    Option.all_some, Bool.true_and, and_true, any_map, map_map, Option.toList_some, map_cons, map_nil, exists_const]
  refine ⟨⟨any_eq_true.2 ?_, ?_⟩, ?_⟩
  · cases fx : (X.gs o au vr ls).find? (·.1.x != 0) with
    | none =>
      obtain ⟨⟨_, y⟩, u, rfl⟩ := mem_map.1 (eo ▸ mem_of_find?_eq_some ec)
      cases (ite_eq_left (Bool.and_eq_true_iff.2 ⟨beq_self_eq_true _, (find?_some ec :)⟩)).symm.trans (lk _ u)
      rw [fx] at fe; exact ⟨_, u, fe⟩
    | some z =>
      obtain ⟨⟨x, y⟩, u, e⟩ := mem_filterMap.1 (mem_of_find?_eq_some fx)
      obtain ⟨y, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
      rw [fx] at fe; exact ⟨_, u, by simpa [fee, cks, on] using fe⟩
  · by_cases z : q.hd.coin = 0
    · simp [z]
    · refine Bool.or_eq_true_iff.2 (.inr (any_eq_true.2 ⟨_, ent (by
        rw [← hm]; simp only [want, zipIdx_append, z, ite_false]; exact mem_append_right _ (.head _)), ?_⟩))
      simp [Nat.add_comm, Fat.nix]
  · congr 4; funext ⟨x, y⟩; cases y <;> rfl
end LedgerRules.ChainCircuits.FeePay
#print axioms LedgerRules.ChainCircuits.PS.parse_putF
#print axioms LedgerRules.ChainCircuits.PS.wd_bytes
