import NodeStrings.Code.NodeStrings
import Validator.ValidatorProofs.LedgerBytes
/-! Cutting and trimming strings. -/
set_option linter.deprecated false
namespace ByteValidator.NodeStrings
open ExecLedger
variable {c : Cfg} {a : Byte} {n m : ℕ} {d e : Str} {A B L M : List Str} {α : Type}
@[simp] theorem tag_ev : tag (ev a n d) = a := rfl
@[simp] theorem dat_ev : dat (ev a n d) = d := List.drop_left' (le_len 4 n)
@[simp] theorem len_ev : (ev a n d).length = d.length + 5 := by simp [ev]; omega
theorem ht_ev (h : n < 2 ^ 32) : ht (ev a n d) = n := by
  rw [ht, sub, ev, List.drop_succ_cons, List.drop_zero, List.take_left' (le_len 4 n), val_le]; exact Nat.mod_eq_of_lt h
theorem keep_mono (h : n ≤ m) : keep c m e → keep c n e := by
  simp only [keep, live]; split_ifs <;> simp only [decide_eq_true_eq]
  exacts [by omega, by omega, by omega, .imp_right (.imp_right h.trans)]
theorem held_sub : ∀ {L}, ∀ e ∈ held L, e ∈ L ∧ tag e = 2
  | x :: L, e, h => by
    rw [held, List.foldr_cons, hold] at h
    have k := fun h => (held_sub (L := L) e h).imp_left (List.mem_cons_of_mem x)
    split_ifs at h with u
    exacts [(List.mem_cons.1 h).elim (fun y => by subst y; exact ⟨.head _, u⟩) k, k (List.mem_filter.1 h).1, k h]
theorem keep_tag (h : keep c n e) : tag e ≠ 2 ∧ tag e ≠ 3 := by
  constructor <;> intro u <;> simp [keep, u] at h
theorem hold_skip : ∀ {A : List Str}, (∀ e ∈ A, tag e ≠ 2 ∧ tag e ≠ 3) → A.foldr hold M = M
  | [], _ => rfl
  | x :: _, h => by rw [List.foldr_cons, hold, if_neg (h x (.head _)).1, if_neg (h x (.head _)).2]; exact hold_skip fun e u => h e (.tail _ u)
theorem held_self : ∀ {M}, (∀ e ∈ M, tag e = 2) → held M = M
  | [], _ => rfl
  | x :: _, h => by rw [held, List.foldr_cons, hold, if_pos (h x (.head _))]; exact congrArg _ (held_self fun e u => h e (.tail _ u))
theorem held_app : held (A ++ B) = A.foldr hold (held B) := List.foldr_append
theorem held_base : held (A ++ base c n B) = held (A ++ B) := by
  rw [held_app, held_app, base, held_app, hold_skip (A := B.filter _) fun e u => keep_tag (List.mem_filter.1 u).2, held_self fun e u => (held_sub e u).2]
theorem keep_base (h : n ≤ m) : (A ++ base c n B).filter (keep c m) = (A ++ B).filter (keep c m) := by
  simp only [base, List.filter_append, List.filter_filter]
  rw [List.filter_eq_nil_iff (l := held B) |>.2 fun e u v => (keep_tag v).1 (held_sub e u).2, List.append_nil,
    List.filter_congr (l := B) fun e _ => Bool.and_eq_left_iff_imp.2 (keep_mono h)]
theorem base_sub : ∀ e ∈ base c n B, e ∈ B := fun e h => (List.mem_append.1 h).elim (List.mem_filter.1 · |>.1) (held_sub e · |>.1)
theorem low (h : ∀ e ∈ B, ht e ≤ n) : upto n (A ++ B) = upto n A ++ B ∧ (A ++ B).filter (n < ht ·) = A.filter (n < ht ·) := by
  simp only [upto, List.filter_append]
  rw [List.filter_eq_self (l := B) |>.2 (by simpa using h), List.filter_eq_nil_iff (l := B) |>.2 (by simpa using h), List.append_nil]; exact ⟨rfl, rfl⟩
theorem high (h : ∀ e ∈ A, n < ht e) : upto n A = [] ∧ A.filter (n < ht ·) = A :=
  ⟨List.filter_eq_nil_iff.2 (by simpa using h), List.filter_eq_self.2 (by simpa using h)⟩
theorem trim_base (h : n ≤ m) (l : ∀ e ∈ B, ht e ≤ n) : trim c m (A ++ base c n B) = trim c m (A ++ B) := by
  have u := low (A := A) fun e x => (l e x).trans h
  have v := low (A := A) fun e x => (l e (base_sub (c := c) (n := n) e x)).trans h
  rw [trim, trim, u.1, u.2, v.1, v.2, base, held_base, keep_base h]; rfl
theorem trim_at (h : ∀ e ∈ A, n < ht e) (l : ∀ e ∈ B, ht e ≤ n) : trim c n (A ++ B) = A ++ base c n B := by
  rw [trim, (low l).1, (low l).2, (high h).1, (high h).2]; rfl
/-! Coins -/
theorem map_cut (f : Str → α) (i) : ∀ M, mapOf f (M.filter (cid · ≠ i)) = (mapOf f M).erase i
  | [] => by simp [mapOf]
  | x :: M => by
    have := map_cut f i M
    rw [mapOf] at *
    rw [List.filter_cons]
    split <;> simp only [List.foldr_cons, this] <;> ext j <;> simp only [Std.ExtHashMap.getElem?_erase, Std.ExtHashMap.getElem?_insert, mapOf, List.foldr_cons] <;> grind
theorem map_mem (f : Str → α) (i) : ∀ {M}, i ∈ mapOf f M → ∃ e ∈ M, cid e = i
  | [], h => by simp [mapOf] at h
  | x :: M, h => (Std.ExtHashMap.mem_insert.1 h).elim (⟨x, .head _, eq_of_beq ·⟩) fun h => (map_mem f i h).imp fun _ => .imp_left (.tail _)
theorem map_has (f : Str → α) {i} : ∀ {M : List Str}, i ∈ M.map cid → (mapOf f M).contains i
  | _ :: _, h => Std.ExtHashMap.contains_insert.trans (Bool.or_eq_true_iff.2 ((List.mem_cons.1 h).imp (beq_iff_eq.2 ·.symm) (map_has f)))
/-- A move on the coin map. -/
def mvM (r : ℕ × Move → ℕ) (M : Std.ExtHashMap Str (ℕ × ℕ × Str)) (m : ℕ × Move) :=
  ((m.2.coins m.1).zip m.2.out).foldl (fun M z => M.insert z.1.1 (z.1.2, r m, z.2.drop 20)) (m.2.ids.foldl .erase M)
theorem coin_wf {y} {u : Move} : ∀ z ∈ u.coins y, z.1.length = 38 ∧ z.2 < 256 ^ 8 := List.forall_mem_map.2 fun x _ =>
  ⟨by simp, (val_lt _).trans_le (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))⟩
theorem coin_d {i w : Str} {v r} (h : i.length = 38 ∧ v < 256 ^ 8) (l : r < 256 ^ 9) : let d := i ++ (le 8 v ++ (le 9 r ++ w)); d.take 38 = i ∧ coinD d = (v, r, w) := by
  refine ⟨List.take_left' h.1, ?_⟩
  simp only [coinD, worthOf, sub]
  rw [show 55 = 38 + (8 + 9) from rfl, show 46 = 38 + 8 from rfl]
  simp only [← List.drop_drop, List.drop_left' h.1, List.drop_left' (le_len ..), List.take_left' (le_len ..), val_le, Nat.mod_eq_of_lt h.2, Nat.mod_eq_of_lt l]
theorem hold3 : hold (ev 3 n d) M = M.filter (cid · ≠ d) := by rw [hold, if_neg (by simp), if_pos tag_ev, dat_ev]
theorem cut_one {i v} : ∀ {M}, (M.map cid).Nodup → (pur M).1[i]? = some v → (pur (M.filter (cid · ≠ i))).2 + v = (pur M).2 ∧ (i :: (M.filter (cid · ≠ i)).map cid).Perm (M.map cid)
  | [], _, h => by simp [pur, mapOf] at h
  | x :: M, k, h => by
    rw [List.map_cons, List.nodup_cons] at k
    replace h := Std.ExtHashMap.getElem?_insert.symm.trans h
    split_ifs at h with u
    · cases h; cases eq_of_beq u
      rw [List.filter_cons_of_neg (by simp), (List.filter_eq_self (l := M)).2 fun y m => decide_eq_true (p := _ ≠ _) fun e => k.1 (List.mem_map.2 ⟨y, m, e⟩)]
      exact ⟨Nat.add_comm .., .rfl⟩
    · rw [List.filter_cons_of_pos (by simpa using u)]
      exact (cut_one k.2 h).imp (fun z => (Nat.add_assoc ..).trans (congrArg _ z)) fun z => (List.Perm.swap ..).trans (z.cons _)
def sz (L : List Str) : ℕ := (L.map (·.length + 1)).sum
@[simp] theorem sz_app : sz (A ++ B) = sz A + sz B := by simp [sz]
theorem sz_le (h : ∀ e ∈ A, e.length < n) : sz A ≤ n * A.length := (List.sum_le_card_nsmul _ n (by simpa [Nat.succ_le_iff] using h)).trans_eq (by simp [mul_comm])
@[simp] theorem sel_app : sel a (A ++ B) = sel a A ++ sel a B := List.filter_append ..
theorem sel_no (h : ∀ e ∈ A, tag e ≠ a) : sel a A = [] := List.filter_eq_nil_iff.2 (by simpa using h)
theorem sel_only {b} (h : ∀ e ∈ A, tag e = b) (a) : sel a A = if b = a then A else [] := by
  split; exacts [List.filter_eq_self.2 fun e m => decide_eq_true ((h e m).trans ‹_›), sel_no fun e m => h e m ▸ ‹_›]
theorem keep_hi (E : 0 < c.E) (l : 0 < c.life) (h : n < ht e) (t : tag e < 7 ∧ tag e ≠ 2 ∧ tag e ≠ 3) : keep c n e := by
  have := Nat.lt_div_mul_add (a := born e) E
  have : born e = ht e - 1 := rfl
  simp only [keep, live, Cfg.era]; split_ifs <;> simp only [decide_eq_true_eq, add_mul, Fin.ext_iff, Fin.lt_def, ne_eq, Fin.coe_ofNat_eq_mod] at * <;> omega
/-- Strings of a kind other than coins, as a node holds them. -/
theorem sel_base (E : 0 < c.E) (l : 0 < c.life) (h : ∀ e ∈ A, n < ht e) (t : a < 7 ∧ a ≠ 2 ∧ a ≠ 3) : sel a (A ++ base c n B) = (sel a (A ++ B)).filter (keep c n) := by
  rw [base, sel_app, sel_app, sel_app, sel_no (A := held B) fun e m x => t.2.1 (x.symm.trans (held_sub e m).2), List.append_nil, List.filter_append, sel, sel, sel, List.filter_comm,
    List.filter_eq_self (p := keep c n) (l := A.filter (tag · = a)) |>.2 fun e m => have := List.mem_filter.1 m; keep_hi E l (h e this.1) (of_decide_eq_true this.2 ▸ t)]
theorem down {k} : ∀ {n} {A : List Str}, A.map ht = (List.range n).reverse → A.filter (m < ht · + k) = A.take (n + k - (m + 1))
  | 0, [], _ => by simp
  | n + 1, x :: A, h => by
    rw [List.range_succ, List.reverse_concat, List.map_cons, List.cons.injEq] at h
    rw [List.filter_cons, down h.2, h.1]
    split <;> rename_i u <;> simp only [decide_eq_true_eq] at u
    exacts [by rw [show n + 1 + k - (m + 1) = n + k - (m + 1) + 1 by omega]; rfl, by rw [show n + 1 + k - (m + 1) = 0 by omega, show n + k - (m + 1) = 0 by omega]; rfl]
  | n + 1, [], h => by simp at h
/-- Held after A, and taken in A: held before, and made in A. -/
def Bal (A M : List Str) : Prop := ((A.foldr hold M).map cid ++ (sel 3 A).map cid).Perm (M.map cid ++ (sel 2 A).map cid)
theorem Bal.app (a : Bal A M) (b : Bal B (A.foldr hold M)) : Bal (B ++ A) M := by
  simp only [Bal, List.perm_iff_count, List.foldr_append, sel_app, List.map_append, List.count_append] at *
  exact fun x => by have := a x; have := b x; omega
/-- The strings A, written at n over M, move both maps; the ids i are taken, o made. -/
structure Mv (n) (A M : List Str) (P : Purse) (C) (i o : List Str) : Prop where
  p : P = pur (A.foldr hold M)
  c : C = mapOf coinD (A.foldr hold M)
  nd : ((A.foldr hold M).map cid).Nodup
  b : Bal A M
  t : (sel 3 A).map cid = i.reverse ∧ (sel 2 A).map cid = o.reverse
  s : ∀ e ∈ A, ht e = n ∧ (tag e = 2 ∧ e.length < 93 ∨ tag e = 3 ∧ e.length < 44)
theorem Mv.app {P P' C C' i i' o o'} (a : Mv n A M P C i o) (b : Mv n B (A.foldr hold M) P' C' i' o') : Mv n (B ++ A) M P' C' (i ++ i') (o ++ o') :=
  ⟨List.foldr_append ▸ b.p, List.foldr_append ▸ b.c, List.foldr_append ▸ b.nd, a.b.app b.b, by simp [a.t, b.t], List.forall_mem_append.2 ⟨b.s, a.s⟩⟩
theorem Mv.all {β : Type} {f : Purse → β → Option Purse} {φ} {E i o : β → List Str} : ∀ (l : List β) {M P}, (∀ b ∈ l, ∀ {M P}, (M.map cid).Nodup → f (pur M) b = some P →
    Mv n (E b).reverse M P (φ (mapOf coinD M) b) (i b) (o b)) → (M.map cid).Nodup → l.foldlM f (pur M) = some P →
    Mv n (l.flatMap E).reverse M P (l.foldl φ (mapOf coinD M)) (l.flatMap i) (l.flatMap o)
  | [], _, _, _, k, e => by cases e; exact ⟨rfl, rfl, k, .rfl, ⟨rfl, rfl⟩, nofun⟩
  | b :: l, _, _, h, k, e => by
    obtain ⟨_, u, e⟩ := Option.bind_eq_some_iff.1 (List.foldlM_cons.symm.trans e)
    have a := h b (.head _) k u
    rw [List.flatMap_cons, List.reverse_append, List.foldl_cons, a.c]
    exact a.app (Mv.all l (fun x m => h x (.tail _ m)) a.nd (a.p ▸ e))
theorem mv_ok (hn : n < 2 ^ 32) {r : ℕ × Move → ℕ} {l : List (ℕ × Move)} {P} (h : ∀ m ∈ l, r m < 256 ^ 9 ∧ ∀ x ∈ m.2.out, x.length ≤ 52) (k : (M.map cid).Nodup)
    (e : l.foldlM move1 (pur M) = some P) : Mv n (l.flatMap fun m => mvE n (r m) m).reverse M P (l.foldl (mvM r) (mapOf coinD M)) (l.flatMap (·.2.ids)) (made l) := by
  refine Mv.all l (fun m w M P k e => ?_) k e
  obtain ⟨_, u, e⟩ := Option.bind_eq_some_iff.1 e
  have z : (m.2.coins m.1).length = m.2.out.length := by simp [Move.coins]
  have a := Mv.all (n := n) (φ := .erase) (E := ([ev 3 n ·])) (i := ([·])) (o := fun _ => []) _ (fun i _ M _ k e => by
    obtain ⟨v, y, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨x, -, rfl⟩ := map_mem _ _ (Std.ExtHashMap.mem_iff_isSome_getElem?.2 (Option.isSome_of_eq_some y))
    have q := cut_one k y; have : (cid x).length ≤ 38 := List.length_take_le ..
    have t : cid (ev 3 n (cid x)) = cid x := by rw [cid, dat_ev, List.take_of_length_le this]
    have s : [ev 3 n (cid x)].reverse.foldr hold M = _ := hold3
    exact ⟨s ▸ Prod.ext (map_cut ..).symm (Nat.sub_eq_of_eq_add q.1.symm), s ▸ (map_cut ..).symm, s ▸ k.sublist (List.filter_sublist.map _),
      by simpa [Bal, sel, hold3, t] using (List.perm_append_singleton ..).trans q.2, by simp [sel, t], by simp [ht_ev hn]; omega⟩) k u
  rw [a.p, ← List.map_fst_zip z.le, List.foldlM_map] at e
  have b := Mv.all (n := n) (φ := fun M z => M.insert z.1.1 (z.1.2, r m, z.2.drop 20)) (E := fun z => [ev 2 n (z.1.1 ++ (le 8 z.1.2 ++ (le 9 (r m) ++ z.2.drop 20)))])
    (i := fun _ => []) (o := ([·.1.1])) _ (fun y x M _ k e => by
    obtain ⟨f, ⟨⟩⟩ := Option.ite_none_left_eq_some.1 e
    have q := coin_wf _ (List.of_mem_zip x).1; have := (h m w).2 _ (List.of_mem_zip x).2
    obtain ⟨d1, d2⟩ := coin_d (w := y.2.drop 20) q (h m w).1
    have d3 : worthOf _ = y.1.2 := congrArg Prod.fst d2
    refine ⟨?_, ?_, ?_, ?_, ?_, by simp [ht_ev hn]; omega⟩ <;> simp [Bal, sel, hold, pur, mapOf, cid, d1, d2, d3, Nat.add_comm, List.perm_append_singleton _ _ |>.symm, -List.mem_map]
    exact ⟨mt (map_has _) f, k⟩) a.nd e
  rw [← a.c] at b
  simp only [← List.map_eq_flatMap, List.flatMap_eq_nil_iff.2 fun _ _ => rfl] at a b
  simpa [mvE, mvM, ← List.map_map (g := Prod.fst) (f := Prod.fst), ← Function.comp_def Prod.fst Prod.fst, List.map_fst_zip z.le] using a.app b
end ByteValidator.NodeStrings
