import NodeStrings.Proofs.RecordPlaces
import Validator.FirmFiles
/-! What a later stage finds. -/
set_option linter.deprecated false
namespace ByteValidator.NodeStrings
open ExecLedger LedgerBytes
variable {c : Cfg} {n : ℕ} {a : Byte} {A B L : List Str}
open Classical in
theorem dated {Z : List (ℕ × Str)} (p : ℕ → Prop) (e : sel a L = (Z.map fun z => ev a (z.1 + 1) z.2).reverse) (l : ∀ x ∈ sel a L, x.length < 79)
    (t : ∀ z ∈ Z, z.1 + 1 < 2 ^ 32) (k : ∀ x, tag x = a → p (born x) → keep c n x) :
    ((((sel a L).filter (keep c n)).map fun e => (e.drop 1).take 77).filter fun e => p (val (e.take 4) - 1)).Perm
      ((Z.filter (p ·.1)).map fun z => le 4 (z.1 + 1) ++ z.2) := by
  rw [List.filter_map, List.filter_filter, List.filter_congr (q := fun x => p (born x)) fun x m => by
    have : ((x.drop 1).take 77).take 4 = sub x 1 4 := List.take_take
    rw [Function.comp, this]
    exact Bool.and_eq_left_iff_imp.2 fun y => k x (of_decide_eq_true (List.mem_filter.1 m).2) (of_decide_eq_true y)]
  rw [e] at l ⊢
  rw [List.filter_reverse, List.map_reverse, List.filter_map, List.map_map, List.filter_congr (q := (p ·.1)) fun z m => by
    rw [Function.comp, born, ht_ev (t z m), Nat.add_sub_cancel]]
  refine (List.reverse_perm _).trans (.of_eq (List.map_congr_left fun z m => List.take_of_length_le ?_))
  have := l _ (List.mem_reverse.2 (List.mem_map_of_mem (List.mem_filter.1 m).1))
  rw [List.length_drop]; dsimp only; omega
theorem sel_coin : sel 2 (A ++ base c n B) = sel 2 A ++ held B ∧ sel 3 (A ++ base c n B) = sel 3 A := by
  have k : ∀ e ∈ B.filter (keep c n), _ := fun e u => keep_tag (List.mem_filter.1 u).2
  simp [base, sel_no fun e u => (k e u).1, sel_no fun e u => (k e u).2, sel_only fun e u => (held_sub (L := B) e u).2]
theorem hand (has : HasI) (δ) : Hand theNode δ := by
  intro g m s hs ne
  replace hs := has δ g m s hs ne
  generalize ghost m = y at *
  obtain ⟨c, fl, bs, top⟩ := y
  obtain ⟨-, T, ⟨lo, -⟩, w, _, A, B, ch, _, R, -, hi, bal, rfl⟩ := hs
  dsimp -zeta only at *
  generalize top - δ = o at *
  refine fun _ p => ?_
  intro l k u v
  cases R.led.1.symm.trans p
  obtain ⟨_, led⟩ := R.led.2
  obtain ⟨ok, _, q, ln, I, -⟩ := all_ok led
  cases q.symm.trans p
  replace ln : l = bs.length := ln
  have n32 := R.hd.1
  have U : ∀ a i j, u a i j = (sel a (A ++ base c o B)).map fun e => (e.drop i).take j := fun a i j => congrArg _ (List.filter_congr fun e x => by
    have := (R.all e ((List.mem_append.1 x).elim (List.mem_append_left _) fun y => List.mem_append_right _ (base_sub e y))).2.1
    cases e; exact absurd rfl this; simp [tag])
  have S := fun a => sel_base (a := a) (B := B) ok.E T.life hi
  have len := fun a e (x : e ∈ sel a (A ++ B)) => of_decide_eq_true (List.mem_filter.1 x).2 ▸ (R.all e (List.mem_filter.1 x).1).2.2.2
  have f := I.fr.1
  have six : ∀ i j, (u 6 (5 + i) j).head? = some (((((nums w).map (le 32)).flatten ++ (w.s.fr.flatten ++ w.m.hh)).drop i).take j) := fun i j => by
    obtain ⟨_, x⟩ := R.hd.2
    rw [U, S 6 (by decide), ← x, rest, List.cons_append, sel, List.filter_cons_of_pos (by simp), List.filter_cons_of_pos (by simp [keep, ht_ev n32, lo]), List.map_cons,
      ← List.drop_drop, ← dat, dat_ev]; rfl
  have nl : (nums w).length = 4 := rfl
  have w32 : ∀ y ∈ (nums w).map (le 32), y.length = 32 := List.forall_mem_map.2 fun x _ => le_len 32 x
  have num : ∀ i < 4, (u 6 (5 + 32 * i) 32).head? = le 32 ((nums w).getD i 0) := fun i x => by
    rw [six, flat_at _ _ _ w32 (by simpa [nl]), List.getD_eq_getElem _ _ (by simpa [nl]), List.getElem_map, List.getD_eq_getElem]
  have fz : ∀ {w} {l : List Str}, (∀ x ∈ l, x.length = w) → l.flatten.length = w * l.length := fun h => by rw [List.length_flatten, List.map_congr_left h]; simp [mul_comm]
  have dn := fun r => List.drop_left' (l₂ := r) ((fz w32).trans (by rw [List.length_map, nl]))
  obtain ⟨r1, r2⟩ := recs_of led p R.s5.1
  have s5 : sel 5 (A ++ base c o B) = sel 5 (A ++ B) := (S 5 (by decide)).trans (List.filter_eq_self.2 fun e x => by simp [keep, of_decide_eq_true (List.mem_filter.1 x).2])
  refine ⟨?_, ?_, fun t j => ⟨fun x y => ?_, fun x => ?_⟩, ⟨by rw [U, s5, List.length_map, r1], fun e x => ?_⟩, ?_, ?_, (num 0 (by decide)).trans ?_⟩
  · simp only [v, U, S 0 (by decide)]
    exact dated (n := o) (fun t => l + 1 < (c.era t + 1) * c.E + c.lag + c.life) R.s0 (fun e x => (len 0 e x (by decide)).trans (by decide)) (List.forall_mem_flatMap.2 fun y x => List.forall_mem_map.2 fun _ _ => by
      have := I.valid.each y x; dsimp only; omega) fun x y z => by simp only [keep, y, live, if_true, decide_eq_true_eq]; omega
  · simp only [v, U, S 1 (by decide)]
    exact dated (c := c) (n := o) (Z := ch.mints.map fun x => (x.t, le 2 x.i ++ le 7 x.v ++ x.ow)) (l ≤ · + c.delay) (by simpa only [List.map_map, Function.comp_def, List.append_assoc] using R.s1) (fun e x => len 1 e x (by decide)) (List.forall_mem_map.2 fun y x => by
      have := I.valid.mints y x; dsimp only; omega) fun x y z => by simp [keep, y]; omega
  · have z := congrArg List.length R.s4.2
    simp only [List.length_map, List.length_reverse, List.length_range] at z
    have e := congrArg (·[j]?) R.s4.1
    rw [List.getElem?_map, List.getElem?_take_of_lt x, List.getElem?_eq_getElem (l := sel ..) (by omega)] at e
    rw [U, S 4 (by decide), List.filter_congr (q := (o < ht · + c.life)) fun e x => by simp [keep, of_decide_eq_true (List.mem_filter.1 x).2], down R.s4.2,
      List.getElem?_map, List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega), ← I.anc _ _ e (by omega)]
    exact congrArg some ((congrArg _ (List.drop_drop (i := 40) (j := 5)).symm).trans (List.take_of_length_le (R.wf.2.1 _ (List.mem_of_getElem? e)).1.le))
  · have : j < 25 := (Nat.pow_lt_pow_iff_right (by decide)).1 ((Nat.ge_two_pow_of_testBit x).trans_lt t)
    rw [show 133 + 64 * j = 5 + (32 * 4 + 64 * j) by omega, six, ← List.drop_drop, dn, flat_at _ _ _ R.wf.1 (f ▸ this), edge_at j (I.fr.2 t.le) (f ▸ this) x]
  · refine .trans ?_ (rec_eq e)
    rw [U, s5, ← List.map_reverse, ← r2 e (Finset.mem_range.1 x), ← List.getD_map (f := fun e : Str => (e.drop 53).take _)]; simp
  · have x := R.co.2
    rw [U, U, sel_coin.1, sel_coin.2]
    rw [Bal, x.2.1, x.2.2, ← held, held_app] at x
    show (((sel 2 A ++ held B).map cid).diff ((sel 3 A).map cid)).Perm ((made ch.moves).diff _)
    simp only [Bal, List.perm_iff_count, List.count_diff, List.map_append, List.count_append, List.count_reverse, List.map_nil, List.count_nil] at *
    exact fun i => by have := bal i; have := x.1 i; omega
  · rw [U, sel_coin.1]
    refine List.forall_mem_map.2 fun e x => ?_
    replace x : e ∈ sel 2 (A ++ B) := sel_app ▸ (List.mem_append.1 x).elim (List.mem_append_left _) fun y =>
      List.mem_append_right _ (List.mem_filter.2 ((held_sub e y).imp_right decide_eq_true))
    obtain ⟨z, y, _, r, d⟩ := R.s2 e x
    have b : e.length < 93 := len 2 e x (by decide)
    obtain ⟨j, i, rfl⟩ | ⟨j, i, rfl⟩ := (List.mem_append.1 d).imp List.mem_map.1 List.mem_map.1
    · cases (List.mem_filter.1 x).2
    have := (coin_wf _ (List.of_mem_zip i).1).1
    refine ⟨z, y, j, i, ?_⟩
    rw [List.take_of_length_le (i := 87) (by rw [List.length_drop]; omega), ← dat, dat_ev, ← List.append_assoc, List.take_left' (by simp [this]), ← List.append_assoc, List.drop_left' (by simp [this])]
  · rw [Chain.pool, List.filter_eq_self.2 fun y x => decide_eq_true (Nat.add_lt_add_right (I.low y x) _), ← I.purse.2]; rfl
end ByteValidator.NodeStrings
#print axioms ByteValidator.NodeStrings.hand
