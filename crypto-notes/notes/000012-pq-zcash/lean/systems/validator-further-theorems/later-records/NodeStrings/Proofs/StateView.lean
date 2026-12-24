import NodeStrings.Proofs.StringsFollow
import Validator.FirmFiles
/-! The strings give V's state back, and are few. -/
set_option linter.deprecated false
namespace ByteValidator.NodeStrings
open ExecLedger LedgerBytes
variable {X : Type} {M : Mods X} {c : Cfg} {nf : Nets X} {g : Log} {bs L : List Str} {v u : CS} {ch : Chain}
theorem sel_keep {a n} (p : Str → Bool) (h : ∀ e, tag e = a → keep c n e = p e) : (sel a L).filter (keep c n) = (sel a L).filter p :=
  List.filter_congr fun e m => h e (of_decide_eq_true (List.mem_filter.1 m).2)
theorem born_ev {a t d} (h : t + 1 < 2 ^ 32) : born (ev a (t + 1) d) = t := by rw [born, ht_ev h]; rfl
theorem named_cut (p : ℕ → Bool) : (named c ch).filter (p ·.1) = (ch.forms.filter (p ·.t)).flatMap fun x => (x.filed c).map (x.t, ·) := by
  rw [named]
  induction ch.forms with
  | nil => rfl
  | cons f _ i => cases e : p f.t <;> simp [e, i, List.filter_map, Function.comp_def]
theorem Rep.inv (R : Rep c nf g bs v L ch) : c.Ok ∧ ch.len = bs.length ∧ ∃ ys, Inv c g v.s ch ys := by
  obtain ⟨p, _, l⟩ := R.led
  obtain ⟨ok, _, q, n, I, -⟩ := all_ok l
  cases p.symm.trans q; exact ⟨ok, n, _, I⟩
/-- Names and mints kept at m. -/
theorem Rep.kept (R : Rep c nf g bs v L ch) (m) : let z := fun l : List (ℕ × Str) => (l.map fun z => ev 0 (z.1 + 1) z.2).reverse
    (∀ y ∈ named c ch, y.1 + 1 < 2 ^ 32) ∧ (sel 0 L).filter (keep c m) = z ((named c ch).filter fun y => live c m (c.era y.1)) ∧
    ((sel 1 L).filter (keep c m)).reverse.map mintD = ch.mints.filter (m ≤ ·.t + c.delay) := by
  obtain ⟨-, n, _, I⟩ := R.inv
  have := R.hd.1
  have a : ∀ y ∈ named c ch, y.1 + 1 < 2 ^ 32 := List.forall_mem_flatMap.2 fun f x => List.forall_mem_map.2 fun _ _ => by
    have := I.valid.each f x; dsimp only; omega
  have b : ∀ y ∈ ch.mints, mintD (ev 1 (y.t + 1) (le 2 y.i ++ (le 7 y.v ++ y.ow))) = y := fun y x => by
    have := I.valid.mints y x
    simp only [mintD, born_ev (t := y.t) (by omega), dat_ev, sub, show 9 = 2 + 7 from rfl, ← List.drop_drop, List.drop_left' (le_len ..), List.take_left' (le_len ..), val_le,
      Nat.mod_eq_of_lt (show y.i < 256 ^ 2 by omega), Nat.mod_eq_of_lt (show y.v < 256 ^ 7 by omega)]
  refine ⟨a, by rw [R.s0, List.filter_reverse, List.filter_map, List.filter_congr fun y x => by rw [Function.comp, keep, if_pos tag_ev, born_ev (a y x)]], ?_⟩
  rw [sel_keep ((fun y : Mint => decide (m ≤ y.t + c.delay)) ∘ mintD) fun e x => by rw [keep, if_neg (x ▸ by decide), if_pos x]; rfl, ← List.filter_reverse, ← List.filter_map, R.s1, List.reverse_reverse, List.map_map,
    List.map_congr_left (f := _ ∘ _) b, List.map_id']
theorem view_ok (T : Tidy c nf) (R : Rep c nf g bs v L ch) : view c g bs.length (L.filter (keep c bs.length)) (held L) = some v := by
  obtain ⟨ok, n, _, I⟩ := R.inv
  obtain ⟨k1, k2, k3⟩ := R.kept bs.length
  obtain ⟨n32, Z, hd⟩ := R.hd
  obtain ⟨nv, l, hl⟩ := R.names
  obtain ⟨sm, po, cn⟩ := R.num
  have lf := T.life
  have S : ∀ a, sel a (L.filter (keep c bs.length)) = (sel a L).filter (keep c bs.length) := fun a => List.filter_comm ..
  have d6 : dat (sel 6 (L.filter (keep c bs.length))).head! = ((nums v).map (le 32)).flatten ++ (v.s.fr.flatten ++ v.m.hh) := by
    simp [← hd, rest, sel, keep, ht_ev n32]
  have l32 : ∀ y ∈ (nums v).map (le 32), y.length = 32 := List.forall_mem_map.2 fun x _ => le_len 32 x
  have a1 := flat_len l32; have a2 := flat_len R.wf.1; have c1 := chunks_flat (v.s.fr.flatten ++ v.m.hh) _ l32; have c2 := chunks_flat v.m.hh _ R.wf.1
  rw [List.length_map, nums_len] at a1 c1; rw [I.fr.1] at a2 c2
  have nu : ((nums v).map (le 32)).map val = nums v := by
    rw [List.map_map, List.map_congr_left (f := val ∘ le 32) (g := id) fun x m => (val_le ..).trans (Nat.mod_eq_of_lt ?_), List.map_id]
    simp only [nums, List.mem_cons, List.not_mem_nil, or_false] at m
    omega
  have cu := I.cur
  rw [hl, ← List.map_reverse, ← List.flatMap_def, List.flatMap_singleton'] at cu
  simp only [view, d6, c1, nu, show 1728 = 32 * 4 + 64 * 25 from rfl, show 128 = 32 * 4 from rfl, ← List.drop_drop,
    List.drop_left' a1, List.drop_left' a2, c2]
  rw [S, S, S, S, k2, k3, sel_keep (a := 5) (fun _ => true) fun e x => by simp [keep, x], List.filter_true, sel_keep (a := 4) (bs.length < ht · + c.life) fun e x => by simp [keep, x],
    down R.s4.2, Nat.add_sub_cancel_left, ← R.s4.1, R.s5.1, ← R.co.1.1, ← R.co.1.2.1, ← n, ← I.ms, Option.map_some]
  obtain ⟨⟨_, _, N, _, _, _, _, _, _⟩, ⟨_, _, _⟩, _, _, _⟩ := v
  simp only [nums, List.getElem!_cons_zero, List.getElem!_cons_succ, Int.toNat_of_nonneg sm.1] at *
  congr
  · exact I.len.symm
  · refine Std.ExtHashSet.ext_mem fun z => ?_
    have : ∀ A : List Str, z ∈ A.foldr (fun e S => S.insert (c.era (born e), some (dat e))) (∅ : NSet) ↔ ∃ e ∈ A, z = (c.era (born e), some (dat e)) := fun A => by
      induction A with | nil => simp | cons _ _ i => rw [List.foldr_cons, Std.ExtHashSet.mem_insert, i, beq_iff_eq, List.exists_mem_cons_iff, eq_comm]
    simp only [this, nv, List.mem_reverse, List.mem_map, exists_exists_and_eq_and, List.mem_filter, dat_ev]
    exact ⟨fun ⟨y, ⟨a, b⟩, e⟩ => by rw [born_ev (k1 y a)] at e; exact ⟨e ▸ b, y, a, e⟩, fun ⟨b, y, a, e⟩ => ⟨y, ⟨a, by rwa [e] at b⟩, by rwa [born_ev (k1 y a)]⟩⟩
  · rw [hl, ← List.reverse_reverse l, cu, List.filter_reverse, List.filter_map, List.filter_filter, List.filter_congr (q := (c.era ·.1 = c.era ch.len)) fun y x => by
      have := Nat.lt_div_mul_add (a := ch.len) ok.E
      rw [Function.comp, born_ev (k1 y x), Bool.and_eq_left_iff_imp, decide_eq_true_eq]; intro e; simp only [e, live, decide_eq_true_eq, add_mul]; unfold Cfg.era; omega]
    simp only [named_cut (c.era · = c.era ch.len), List.map_reverse, List.map_map, List.map_flatMap, Function.comp_def, dat_ev, Chain.file]
  · exact po.symm
theorem sz_split : ∀ {A : List Str}, (∀ e ∈ A, tag e < 7) → sz A = (([0, 1, 2, 3, 4, 5, 6] : List Byte).map (sz <| sel · A)).sum
  | [], _ => rfl
  | x :: A, h => by
    have := sz_split fun e m => h e (.tail _ m)
    have t : tag x = 0 ∨ tag x = 1 ∨ tag x = 2 ∨ tag x = 3 ∨ tag x = 4 ∨ tag x = 5 ∨ tag x = 6 := by
      have := h x (.head _); simp only [Fin.ext_iff, Fin.lt_def, Fin.coe_ofNat_eq_mod] at this ⊢; omega
    rcases t with t | t | t | t | t | t | t <;> simp [sz, sel, t] at this ⊢ <;> omega
theorem kept_of (h : HasI) (δ) : Kept theNode δ := fun g m s e => by
  by_cases z : m = []
  · subst z; cases e; exact ⟨rfl, _, rfl, _, congrArg (parse _) List.take_nil, Nat.zero_le _⟩
  obtain ⟨-, T, ⟨t1, t2, t3⟩, v, v0, A, B, ch, c0, R, R0, hi, bal, rfl⟩ := h δ g m s e z
  refine ⟨(val_le ..).trans (Nat.mod_eq_of_lt R.hd.1), ch, R.led.1, c0, R0.led.1, ?_⟩
  generalize ghost m = y at *
  obtain ⟨ok, n, _, I⟩ := R.inv
  have n0 := R0.inv.2.1
  rw [List.length_take_of_le t1] at n0
  generalize hlo : y.top - δ = lo at *
  obtain ⟨-, k0, k1⟩ := R.kept lo
  have sb : ∀ e ∈ A ++ base y.c lo B, e ∈ A ++ B := fun e x => List.mem_append.2 ((List.mem_append.1 x).imp_right (base_sub e))
  have le : ∀ a < 5, sz (sel a (A ++ base y.c lo B)) ≤ [38, 79, 93, 44, 110][a.1]! * (sel a (A ++ base y.c lo B)).length := fun a l => sz_le fun e x => by
    obtain ⟨p, u⟩ := List.mem_filter.1 x; cases of_decide_eq_true u; exact (R.all e (sb e p)).2.2.2 l
  have S := fun a => sel_base (a := a) (B := B) ok.E T.life hi
  have b0 := le 0 (by decide); have b1 := le 1 (by decide); have b2 := le 2 (by decide); have b3 := le 3 (by decide); have b4 := le 4 (by decide)
  have b5 : sz (sel 5 (A ++ base y.c lo B)) ≤ _ := S 5 (by decide) ▸ (List.filter_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _
  have b6 : sz (sel 6 (A ++ base y.c lo B)) ≤ 1766 * (δ + 1) := (sz_le fun e u => by
    have := R.s6.2 e (List.mem_filter.1 (S 6 (by decide) ▸ u)).1; omega).trans (Nat.mul_le_mul_left _ (by
      rw [S 6 (by decide), sel_keep (lo < ht · + 1) fun e x => by simp [keep, x], down R.s6.1]; exact (List.length_take_le ..).trans (by omega)))
  have l4 : (sel 4 (A ++ base y.c lo B)).length ≤ δ + y.c.life := by
    rw [S 4 (by decide), sel_keep (lo < ht · + y.c.life) fun e x => by simp [keep, x], down R.s4.2]; exact (List.length_take_le ..).trans (by omega)
  have l1 := congrArg List.length k1
  have l0 : (sel 0 (A ++ base y.c lo B)).length ≤ acts (ch.forms.filter fun x => c0.len + 1 < (y.c.era x.t + 1) * y.c.E + y.c.lag + y.c.life) := by
    rw [S 0 (by decide), k0, List.length_reverse, List.length_map, n0, named_cut (live y.c _ <| y.c.era ·), List.length_flatMap]
    exact List.sum_le_sum fun _ _ => (List.length_map _).trans_le (List.length_take_le ..)
  have c2 : ∀ a, a = 2 ∨ a = 3 → sel a (A ++ base y.c lo B) = sel a A ++ if 2 = a then held B else [] := fun a x => by
    rw [sel_app, base, sel_app, sel_only (held_sub · · |>.2), sel_no (A := B.filter _) fun e u => x.elim (· ▸ (keep_tag (List.mem_filter.1 u).2).1) (· ▸ (keep_tag (List.mem_filter.1 u).2).2)]; rfl
  have d1 := bal.length_eq; have d2 := R0.co.2.1.length_eq; have d3 := congrArg List.length R0.co.2.2.1; have d4 := congrArg List.length R.co.2.2.2
  have d5 : (made ch.moves).length = (ch.moves.flatMap (·.2.out)).length := by simp [made, Move.coins]
  have := R.s5.2; have := I.files.1; have w := sz_split fun e x => (R.all e (sb e x)).2.2.1
  nth_rw 2 [c2 2 (.inl rfl)] at b2; nth_rw 2 [c2 3 (.inr rfl)] at b3
  rw [List.length_map, List.length_reverse, ← S 1 (by decide)] at l1
  conv_rhs at l1 => rw [← n0]
  change (4 + 1) + ((4 + 1) + sz _) ≤ 40 * acts _ + _ + _ + _ + _ + acts _ / _ + _
  simp only [List.length_append, List.length_map, List.length_reverse, sel_app (B := B), held, List.length_nil, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_mul,
    if_true, Fin.reduceEq, if_false] at *
  change _ ≤ 38 * _ at b0; change _ ≤ 79 * _ at b1; change _ ≤ 93 * _ at b2; change _ ≤ 44 * _ at b3; change _ ≤ 110 * _ at b4; change _ ≤ sz _ at b5
  omega
end ByteValidator.NodeStrings
