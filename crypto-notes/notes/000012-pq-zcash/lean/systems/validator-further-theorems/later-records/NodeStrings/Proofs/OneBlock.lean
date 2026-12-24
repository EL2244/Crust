import NodeStrings.Proofs.StringsFollow
/-! One block. -/
set_option linter.deprecated false
namespace ByteValidator.NodeStrings
open ExecLedger LedgerBytes
variable {X : Type} {M : Mods X} {c : Cfg} {nf : Nets X} {g : Log} {bs L : List Str} {v u : CS} {ch : Chain}
theorem rep_step (T : Tidy c nf) (R : Rep c nf g bs v L ch) {b L'} (h : step M c nf g (v, L) b = some (u, L')) :
    ∃ ch' A, Rep c nf g (bs ++ [b]) u L' ch' ∧ L' = A ++ L ∧ (∀ e ∈ A, bs.length < ht e) ∧ Bal A (held L) := by
  obtain ⟨_, h1, ⟨⟩⟩ := Option.map_eq_some_iff.1 h
  replace h := h1
  clear h1
  simp only [CS.step, bind, pure, Option.bind_eq_some_iff, test_eq, exists_const, opt_ok, Option.some.injEq] at h
  simp only [VS.step, bind_ok, orE_ok, pure_ok, test_ok] at h
  obtain ⟨-, _, ⟨⟨s', k⟩, h, -, -, m', hm, _, -, -, -, rfl⟩, cnt, hu'⟩ := h
  generalize CS.n (VS.core _) = kn at cnt hu'
  obtain ⟨p0, ks, led⟩ := R.led
  obtain ⟨ok, _, p1, len, I, -⟩ := all_ok led
  cases p0.symm.trans p1
  obtain ⟨s0, i0, led⟩ := Option.bind_eq_some_iff.1 led
  have led' : ledgerV c nf.net g (bs ++ [b]) = _ := Option.bind_eq_some_iff.2 ⟨_, i0, run_snoc led h⟩
  obtain ⟨-, ch', p', -, I', -⟩ := all_ok led'
  obtain ⟨_, hl, o52, mc⟩ := more_coins h hm
  obtain ⟨m1, m2, m3, -⟩ := more_ok _ _ _ _ _ _ _ hm
  have B := @Option.bind_eq_some_iff
  obtain ⟨cs, hc, h⟩ := B.1 h; obtain ⟨⟨⟨ms, fs⟩, r0⟩, hu, h⟩ := B.1 h; obtain ⟨xs, -, h⟩ := B.1 h; obtain ⟨_, ht', h⟩ := B.1 h
  obtain ⟨names, hn, h⟩ := B.1 h; obtain ⟨zs, hz, h⟩ := B.1 h; obtain ⟨an, ha, h⟩ := B.1 h; obtain ⟨r, hr, h⟩ := B.1 h
  obtain ⟨fl, hf, h⟩ := B.1 h; obtain ⟨w, -, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h; obtain ⟨ls, -, h⟩ := B.1 h
  obtain ⟨⟨tx, mv⟩, hv, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h; obtain ⟨_, hp, ⟨⟩⟩ := B.1 h
  cases (hc ▸ hl : (moves c b _).run' cs = _).symm.trans hv
  simp only [spend, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, test_eq, exists_const] at hp ht'
  obtain ⟨P, hP, -, -, ⟨y32, -⟩, -, e', he, -, rfl⟩ := hp
  obtain ⟨rfl, fine⟩ := mines_ok I hz
  have q' := p'
  rw [parse, List.foldlM_append, ← parse, p0, Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, add_of hc hu hv ch I.len.symm] at q'
  obtain rfl := Option.some.inj q'
  rw [add_of hc hu hv ⟨_, [], [], [], []⟩ rfl]
  have ml := (mines_len hz).1; have il := I.len; have ru := T.ru (c.no (c.br v.s.len).bd); have lf := T.life
  have ft : ∀ f ∈ zs.map (·.f), f.Ok c ∧ f.t = v.s.len ∧ ∀ y ∈ f.nf, y.length = 32 := List.forall_mem_map.2 fun y m => ⟨(fine y m).1.1, il ▸ (fine y m).1.2, (fine_len (fine y m)).2⟩
  have zp : (zs.zip xs.1).map (fun z => z.1.f.vbal + (z.1.f.fee : ℤ)) = (zs.map (·.f)).map fun x => x.vbal + (x.fee : ℤ) := by
    conv_rhs => rw [← List.map_fst_zip ml, List.map_map, List.map_map]
    rfl
  have ac : acts (zs.map (·.f)) ≤ 2 ^ 14 := by rw [acts, List.map_map]; exact (Nat.le_add_left ..).trans (m3.le.trans ru.2)
  dsimp only at *
  rw [zp] at m2
  clear * - T R ok len I m1 m2 mc ha hr hn hf o52 ht' hP y32 he il ru lf p' ft ac cnt hu' led' I'
  generalize zs.map (·.f) = fs at *
  have n1 : bs.length + 1 < 2 ^ 32 := by omega
  have nm : named c ⟨v.s.len + 1, ch.mints ++ ms, ch.forms ++ fs, ch.txs ++ tx, ch.moves ++ mv⟩ = named c ch ++ (fs.flatMap (·.filed c)).map (v.s.len, ·) := by
    rw [named, List.flatMap_append, List.map_flatMap, List.flatMap_congr (l := fs) fun f m => by rw [(ft f m).2.1]]; rfl
  replace hn := file1_iff _ hn
  rw [List.map_flatMap, List.flatMap_congr fun f m => (slots_eq ok (ft f m).1).trans (by rw [(ft f m).2.1]), ← List.map_flatMap] at hn
  have f32 : ∀ y ∈ fs.flatMap (·.filed c), y.length = 32 := List.forall_mem_flatMap.2 fun f m y x => (ft f m).2.2 y (List.mem_of_mem_drop (List.mem_of_mem_take x))
  have fa : (fs.flatMap (·.filed c)).length ≤ acts fs := List.length_flatMap.trans_le (List.sum_le_sum fun _ _ => List.length_take_le ..)
  generalize hfd : fs.flatMap (·.filed c) = fd at *
  obtain ⟨nv, l, hl⟩ := R.names
  obtain ⟨w1, w2, -, w4⟩ := R.wf
  have s5 := R.s5; have := I.files.1
  rw [hl] at hf s5; rw [List.length_map] at s5
  obtain ⟨a5, b5⟩ := shut_ok (n := bs.length + 1) hf (by omega)
  obtain ⟨g1, g2⟩ := grow_wf hr w1 (w2 _ (List.mem_of_mem_head? ha))
  have mm : (ms.map (·.v)).sum ≤ ms.length * 2 ^ 51 := (List.sum_le_card_nsmul _ _ (List.forall_mem_map.2 fun x m => (ht'.1 x m).2.2.2.1.le)).trans_eq (by simp)
  have : ms.length ≤ 1024 := not_lt.1 fun x => by obtain ⟨y, m, e⟩ := List.mem_map.1 (ht'.2 ▸ List.mem_range.2 x); have := ht'.1 y m; omega
  obtain ⟨po, p0⟩ := gain_pool he
  have sm : e' ≤ (bs.length + 1 : ℕ) * 2 ^ 70 := by have := drain fun f m => (ft f m).1; have := R.num.1.2; omega
  have m := mv_ok n1 (r := ripe c nf v.s.len) (fun x y => ⟨by rw [ripe]; split <;> omega, o52 x y⟩) R.co.1.2.2 (R.co.1.1 ▸ hP)
  replace mc := mc.trans (R.co.1.2.1 ▸ m.c)
  have hh : m'.hh.length = 32 := by simp [m1, ByteValidator.hc]
  obtain ⟨d, r1, r2, r3⟩ := rest_ok (v := u) n1 (hu' ▸ ⟨I'.fr.1, g1⟩) (hu' ▸ hh) (by rw [← hu']) g2
  have s2 : ∀ e ∈ (mv.flatMap fun x => mvE (bs.length + 1) (ripe c nf v.s.len x) x).reverse, ∃ m ∈ ch.moves ++ mv, ∃ n r, e ∈ mvE n r m := fun e x =>
    (List.mem_flatMap.1 (List.mem_reverse.1 x)).imp fun _ => .imp (List.mem_append_right _) (⟨_, _, ·⟩)
  have t1 : v.s.len + 1 = bs.length + 1 := by omega
  simp only [Option.elim, evs, List.nil_append, show u.s.len = v.s.len + 1 from hu' ▸ rfl, show u.s.files = fl from hu' ▸ rfl, t1, hfd]
  generalize (List.flatMap _ mv).reverse = A2 at *
  generalize e5 : List.map _ (Option.toList _) = A5 at *
  generalize e1 : (List.map _ ms).reverse = A1
  generalize e0 : (List.map (ev 0 _) fd).reverse = A0
  have k5 : ∀ e ∈ A5, tag e = 5 ∧ ht e = bs.length + 1 ∧ e ≠ [] := e5 ▸ List.forall_mem_map.2 fun _ _ => ⟨rfl, ht_ev n1, nofun⟩
  have k1 : ∀ e ∈ A1, tag e = 1 ∧ ht e = bs.length + 1 ∧ e.length = 78 := fun e x => by
    obtain ⟨y, q, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 (e1 ▸ x)); exact ⟨rfl, ht_ev n1, by simp [ht'.1 y q]⟩
  have k0 : ∀ e ∈ A0, tag e = 0 ∧ ht e = bs.length + 1 ∧ e.length = 37 := fun e x => by
    obtain ⟨y, q, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 (e0 ▸ x)); exact ⟨rfl, ht_ev n1, by simp [f32 y q]⟩
  generalize hA : rest _ u ++ _ = A
  have S : ∀ a, sel a A = sel a (rest (bs.length + 1) u) ++ ((if 5 = a then A5 else []) ++ (sel a A2 ++ ((if 1 = a then A1 else []) ++ if 0 = a then A0 else []))) := fun a => by
    simp only [← hA, sel_app, sel_only (k5 · · |>.1), sel_only (k1 · · |>.1), sel_only (k0 · · |>.1)]
  have hd : A.foldr hold (held L) = A2.foldr hold (held L) := by
    simp only [← hA, List.foldr_append, r1]
    rw [hold_skip (A := A0) fun e x => by simp [k0 e x], hold_skip (A := A1) fun e x => by simp [k1 e x], hold_skip (A := A5) fun e x => by simp [k5 e x]]; rfl
  have S0 := S 0; have S1 := S 1; have S2 := S 2; have S3 := S 3; have S4 := S 4; have S5 := S 5; have S6 := S 6
  simp (disch := decide) only [r1, m.ok.1, Fin.reduceEq, if_true, if_false, List.append_nil, List.nil_append] at S0 S1 S2 S3 S4 S5 S6
  replace S2 : _ = sel 2 A2 := S2; replace S3 : _ = sel 3 A2 := S3
  have bal : Bal A (held L) := by rw [Bal, hd, S2, S3]; exact m.b
  have al : ∀ e ∈ A, ht e = bs.length + 1 ∧ e ≠ [] ∧ tag e < 7 ∧ (tag e < 5 → e.length < [38, 79, 93, 44, 110][(tag e).1]!) := by
    simp only [← hA, List.forall_mem_append]
    exact ⟨fun e x => ⟨by rw [r1] at x; rcases List.mem_pair.1 x with rfl | rfl <;> exact ht_ev n1, (r3 e x).2⟩, fun e x => by simp [k5 e x], fun e x => ⟨(m.s e x).1, (m.ok.2 e x).2⟩,
      fun e x => by simp [k1 e x, ← List.length_eq_zero_iff], fun e x => by simp [k0 e x, ← List.length_eq_zero_iff]⟩
  have lv : live c ch.len (c.era v.s.len) := by have := Nat.lt_div_mul_add (a := v.s.len) ok.E; simp only [live, Cfg.era, decide_eq_true_eq, add_mul]; omega
  refine ⟨_, A, ⟨⟨p', _, by rw [← hu']; exact led'⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, fun e x => (al e x).1.ge, bal⟩ <;>
    simp only [List.length_append, List.length_singleton, sel_app, held_app, hd, S0, S1, S2, S3, S4, S5, S6]
  · exact ⟨n1, hA ▸ (List.prefix_append ..).trans (List.prefix_append ..)⟩
  · exact List.forall_mem_append.2 ⟨fun e x => (al e x).imp_left le_of_eq, fun e x => (R.all e x).imp_left Nat.le_succ_of_le⟩
  · rw [R.s0, nm]; simp [sel, ← e0, t1, Function.comp_def]
  · rw [List.map_append, List.reverse_append, R.s1, ← e1, List.map_congr_left (l := ms) fun y x => by rw [← t1, ← (ht'.1 y x).1]]; rfl
  · exact List.forall_mem_append.2 ⟨fun e x => s2 e (List.mem_filter.1 x).1, fun e x => (R.s2 e x).imp fun _ => .imp_left (List.mem_append_left _)⟩
  · exact ⟨hu' ▸ ⟨m.p, mc, m.nd⟩, R.co.2.1.app bal, by simp [m.t, R.co.2.2, made]⟩
  · obtain ⟨j, lf⟩ := Nat.exists_eq_add_one.2 lf
    simp [← hu', sel, ht_ev n1, g2, R.s4.1, List.range_succ (n := _ + 1), lf, ← R.s4.2, List.take_take]
  · obtain ⟨a, x, y⟩ := Option.bind_eq_some_iff.1 s5.1
    refine ⟨by rw [x, Option.bind_some, List.foldrM_append, y, ← hu']; exact a5, ?_⟩
    simp only [← hu', sz_app, acts, List.map_append, List.sum_append, hl, apply_ite List.length, List.length_append, List.length_map, List.length_reverse, List.length_nil] at *
    change 2 ^ 14 * (0 + _ + _) + _ ≤ _
    split_ifs at b5 ⊢ <;> omega
  · exact ⟨by simp [sel, ht_ev n1, List.range_succ (n := _ + 1), ← R.s6.1], List.forall_mem_append.2 ⟨List.forall_mem_singleton.2 r2, R.s6.2⟩⟩
  · subst hu'
    refine ⟨fun y => ?_, by dsimp only; split; exacts [⟨[], rfl⟩, ⟨fd.reverse ++ l, by rw [hl, List.map_append]⟩]⟩
    rw [prune_iff fun y x => ((hn y).1 x).elim (fun x => il ▸ ((nv y).1 x).1) fun x => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 x; exact il ▸ lv, hn, nv, nm]
    refine and_congr_right fun x => ?_
    rw [and_iff_right (show live c ch.len y.1 from decide_eq_true (by have := of_decide_eq_true x; omega))]
    simp [or_and_right, exists_or, eq_comm]
  · exact hu' ▸ ⟨g1, List.forall_mem_cons.2 ⟨g2, fun a x => w2 a (List.mem_of_mem_take x)⟩, hh, by simp only [acts, List.map_append, List.sum_append] at *; omega⟩
  · subst hu'
    exact ⟨⟨p0, sm⟩, by have := R.num.2.1; dsimp only; omega, by dsimp only; omega⟩
end ByteValidator.NodeStrings
