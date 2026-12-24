import Hiding.Proofs.OweSealed
import Hiding.Proofs.ListSitesBound
/-! ByteValidator.owe_ok, ByteValidator.owe_back. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
open LaxLedger
attribute [local irreducible] Files.testHonest Nets.ok Raws.check H hc
open Sq in
theorem owe_mono {b c f r g h bs x} (l : Log.Le g h) : oweU b c f r g bs = some x → oweU b c f r h bs = some x := Tr.mono (f := (oweU b c f r · bs))
  (bind (check' c f) fun _ => bind (Sq.after' ..) fun _ => bind (const _) fun _ => bind' (lax' ..) fun _ => bind' (ite (bind (step' ..) fun _ => (more' ..).1) (const _)) fun _ => const _) l
theorem owe_in {full c} {f : Raws} {r g bs b x} (e : oweU full c f r g (bs ++ [b]) = some x) : ∃ D v, f.check c g = some D ∧ after theM c f.load g r bs = some v ∧ v.owe full c f.load r g b = some x := by
  simpa only [oweU, List.dropLast_concat, List.getLast?_concat, Option.bind_some, Option.bind_eq_some_iff, ← exists_and_left] using e
theorem room_of {c net g b k sl} {v : LS} (h : v.lax c net g b = some k) (z : ∀ x ∈ k.cols.set 10 [], x.length < 2 ^ 28) (n : sl.length = (ixOf k.cols).length) (u : ∀ s ∈ sl, List.length s ≤ 172000) :
    Room b k sl := by
  obtain ⟨-, ⟨n1, n2, -⟩, -, n3, n4⟩ := lax_facts h
  exact ⟨⟨n.trans n1, z, by have := at_le k.cols 1; rw [at'] at this; omega, n3⟩, by omega, u⟩
theorem owe_ok : OweOk := fun full c f r g bs ty xs e => by
  have B := @Option.bind_eq_some_iff.{0, 0}
  obtain ⟨bs, b, rfl⟩ := bs.eq_nil_or_concat'.resolve_left (by rintro rfl; simp [oweU] at e)
  obtain ⟨D, v, ck, av, e⟩ := owe_in e
  obtain ⟨k, hk, e⟩ := B.1 e; obtain ⟨m, hm, e⟩ := B.1 e
  obtain ⟨_, t1, e⟩ := B.1 e; obtain ⟨_, t2, e⟩ := B.1 e; obtain ⟨_, t3, e⟩ := B.1 e; obtain ⟨_, t4, e⟩ := B.1 e; obtain ⟨_, t5, ⟨⟩⟩ := B.1 e
  rw [test_ok] at t1 t2 t3 t4 t5
  obtain ⟨ok, -, -, ch, _, pa, I, -⟩ := after_lax av
  obtain ⟨⟨cb, kb, mi⟩, ⟨n1, n2, n3⟩, -⟩ := lax_facts hk
  have st := fun y m => And.intro (mines_st mi y m).1 ((ExecLedger.mines_ok I mi).2 y m).2.2.2
  rw [← I.len, ← kb] at st
  obtain ⟨z, e1⟩ : ∃ z, (f.b0 :: f.bs)[k.br]? = some z := ⟨_, List.getElem?_eq_getElem (Nat.lt_succ_of_le (t3.1.trans_eq (List.length_map _)))⟩
  have c1 := (check_ok ck e1).1.1.2.1
  simp only [List.map_cons, List.cons.injEq] at c1
  simp only [listsZ, wrapZ, List.getLast?_concat, List.dropLast_concat, Option.bind_some, cb, Option.getD_some, Option.toList_some, List.map_singleton]
  refine ⟨_, kit_eq e1 ▸ List.mem_map_of_mem (f := (·.files)) (List.mem_of_getElem? e1), ⟨ok, t5, rfl, kit_eq e1 ▸ c1.2.2.2.2.1, kit_eq e1 ▸ (lib_eq _).1.trans (hm_eq ck e1)⟩,
    fun x w => ?_, ⟨by omega, fun o => List.eq_nil_of_length_eq_zero (n1.trans (congrArg _ (n3 (List.eq_nil_iff_forall_not_mem.2 fun y m => (st y m).1.1.2
      (List.flatMap_eq_nil_iff.1 o y m))))), fun l w => ?_⟩, fun h its sl zs le h4 n u20 hs => ?_⟩
  · obtain ⟨y, m, u⟩ := List.mem_flatMap.1 w
    have := (st y m).2 x u
    exact ⟨⟨congrArg _ this.2.1.2, (t3.2.2 x w).1⟩, this.1, this.2.1.1, (t3.2.2 x w).2, ((st y m).1.2 x u).1.2⟩
  · obtain ⟨a, d, e⟩ := t4.1 _ (List.mem_map_of_mem w)
    exact ⟨⟨List.length_map _ ▸ a, by simpa only [LaxLedger.get_map (f := Stmt.kind) rfl, List.getElem!_toArray] using t4.2 _ (List.mem_map_of_mem w)⟩, _, ⟨d, fun r m => of_decide_eq_true (List.all_eq_true.1 e _ (List.mem_map_of_mem (List.mem_eraseDups.1 m)))⟩, fun j o =>
      ⟨List.mem_range.1 (t3.2.1 ▸ List.mem_mergeSort.2 (List.mem_flatten.2 ⟨l, w, o⟩)), List.mem_eraseDups.2 (List.mem_map.2 ⟨j, o, by rw [LaxLedger.get_map (f := Stmt.recs) rfl, List.getElem!_toArray]⟩)⟩⟩
  replace ck := (Sq.check' c f).mono le ck; replace av := (Sq.after' ..).mono le av; replace hk := (Sq.lax' ..).mono le hk
  have R := room_of hk (fun x m => (List.mem_or_eq_of_mem_set m).elim (t2.1 x) (· ▸ by decide)) n u20
  obtain ⟨-, l1, l2, l3⟩ := lax_swap hk R
  obtain ⟨os, u, ap, h1, h2, rfl, h3⟩ := items_back (fun y m => (st y m).imp_right fun a x w => (a x w).imp_right (·.1.2)) (by
    rw [Nets.ok, Bool.and_eq_true, decide_eq_true_eq] at ok; omega) h4
  have p : proofs theM c (f.load.kit k.br) h (SealReads.re k sl) = .ok (⟨zs.map (·.1), u.map (·.1), ap.map (·.tag k.br)⟩, zs.map (·.2)) := by
    simp only [proofs, re_log cb R n, bind_ok, orE_ok, pure_ok, test_ok]
    exact ⟨_, h1, _, h2, (), by rw [flat_zip n, List.size_toArray, ← (mapO h4).length_eq]; exact t3.2.1, _, hs, _, h3, rfl⟩
  have br : (zs.map (·.1) ++ v.R.seals).length ≤ 2 ^ 33 ∧ (u.map (·.1) ++ v.R.octets).length ≤ 2 ^ 41 ∧ (ap.map (·.tag k.br) ++ v.R.apps).length ≤ 2 ^ 44 := by
    have := adds_eq p
    rw [show (SealReads.re k sl).adds = k.adds by rw [Blk.adds, ixOf, re_log cb R n, List.map_fst_zip n.ge]; rfl] at this
    simpa only [List.length_append, ← this] using t1
  refine ⟨by simp only [parse, List.foldlM_append, List.foldlM_cons] at pa ⊢; simp only [pa, bind, Option.bind_some, l2 ch I.len.symm],
    Report.wider D ⟨zs.map (·.1) ++ v.R.seals, u.map (·.1) ++ v.R.octets, ap.map (·.tag k.br) ++ v.R.apps⟩, B.2 ⟨D, ck, Option.map_eq_some_iff.2 ⟨_, ?_, rfl⟩⟩,
    fun t => B.2 ⟨D, ck, Option.map_eq_some_iff.2 ⟨_, ?_, rfl⟩⟩⟩
  · simp only [laxN, List.dropLast_concat, av, List.getLast?_concat, Option.bind_some, Option.elim, to_ok, VS.lax, bind_ok, orE_ok, pure_ok, test_ok]
    exact ⟨_, l1, _, p, (), br, rfl⟩
  · rw [if_pos t] at hm
    obtain ⟨⟨s', k'⟩, q1, q2⟩ := B.1 ((Sq.bind (Sq.step' ..) fun _ => (Sq.more' ..).1).mono le hm)
    cases (step_lax q1).symm.trans hk
    obtain ⟨m', q3⟩ := (more_swap cb R (n ▸ t2.2 t)).1 _ (to_ok.1 q2)
    refine Option.map_eq_some_iff.2 ⟨⟨s', m', _, zs.map (·.2)⟩, ?_, rfl⟩
    simp only [after_snoc, av, Option.bind_some, to_ok, VS.step, bind_ok, orE_ok, pure_ok, test_ok]
    exact ⟨_, l3 _ q1, (), t3.1, _, q3, _, p, (), br, rfl⟩
theorem owe_len {full c f r g bs ty xs} (e : oweU full c f r g bs = some (ty, xs)) : xs.length ≤ 2 ^ 21 := by
  have B := @Option.bind_eq_some_iff.{0, 0}
  obtain ⟨bs, b, rfl⟩ := bs.eq_nil_or_concat'.resolve_left (by rintro rfl; simp [oweU] at e)
  obtain ⟨D, v, -, -, e⟩ := owe_in e
  obtain ⟨k, hk, e⟩ := B.1 e; obtain ⟨_, -, e⟩ := B.1 e; obtain ⟨_, -, e⟩ := B.1 e; obtain ⟨_, -, e⟩ := B.1 e; obtain ⟨_, t3, e⟩ := B.1 e; obtain ⟨_, t4, e⟩ := B.1 e; obtain ⟨_, -, ⟨⟩⟩ := B.1 e
  have a := congrArg List.length (test_ok.1 t3).2.1
  have d := List.sum_le_card_nsmul _ 8192 (List.forall_mem_map.2 fun l m => List.length_map _ ▸ ((test_ok.1 t4).1 _ (List.mem_map_of_mem m)).1 : ∀ x ∈ (ixOf k.cols).map List.length, _)
  have := (lax_facts hk).2.1
  rw [List.length_mergeSort, List.length_flatten, List.length_range] at a
  rw [List.length_map, smul_eq_mul] at d; omega
theorem dups {α : Type} [BEq α] [LawfulBEq α] : ∀ n (l : List α), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => .nil
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons]
    exact List.nodup_cons.2 ⟨by simp, dups n _ ((List.length_filter_le _ _).trans (Nat.le_of_succ_le_succ h))⟩
theorem sum_set (s : List Str) (i) (y : Str) (l : i < s.length) : ((s.set i y).map List.length).sum + (at' s i).length = (s.map List.length).sum + y.length := by
  have := List.sum_take_add_sum_drop (s.map List.length) i
  rw [List.drop_eq_getElem_cons (by simpa), List.sum_cons, List.getElem_map] at this
  rw [List.map_set, List.sum_set, if_pos (by simpa), at', List.getD_eq_getElem _ _ l]; omega
theorem owe_back {full c} {f : Raws} {r g g' bs z u e} (cb : cols z = some u) (rm : roomU c f r (c.br bs.length).bd = some e) : let n := val (u[9]!.take 1); let l := u[10]!.length
    (if full then theU.run c f else laxU c f) r g (bs ++ [z]) ≠ none → theU.run c f r g' bs ≠ none → (∀ p, p[0]! < 4 → g' p = g p) →
    z.length + 48 + n * 172004 ≤ e + l → ∃ ty, ∃ xs : List (Stmt × ℕ × ℕ), ∀ s : Wd u[8]!.length, ∃ z', z'.take 164 = z.take 164 ∧ cols z' = (u.set 8 s).set 10 (zero n) ∧
      z'.length + l ≤ z.length + n + 48 ∧ oweU full c f r g' (bs ++ [z']) = some (ty, xs.map fun (x, i, j) => {x with stub := (s.1.drop i).take 420, as := (s.1.drop j).take 180}) := by
  have B := @Option.bind_eq_some_iff.{0, 0}
  simp only [show ∀ j : ℕ, u[j]! = at' u j from fun j => List.getElem!_eq_getElem?_getD.trans List.getD_eq_getElem?_getD.symm]
  intro e0 e' A sz
  obtain ⟨R, e1⟩ := Option.ne_none_iff_exists'.1 e0; obtain ⟨_, e'⟩ := Option.ne_none_iff_exists'.1 e'
  obtain ⟨D, _, ck, e', -⟩ := run_in e'
  obtain ⟨v', av', -⟩ := Option.map_eq_some_iff.1 e'
  obtain ⟨_, -, e2⟩ := B.1 (show laxU c f r g _ = some R by cases full; exacts [e1, run_laxU e1])
  simp only [Option.map_eq_some_iff, laxN, List.dropLast_concat, List.getLast?_concat, Option.elim, B, to_ok, VS.lax, bind_ok, orE_ok, pure_ok, test_ok] at e2
  obtain ⟨_, ⟨v, av, k, hk, p, hp, -, br, -⟩, -⟩ := e2
  obtain ⟨⟨t1, t2⟩, t3⟩ := twin A bs av av'
  have ad := adds_eq hp
  simp only [proofs, bind_ok, orE_ok, pure_ok, test_ok] at hp
  obtain ⟨os, h1, w, h2, -, h6, zs, hs, -⟩ := hp
  obtain ⟨⟨c0, kb, mi⟩, ⟨n1, ⟨n3, n9⟩, -⟩, n4, -, n5⟩ := lax_facts hk
  cases cb.symm.trans c0
  obtain ⟨-, -, -, ch, _, pa, I, -⟩ := after_lax av
  rw [roomU, show bs.length = v.s.len from (I.len.trans ((parse_len pa).trans (Nat.zero_add _))).symm, ← kb] at rm
  obtain ⟨⟨⟨f1, f2, f3⟩, f5⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 rm
  have n12 : k.cols.length = 12 := let ⟨_, a, e⟩ := Option.map_eq_some_iff.1 cb; e ▸ many_len a
  have s10 := sum_set k.cols 10 [] (by omega)
  rw [n9, ← n1] at sz ⊢
  have R := room_of (sl := .replicate (ixOf k.cols).length []) hk (fun x m => by
    have := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f := List.length) m); simp only [List.length_nil] at s10; omega) (by simp) (by simp)
  have bl : body (.replicate (ixOf k.cols).length []) = zero (ixOf k.cols).length := by rw [body, List.flatMap_replicate]; exact List.flatten_replicate_singleton
  generalize List.replicate (ixOf k.cols).length [] = sl at R bl
  have n := R.1.1.trans n1.symm
  obtain ⟨-, s1, -, s3⟩ := lax_swap hk R
  obtain ⟨L, q⟩ := lax_stub s1
  have it := mapO (items_eq (fun y m => (mines_st mi y m).1) h1 h2)
  have it' : List.Forall₂ (fun (x : Stmt) (i : Item) => x.K = ((f.load.kit k.br).at x.step).tb.K ∧ x.recs = i.st.recs ∧ x.kind = i.st.kind) _ _ := it.imp fun x i h => by
    obtain ⟨_, -, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h
    obtain ⟨a, h⟩ := Option.ite_none_right_eq_some.1 h
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨a.2.2, rfl, rfl⟩
  rw [List.size_toArray, ← it.length_eq, List.flatMap_def] at h6
  refine ⟨(f.load.kit k.br).aty, L.flatMap (off (at' k.cols 8).length), fun S => ?_⟩
  have S2 : S.1.length = (at' k.cols 8).length := S.2.trans (congrArg _ (List.getElem!_eq_getElem?_getD.trans List.getD_eq_getElem?_getD.symm))
  have a8 : at' (SealReads.re k sl).cols 8 = at' k.cols 8 := set_at (by decide) _ _
  have s8 := sum_set (SealReads.re k sl).cols 8 S (by simp [SealReads.re, n12]); have s9 : ((SealReads.re k sl).cols.map _).sum + _ = _ := sum_set k.cols 10 (body sl) (by omega)
  have sA := sum_set ((SealReads.re k sl).cols.set 8 S) 10 [] (by simp [SealReads.re, n12])
  have a8' := at_le (k.cols.set 10 []) 8
  rw [at_set _ _ _ _ (by simp [SealReads.re, n12]), if_neg (by decide), show at' (SealReads.re k sl).cols 10 = body sl from at_set _ _ _ _ (by omega)] at sA
  rw [show at' _ 8 = at' k.cols 8 from set_at (by decide) _ _] at a8'
  simp only [a8, S2, bl, ExecLedger.zero_len, List.length_nil] at s8 s9 sA s10
  have z28 : ∀ x ∈ (SealReads.re k sl).cols.set 8 S, x.length < 2 ^ 28 := fun x m => (List.mem_or_eq_of_mem_set m).elim ((bytes cb R).2.2.2.1 x) fun e => by rw [e, S2]; omega
  obtain ⟨b1, b2, b3, b4⟩ := built (c := c) (net := f.load.net) (g := g) (v := v.s) (k := nrm k) (by omega : 196 ≤ z.length) (by simp [SealReads.re, n12]) z28
  obtain ⟨k', q1, q2, q3, q4⟩ := q S _ (a8 ▸ S2) b1 (b2.trans ((bytes cb R).2.1 0 164 le_rfl).symm)
  rw [show nrm (SealReads.re k sl) = {nrm k with cols := (SealReads.re k sl).cols} by
    simp only [nrm, SealReads.re]; rw [show (fun l : List Stmt × Str => (l.1.map N, ([] : Str))) = (fun l => (l.map N, [])) ∘ Prod.fst from rfl, ← List.map_map, List.map_fst_zip (by simp [R.1.1]), List.map_map]] at q3
  have kc : k'.cols = (SealReads.re k sl).cols.set 8 S := congrArg Blk.cols q3
  have kb' : k'.br = k.br := (congrArg Blk.br q3 :)
  have ey : (nrm k').ys = (nrm k).ys := (congrArg Blk.ys q3 :)
  have ex : (k'.ys.flatMap (·.st)).map N = (k.ys.flatMap (·.st)).map N := by simpa only [nrm, List.flatMap_map, List.map_flatMap] using congrArg (List.flatMap (·.st)) ey
  have ix : ixOf k'.cols = ixOf k.cols := by
    have a := fun j => kc ▸ at_set (SealReads.re k sl).cols 8 j S (by simp [SealReads.re, n12])
    rw [← List.map_fst_zip n.ge, ← re_log cb R n, ixOf]
    rcases q : rlog (SealReads.re k sl).cols with _ | w
    · rcases q' : rlog k'.cols with _ | w
      exacts [rfl, nomatch q.symm.trans (rlog_loc q' (a 9).symm (a 10).symm).2.choose_spec.1]
    · rw [(rlog_loc q (a 9) (a 10)).2.choose_spec.1]; rfl
  have an : ∀ k : Blk, (nrm k).adds.2 = k.adds.2 := fun k => by
    simp only [Blk.adds, nrm, List.map_map, Function.comp_def, List.length_map, List.flatMap_map, ← List.map_flatMap, List.filter_map]; rfl
  have ad' : k'.adds = k.adds := Prod.ext (congrArg List.length ix) (by rw [← an, ← an k, Blk.adds, ey]; rfl)
  obtain ⟨m, hm⟩ : ∃ m, (if full then (v.s.step c f.load.net g (rebuild z k'.cols)).bind fun q => (more c f.load.net (f.load.kit k.br).rules g v.s q.1 v.m (rebuild z k'.cols) k').toOption
      else some v.m) = some m := by
    cases full
    · exact ⟨_, rfl⟩
    obtain ⟨_, _, -, x, -⟩ := run_in e1
    obtain ⟨_, x, -⟩ := Option.map_eq_some_iff.1 x
    simp only [after_snoc, av, Option.bind_some, to_ok, VS.step, bind_ok, orE_ok] at x
    obtain ⟨⟨s', _⟩, x, -, -, _, y, -⟩ := x
    cases (step_lax x).symm.trans hk
    rw [kc]
    exact ((b4 (ru := (f.load.kit k.br).rules) (by omega) (by simp [SealReads.re, nrm])).1 _ (more_nrm.trans y)).imp fun _ z => B.2 ⟨_, q4 _ (s3 _ x), to_ok.2 (more_nrm.symm.trans (q3 ▸ z))⟩
  rw [← kc] at b1 b2 b3 q1 s8 sA z28
  refine ⟨_, b2, by rw [b1, kc, ← bl, List.set_comm _ _ (by decide : 8 ≠ 10)]; rfl, by omega, ?_⟩
  simp only [oweU, List.getLast?_concat, List.dropLast_concat, ck, av', Option.bind_some, VS.owe, t1, t2, (low A).1.1, (low A).2.1, (low A).2.2, bind, q1, kb', hm, ix, ad', ← ad]
  simp only [Prod.mk.injEq, List.length_append] at t3 br
  refine B.2 ⟨(), test_ok.2 (by omega), B.2 ⟨(), test_ok.2 ⟨z28, fun _ => by omega⟩, B.2 ⟨(), test_ok.2 ⟨f1, by rw [← List.length_map N, ex, List.length_map]; exact h6, fun x m => ?_⟩,
    B.2 ⟨(), test_ok.2 ⟨List.forall_mem_map.2 fun l m => ?_, List.forall_mem_map.2 fun l m => ?_⟩, B.2 ⟨(), test_ok.2 f5, by simp only [q2, List.flatMap_map, List.map_flatMap, re, S2]; rfl⟩⟩⟩⟩⟩
  · obtain ⟨y, a, e⟩ := List.mem_map.1 (ex ▸ List.mem_map_of_mem m)
    rw [show x.step = y.step from (congrArg Stmt.step e).symm, show x.K = y.K from (congrArg Stmt.K e).symm]
    obtain ⟨_, i, j⟩ := List.mem_flatMap.1 a
    have := (mines_st mi _ i).2 y j
    rw [this.1, ← kb] at this
    exact ⟨by omega, (f2l it' y a).choose_spec.2.1⟩
  · rw [show (k'.ys.flatMap (·.st)).map (·.recs) = (w.flatMap (·.2)).map (·.st.recs) from (by simpa only [List.map_map, Function.comp_def, N] using congrArg (List.map Stmt.recs) ex : _ = List.map Stmt.recs _).trans
      (List.forall₂_eq_eq_eq ▸ List.rel_map (P := Eq) (fun _ _ => And.left ∘ And.right) it')]
    obtain ⟨y, a, rfl⟩ := List.mem_map.1 m
    obtain ⟨_, -, o⟩ := f2l (mapE hs) y a
    obtain ⟨-, ⟨o0, -⟩, o1, o2⟩ : ListOk _ _ := test_ok.1 (orE_ok.1 (bind_ok.1 o).choose_spec.1)
    have sb : y.1.map (((w.flatMap (·.2)).map (·.st.recs)).toArray[·]!) ⊆ tabsOf (sortL (y.1.map ((w.flatMap (·.2)).toArray[·]!))) := List.forall_mem_map.2 fun j x =>
      List.mem_eraseDups.2 (List.mem_map.2 ⟨_, mem_split (mem_split fun _ _ => id) _ _ (List.mem_map_of_mem x), (LaxLedger.get_map (f := fun i : Item => i.st.recs) rfl _ _).symm⟩)
    exact ⟨by rwa [(sortL_perm _).length_eq, List.length_map, ← List.length_map] at o0, ((dups _ _ le_rfl).subperm fun _ x => sb (List.mem_eraseDups.1 x)).length_le.trans o1,
      List.all_eq_true.2 (List.forall_mem_map.2 fun _ x => decide_eq_true (o2 _ (sb x)).1)⟩
  · rw [show (k'.ys.flatMap (·.st)).map Stmt.kind = (w.flatMap (·.2)).map (·.st.kind) from (by simpa only [List.map_map, show Stmt.kind ∘ N = Stmt.kind from rfl] using congrArg (List.map Stmt.kind) ex : _ = List.map Stmt.kind _).trans
      (List.forall₂_eq_eq_eq ▸ List.rel_map (P := Eq) (fun _ _ => And.right ∘ And.right) it')]
    obtain ⟨y, a, rfl⟩ := List.mem_map.1 m
    obtain ⟨_, -, o⟩ := f2l (mapE hs) y a
    simpa only [LaxLedger.get_map (f := fun i : Item => i.st.kind) rfl] using seal_sites o
end ByteValidator
#print axioms ByteValidator.owe_ok
#print axioms ByteValidator.owe_back
