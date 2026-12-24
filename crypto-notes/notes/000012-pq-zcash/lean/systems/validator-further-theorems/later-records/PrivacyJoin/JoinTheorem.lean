import PrivacyJoin.Proofs.JoinTrees
import PrivacyJoin.Proofs.BlankedNames
import PrivacyJoin.Proofs.CloserAsks
/-! The theorem. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.ColumnReadings
open ExecLedger LedgerBytes LaxLedger
attribute [local irreducible] H hc name fmd ByteValidator.dig zid tn Files.testHonest Nets.ok LS.step LS.lax more Raws.of Raws.check
variable {c : Cfg} {g : Log} {Φ : Pt → Ans} {r : Coin} {fl : theN.Files} {bs : List Str} {ch : Chain} {v : VS} {nf : Nets Lib}
def Full (c : Cfg) (nf : Nets Lib) (g : Log) (v : VS) (b : Str) (k : Blk) : Prop := ∃ s m, v.s.step c nf.net g b = some (s, k) ∧ more c nf.net (nf.kit k.br).rules g v.s s v.m b k = .ok m
theorem owe_r {f b o} (e : v.owe f c nf r g b = some o) : ∃ k, v.s.lax c nf.net g b = some k ∧ (f → Full c nf g v b k) ∧ ∀ b' k' u', v.s.lax c nf.net g b' = some k' → k2 k' = {k2 k with cols := u'} →
    R k.cols u' → u'.map List.length = k.cols.map List.length → (f → Full c nf g v b' k') → ∃ o, v.owe f c nf r g b' = some o := by
  have B := @Option.bind_eq_some_iff.{0, 0}
  obtain ⟨k, hk, e⟩ := B.1 e; obtain ⟨m, hm, e⟩ := B.1 e
  refine ⟨k, hk, fun t => ?_, fun b' k' u' h q r l t => ?_⟩
  · rw [if_pos t] at hm
    obtain ⟨⟨_, _⟩, a, d⟩ := B.1 hm
    cases (step_lax a).symm.trans hk
    exact ⟨_, _, a, to_ok.1 d⟩
  obtain rfl : k'.cols = u' := congrArg Blk.cols q
  have kb : k'.br = k.br := (congrArg Blk.br q :)
  have ey : k'.ys.map y2 = k.ys.map y2 := (congrArg Blk.ys q :)
  have ex : (k'.ys.flatMap Mined.st).map N2 = (k.ys.flatMap Mined.st).map N2 := by simpa only [List.flatMap_map, List.map_flatMap, y2] using congrArg (List.flatMap (·.st)) ey
  have em := fun {α : Type} (p : Stmt → α) (h : p ∘ N2 = p) => h ▸ (List.map_map.symm.trans ((congrArg (List.map p) ex).trans List.map_map))
  have ix : ixOf k'.cols = ixOf k.cols := by
    have a := (r 9).2 (by decide); have b := (r 10).2 (by decide)
    rw [ixOf, ixOf]
    rcases q : rlog k.cols with _ | w
    · rcases q' : rlog k'.cols with _ | w
      exacts [rfl, nomatch q.symm.trans (rlog_loc q' a.symm b.symm).2.choose_spec.1]
    · rw [(rlog_loc q a b).2.choose_spec.1]; rfl
  have an : ∀ k : Blk, (k2 k).adds.2 = k.adds.2 := fun k => by
    simp only [Blk.adds, k2, y2, List.map_map, Function.comp_def, List.length_map, List.flatMap_map, ← List.map_flatMap, List.filter_map]; rfl
  have ad : k'.adds = k.adds := Prod.ext (congrArg List.length ix) (by rw [← an, ← an k, q]; rfl)
  obtain ⟨m, hm⟩ : ∃ m, (if f then (v.s.step c nf.net g b').bind fun q => (more c nf.net (nf.kit k'.br).rules g v.s q.1 v.m b' k').toOption else some v.m) = some m := by
    split; exacts [let ⟨_, _, a, d⟩ := t ‹_›; ⟨_, B.2 ⟨_, a, to_ok.2 d⟩⟩, ⟨_, rfl⟩]
  simp only [VS.owe, bind, h, hm, Option.bind_some]
  simp only [kb, ad, ix, em Stmt.recs rfl, em Stmt.kind rfl, List.map_set, l, B, bind, test_ok, exists_const] at e ⊢
  obtain ⟨t1, t2, t3, t4, t5, -⟩ := e
  refine ⟨_, t1, ⟨List.forall_mem_map.1 (l ▸ List.forall_mem_map.2 t2.1 : ∀ n ∈ _, n < 2 ^ 28), t2.2⟩, ⟨t3.1, by rw [← List.length_map N2, ex, List.length_map]; exact t3.2.1, fun x m => ?_⟩, t4, t5, rfl⟩
  obtain ⟨y, a, e⟩ := List.mem_map.1 (ex ▸ List.mem_map_of_mem m)
  rw [show x.step = y.step from (congrArg Stmt.step e).symm, show x.K = y.K from (congrArg Stmt.K e).symm]
  exact t3.2.2 y a
theorem cols_at {h : Str} {u} (l : h.length = 196) (n : u.length = 12) (z : ∀ x ∈ u, x.length < 2 ^ 28) : cols (h ++ body u) = some u := by
  rw [cols, List.drop_left' l, ← n, StateT.run', many_body u z]; rfl
theorem redo_ok (u) : (redo c fl g bs u).take 4 = le 4 ((stateOf c (Raws.of fl).load.net g bs).len + 1) ∧ (redo c fl g bs u).length = 196 + (body u).length ∧
    (u.length = 12 → (∀ x ∈ u, x.length < 2 ^ 28) → cols (redo c fl g bs u) = u) := by
  have f : ∀ s, (SealLevels.fit 164 s).length = 164 := fun s => by simp [SealLevels.fit]
  refine ⟨?_, by simp only [redo, List.length_append, f, hc_len]; omega, by rw [redo, ← List.append_assoc]; exact cols_at (by simp [f, hc_len])⟩
  rw [redo, List.take_append_of_le_length (by rw [f]; decide), SealLevels.fit, List.take_take]
  simp only [List.append_assoc]; exact List.take_left' (ExecLedger.le_len _ _)
theorem redo_eq {s s' : LS} {b u k a F zd} (e : stateOf c (Raws.of fl).load.net g bs = s) (h : s.step c (Raws.of fl).load.net g b = some (s', k)) (x : cols b = some u) (z : ∀ x ∈ u, x.length < 2 ^ 28)
    (t : b.take 4 = le 4 (s.len + 1)) (n : s'.len = s.len + 1) (a1 : s'.anc.head? = some a) (a2 : s'.files[min (c.ix (s.len + 1)) 1023]? = some F)
    (a3 : some zd = (zid g (s.len + 1) a.2 F.fw).map (if s.len + 1 = c.stop then zero 32 else ·)) :
    redo c fl g bs u = SealLevels.fit 164 (b.take 4 ++ tipOf c bs ++ a.1 ++ F.nr.1 ++ zd) ++ (hc 12 (u.zipIdx.flatMap fun z => hc z.2 z.1) ++ body u) := by
  obtain ⟨_, a4, rfl⟩ := Option.map_eq_some_iff.1 a3.symm
  rw [redo, e, step_head x (cols_at (by simp [zf]) (col_le x).2 z) (by rw [t, zf, List.append_assoc]; exact List.take_left' (ExecLedger.le_len _ _)), h, t]
  simp only [Option.elim, n, List.head!_eq_head?_getD, a1, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, a2, Option.getD_some, a4, Option.get!_some]
theorem filed_slot (ok : c.Ok) {f : Form} (h : f.Ok c) {y} (m : y ∈ f.filed c) : ∃ a ∈ f.slots c, a.t = f.t ∧ a.filed c = some y := by
  obtain ⟨i, e⟩ := List.getElem?_of_mem m
  rw [Form.filed, List.getElem?_take, List.getElem?_drop] at e
  obtain ⟨l, e⟩ := Option.ite_none_right_eq_some.1 e
  refine ⟨_, List.mem_map_of_mem (List.mem_range.2 l), rfl, ?_⟩
  rcases era_window ok h.time.1 h.time.2.1 with u | ⟨-, u⟩ <;> simpa [Slot.filed, u] using e
theorem l2 {D} (ro : Roomy c (Raws.of fl).load) (ck : (Raws.of fl).check c (some ∘ Φ) = some D) (av : ByteValidator.after theM c (Raws.of fl).load (some ∘ Φ) r bs = some v) (p : parse c bs = some ch) :
    L2 theB c fl r (some ∘ Φ) bs ch := fun z u cu => by
  obtain ⟨ok, _, _, _, q, n, st, I, j, hh⟩ := j_all ro _ av
  cases p.symm.trans q
  replace st : stateOf c (Raws.of fl).load.net (some ∘ Φ) bs = v.s := by rw [stateOf, st]; rfl
  have ow : ∀ b z, theB.owed b c fl r (some ∘ Φ) (bs ++ [z]) ≠ none ↔ ∃ o, v.owe b c (Raws.of fl).load r (some ∘ Φ) z = some o := fun b z => by
    rw [show theB.owed b c fl = oweU b c (.of fl) from rfl, oweU, List.dropLast_concat, List.getLast?_concat, ck, av]; exact Option.ne_none_iff_exists'
  have sb : ∀ a b, z.take a ++ sub z a b = z.take (a + b) := fun _ _ => List.take_add.symm
  simp only [ow]
  refine ⟨fun e => ?_, fun u' l o z' cu' t4 x px => ?_⟩
  · obtain ⟨k, s, m, a, d⟩ : ∃ k, Full c (Raws.of fl).load (some ∘ Φ) v z k := e.elim (fun e => by
      obtain ⟨_, _, -, e⟩ := run_at e; obtain ⟨_, k, x, y⟩ := snoc e; cases av.symm.trans x; exact ⟨k, _, _, y⟩) fun ⟨_, e⟩ => (owe_r e).imp fun _ x => x.2.1 rfl
    obtain ⟨x, b1, b2, I', -⟩ := ExecLedger.step_ok ok I a
    obtain ⟨-, ⟨h1, h2⟩, ⟨h3, h4⟩, h5, _, _, e1, e2, h6, h7, h8⟩ := more_hdr _ _ _ _ _ _ d
    obtain ⟨⟨c0, -⟩, -, -, -, ln⟩ := lax_facts (step_lax a)
    cases cu.symm.trans c0
    refine ⟨?_, x, b1, I'.valid.names.imp fun h y e => by simpa [Passes, Option.mem_def.1 e] using h⟩
    rw [redo_eq st a c0 (by simpa using h4) (by rw [← h1]; exact (List.length_take_of_le (by omega : 4 ≤ z.length) ▸ le_val _).symm) (by rw [I'.len, b2, I.len]) e1 e2 h8, ← hh, ← h2, ← h6, ← h7, h5, ← h3,
      sb, sb, sb, sb, SealLevels.fit, List.take_left' (List.length_take_of_le (by omega)), ← List.append_assoc, sb, List.take_append_drop]
  have ru : R u u' := fun i => ⟨by have := congrArg (·.getD i 0) l; exact (List.getD_map ..).symm.trans (this.trans (List.getD_map (d := []) ..)), fun a => by
    rw [at', at', List.getD_eq_getElem?_getD, o i (by simpa using a), List.getD_eq_getElem?_getD]⟩
  obtain ⟨⟨⟨ms, fs⟩, _⟩, w, h2, h7⟩ := add_inv px cu
  obtain ⟨fs', _, sg, _, _, ⟨a2, -, fr⟩, pre, ⟨l1, l2⟩, a7, eq⟩ := reads h2 h7 ru
  have hd := head (c := c) ((ru 1).1.trans_le (col_le cu).1) (col_le cu').1 t4 ch.len
  have px' := add_of cu' (hd.1.trans a2) (hd.2.trans a7) ch rfl
  cases (add_of cu h2 h7 ch rfl).symm.trans px
  have A : ∀ {w n l}, All w n l → l.map (zero ∘ List.length) = .replicate n (zero w) := fun h => List.eq_replicate_iff.2 ⟨by simp [h.1], List.forall_mem_map.2 fun y m => congrArg zero (h.2 y m)⟩
  refine ⟨_, px', ⟨rfl, ?_, by simp only [List.drop_left, List.getElem!_eq_getElem?_getD, at', List.getD_eq_getElem?_getD] at pre ⊢; exact pre⟩, fun t => ?_⟩
  · simp only [List.map_append]
    exact congrArg _ (List.forall₂_eq_eq_eq ▸ List.rel_map (P := Eq) (by rintro _ _ ⟨_, _, _, rfl, a, b⟩; simp only [A a.1, A a.2, A b.1, A b.2]) fr.flip)
  obtain ⟨rfl, rfl⟩ := eq (by simpa using t)
  refine ⟨?_, rfl, fun b ⟨_, e⟩ y => ?_⟩
  · have := I.valid.signs.1.trans I.valid.forms.symm
    simp only [List.map_append, l1, List.map_snd_zip l2.le]
    rw [List.zip_append (by simp [← this]), ← this, List.zip_map', List.map_id']
  obtain ⟨k, hk, fu, e⟩ := owe_r e
  obtain ⟨⟨c0, -⟩, -, -, -, ln⟩ := lax_facts hk
  cases cu.symm.trans c0
  obtain ⟨k', q1, q2, q3, q4⟩ := lax_r hk ru cu' t4 I.len.symm px px' t
  refine e _ _ _ q1 q2 ru l fun tb => ?_
  obtain ⟨ez, fresh⟩ := y tb; obtain ⟨s, m, a, d⟩ := fu tb
  have fine := fun f m => (List.forall_mem_map.2 fun y m => ((mines_ok I (lax_facts q1).1.2.2).2 y m).1.1 : ∀ f ∈ k'.ys.map (·.f), f.Ok c) f m
  rw [Chain.Fresh, q3, List.flatMap_append, List.pairwise_append] at fresh
  have nm : ∀ b ∈ (k'.ys.map (·.f)).flatMap (·.slots c), ∀ z, v.s.names.contains z → z ∉ [(b.e, b.nf0), (b.e + 1, b.nf1)] := fun b m ⟨e, y⟩ h => by
    obtain ⟨y, a, rfl⟩ := j.names _ h; obtain ⟨f, a, w⟩ := List.mem_flatMap.1 a
    obtain ⟨o, i⟩ := List.mem_filter.1 a; obtain ⟨s, s1, s2, s3⟩ := filed_slot ok (I.valid.each f o).1 w
    obtain rfl : c.era f.t = e := of_decide_eq_true i
    exact s2 ▸ fresh.2.2 s (List.mem_flatMap.2 ⟨f, o, s1⟩) b m y s3
  have R7 := ro.2 _ (kit_mem k.br); have := ro.1; have mo := (more_ok _ _ _ _ _ _ _ d).2.2.1
  obtain ⟨s', a', an, e1, al⟩ := q4 s a (file1_all _ _ (fun b m => ⟨fun h => nm b m _ h (.head _), fun h => nm b m _ h (.tail _ (.head _))⟩) (fresh.2.1.imp_of_mem fun {a b} m _ h => by
      obtain ⟨f, x, m⟩ := List.mem_flatMap.1 m; obtain ⟨-, y, -, e⟩ := slot_filed ok (fine f x) _ m
      simpa [Passes, e] using h)) (shut_tot I.files.1 (by
      rw [List.reverse_cons, List.flatten_concat, I.cur, List.length_append]
      refine (grow_le ok j.file.2 ?_).2.trans (by omega)
      have : k'.ys.map (·.f.n) = k.ys.map (·.f.n) := by simpa only [k2, List.map_map, Function.comp_def, y2, f2] using congrArg (·.ys.map (·.f.n)) q2
      rw [List.length_flatMap, List.map_map]
      exact (List.sum_le_sum fun y _ => List.length_take_le _ _).trans (by rw [← this] at mo; omega : (k'.ys.map (·.f.n)).sum ≤ _)))
  obtain ⟨x, -, b2, I', -⟩ := ExecLedger.step_ok ok I a'
  obtain ⟨h0, ⟨h1, h2⟩, ⟨h3, h4⟩, -, _, _, e3, -, h6, -⟩ := more_hdr _ _ _ _ _ _ d
  have e2 := Array.getElem?_eq_getElem (xs := s'.files) (i := min (c.ix (v.s.len + 1)) 1023) (by have := ix_le (c := c) (le_refl (ch.len + 1)); rw [I'.files.1, b2, I.len]; omega)
  have zt : ∀ l x y, ∃ zd, (zid (some ∘ Φ) l x y).map (if v.s.len + 1 = c.stop then zero 32 else ·) = some zd ∧ zd.length = 32 := fun l x y =>
    (zid_tot (Φ := Φ) ..).elim fun _ h => ⟨_, congrArg (Option.map _) h.1, by split; exacts [rfl, h.2]⟩
  obtain ⟨zd, z1, z2⟩ := zt ..
  have sm : ∀ x ∈ u', x.length < 2 ^ 28 := List.forall_mem_map.1 (l ▸ List.forall_mem_map.2 (by simpa using h4) : ∀ n ∈ _, n < 2 ^ 28)
  have rd := redo_ok (c := c) (fl := fl) (g := some ∘ Φ) (bs := bs) u'
  rw [← ez, st] at rd
  have bl : ∀ u, (body u).length = ((u.map List.length).map fun n => (lebE 5 n).length + n).sum := fun u => by simp [body, List.length_flatMap, Function.comp_def]
  have l4 : (z'.take 4).length = 4 := by rw [rd.1]; rfl
  have l5 : v.m.hh.length = 32 := by rw [← h2]; simp [sub]; omega
  have l6 : an.1.length = 64 := by rw [al, List.head!_eq_head?_getD, e3, Option.getD_some, ← h6]; simp [sub]; omega
  have l7 := nr_len (I'.files.2 _ _ e2).nr
  rw [redo_eq st a' cu' sm rd.1 (by rw [I'.len, b2, I.len]) e1 e2 z1.symm, ← hh, SealLevels.fit, List.take_left' (by simp only [List.length_append, l4, l5, l6, l7, z2])] at ez
  have T : ∀ (a b d : Str) {o n}, z' = a ++ b ++ d → a.length = o → b.length = n → sub z' o n = b := fun a b d _ _ e x y => by rw [e, sub, List.append_assoc, List.drop_left' x, List.take_left' y]
  generalize z'.take 4 = y4 at ez l4
  obtain ⟨m', d'⟩ := (more_r (k := k2 k) (b' := z') (v'' := s') (cs := u') (by have := congrArg List.length h3; rw [rd.2.1, bl, l, ← bl, ← this, List.length_drop]; omega)
    ⟨⟨t4 ▸ h1, T _ _ _ (by simpa only [List.append_assoc] using ez) l4 l5⟩, ⟨by rw [ez, ← List.append_assoc]; exact List.drop_left' (by simp only [List.length_append, l4, l5, l6, l7, z2, hc_len]), by simpa using sm⟩,
      (T _ _ _ (ez.trans (List.append_assoc ..).symm) (by simp only [List.length_append, l4, l5, l6, l7, z2]) (hc_len ..)).symm, _, _, e1, e2,
      T (y4 ++ _) _ _ (by simpa only [List.append_assoc] using ez) (by simp [l4, l5]) l6, T (y4 ++ _ ++ _) _ _ (by simpa only [List.append_assoc] using ez) (by simp [l4, l5, l6]) l7,
      by rw [T _ _ _ ez (by simp only [List.length_append, l4, l5, l6, l7]) z2, z1]⟩ ⟨(ru 0).2 (by decide), (ru 1).2 (by decide)⟩).1 _ (more_k2.trans d)
  exact ⟨_, m', a', by rw [← more_k2, q2, show k'.br = k.br from (congrArg Blk.br q2 :)]; exact d'⟩
end ByteValidator.ColumnReadings
namespace ByteValidator
open ColumnReadings Sq
theorem joins : Joins theB := ⟨fun _ _ _ _ _ _ p e => let ⟨_, _, a, b⟩ := run_at e; have ro := roomy_of a; ⟨l1 ro a b p, l2 ro a b p, l3 ro b p⟩, fun c fl r bs => ⟨fun _ _ _ => stm_pre, fun _ _ _ => txid, fun _ => lax_fmt,
  fun b => Tr.ex (f := (oweU b c (.of fl) r · bs)) (bind (check' c _) fun _ => bind (Sq.after' ..) fun _ => bind (const _) fun _ => bind' (lax' ..) fun _ =>
    bind' (ite (bind (step' ..) fun _ => (more' ..).1) (const _)) fun _ => const _), fun z s => ⟨reseal z s, by simp [theB, mkB, wrapZ]⟩,
  fun κ u => ⟨trees κ u, fun _ u' => ⟨(redo_ok u).1.trans (redo_ok u').1.symm, (redo_ok u).2.2⟩⟩, fun _ => ⟨_, fun _ => Q.only (fun _ => by exact rfl) (co_only ..)⟩,
  fun x _ => Q.only (fun _ h => by
    obtain ⟨_, -, h⟩ := Option.any_eq_true .. |>.1 h
    simp only [testG, Bool.and_eq_true, decide_eq_true_eq, Stmt.Fits, List.map, List.cons.injEq] at h
    exact h.1.1.2.1.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (co_only ..),
  fun _ _ _ _ _ => ⟨Q.only (fun _ => by
    simp only [Q.pg, Pg.Only, show List.range 3 = [0, 1, 2] from rfl, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_take, ExecLedger.H_len]; rfl) (ac_only ..), Q.only (fun _ h => by
    simp only [testA, Bool.and_eq_true, decide_eq_true_eq, List.map, List.cons.injEq] at h; exact h.1.2.1.2.2.1) (ac_only ..)⟩, close_only fl⟩⟩
end ByteValidator
#print axioms ByteValidator.joins
