import FeeChannel.BuiltPlan
/-! Build answers: its guard, Check, never bites on a well-formed ask, off equal notes; the press passes. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.FeePay
open List Safe PS
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Au : Auth} {X : FeePay W} {au vr : W} {x : Nat}
theorem cut_lt {n w} : X.cut n w < 2 ^ (8 * n) := by rw [Nat.pow_mul]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
theorem hide_lt (n) {r k s p} (h : p < 2 ^ (8 * n)) : X.hide o n r k s p < 2 ^ (8 * n) := Nat.xor_lt_two_pow h cut_lt
theorem want_fits {q : SReq W} {w c l t n} (hw : w.toNat < 2 ^ 56 ∧ c.1.v.toNat < 2 ^ 56 ∧ c.2 < 2 ^ 16) (tt : tc t < 4) (ln : l.length < n ∧ n < 2 ^ 16)
    (hl : ∀ y ∈ l, y.2.1 < 2 ^ 16 ∧ y.1.bx.1 < 2 ^ 80 ∧ tc y.1.bx.2.length < 4 ∧ ∀ a, y.2.2 = .inl a → a.j < 2 ^ 128 ∧ y.1.bx.2.length = t ∧ ∀ m, (X.enc a.ek m).1.length = X.len) :
    X.fitsF n (X.want o P au vr q w c l) = true := by
  have bx {g : GoF W} (h : g.bx.1 < 2 ^ 80) : (X.box o g).1 < 2 ^ 80 ∧ (X.box o g).2.length = g.bx.2.length := ⟨Nat.xor_lt_two_pow h (cut_lt (n := 10)), mask_len⟩
  have tg {k u} : X.tag o k u < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have rc := hide_lt (o := o) (X := X) 16 (r := 7) (k := X.ck o vr) (s := q.hd.A o) (show w.toNat + 2 ^ 56 * c.1.v.toNat + 2 ^ 112 * c.2 < 2 ^ 128 by omega)
  unfold want; dsimp only
  have sp := order_perm (o := o) (X := X) (k := X.ck o vr) (l := l)
  generalize X.order o _ l = fs at sp
  generalize he : map _ (fs.zipIdx 1) = es
  have le : es.length ≤ l.length := by rw [← he, length_map, length_zipIdx, sp.length_eq]; exact length_filterMap_le ..
  have ok : ∀ e ∈ es, e.tau < 2 ^ 64 ∧ e.j < 2 ^ 128 ∧ e.p < 2 ^ 16 ∧ e.p' < 2 ^ 16 ∧ e.bx.1 < 2 ^ 80 ∧ e.ov.length = 2 ∧ e.bx.2.length = t ∧ e.y.length = X.len :=
    he ▸ forall_mem_map.2 fun y m => by
      obtain ⟨z, mz, e⟩ := mem_filterMap.1 (sp.subset (fst_mem_of_mem_zipIdx m))
      obtain ⟨a, ea, e⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨h1, h2, _, h4⟩ := hl z mz
      obtain ⟨h4, h5, h6⟩ := h4 a (Sum.getLeft?_eq_some_iff.1 ea)
      rw [← e]; exact ⟨tg, hide_lt 16 h4, hide_lt 2 h1, hide_lt 2 h1, (bx h2).1, mask_len, (bx h2).2.trans h5, h6 _⟩
  generalize ht : (Option.map _ (l.find? _)).getD _ = th
  have th : th.1 < 2 ^ 16 ∧ th.2.1 < 2 ^ 80 ∧ tc th.2.2.length < 4 := by
    subst ht; cases e : l.find? (·.2.2.isRight) with
    | none => exact ⟨cut_lt (n := 2), cut_lt (n := 10), (by decide : tc 0 < 4)⟩
    | some y => have := hl y (mem_of_find?_eq_some e); exact ⟨hide_lt 2 this.1, (bx this.2.1).1, (bx this.2.1).2 ▸ this.2.2.1⟩
  simp only [fitsF, Bool.and_eq_true, decide_eq_true_eq, all_eq_true, beq_iff_eq, and_assoc, length_append]
  simp only [fw]
  refine ⟨th.1, th.2.1, rc, th.2.2, ?_, by split <;> simp <;> omega, by split <;> simp <;> omega, ?_⟩
  · cases es with
    | nil => split <;> exact (by decide : tc 0 < 4)
    | cons e _ => exact show tc e.bx.2.length < 4 from (ok e (.head _)).2.2.2.2.2.2.1 ▸ tt
  · cases es with
    | nil => split <;> simp [tg]
    | cons e r =>
      have := (ok e (.head _)).2.2.2.2.2.2.1
      refine forall_mem_append.2 ⟨by simpa only [cons_append, head?_cons, Option.map_some, Option.getD_some, this] using ok, ?_⟩
      split <;> simp [tg]
theorem build_answers (hP : P.Ok) (ow : P.own = false) (mx : P.MAX.toNat < 2 ^ 56) {low live r p t} (h : X.plan o P Au low live au vr x r = some p)
    (hi : ∀ y ∈ r.ins, y.2.pk = y.1.pk o P ∧ y.1.au = au) (ne : r.ins ≠ [] ∨ r.2.any (fun y => (X.go o au vr y au).x != 0) = false)
    (hw : ∀ y ∈ r.2, X.how o P au p.q (X.go o au vr y au) y.how = true) (ld : (r.2.filter fun y => y.how.isRight || (X.go o au vr y au).x != 0).length ≤ 1)
    (cv : r.chg.toNat < 2 ^ 56) (tt : tc t < 4)
    (sz : ∀ y ∈ r.2, y.bx.1 < 2 ^ 80 ∧ tc y.bx.2.length < 4 ∧ ∀ a, y.how = .inl a → y.bx.2.length = t ∧ ∀ m, (X.enc a.ek m).1.length = X.len)
    (ap : ∀ n ∈ p.q.acts false, ∀ y ∈ r.2, n = X.note o (X.go o au vr y n.psi) → X.isChg o P au vr n = false ∧ ∀ y' ∈ r.2, n = X.note o (X.go o au vr y' n.psi) → y' = y) :
    (X.build o P Au low live au vr x r).isSome = true := by
  obtain ⟨_, _, all, f, B, _, _, ps, pm, ef⟩ := plan_built (rg := False) (m := p.q.hd.memo.take 0) hP ow h hi nofun ne (by simp)
  have en : p.q.chg o P = some (p.change o f) := B.ok.chg hP
  rw [← outsAt_fst (P := P)] at pm ap
  have pay : ∀ y ∈ r.2.zipIdx 1, X.isChg o P au vr (X.note o (X.go o au vr y.1 (ps y.2))) = false ∧
      r.2.find? (fun y' => X.note o (X.go o au vr y.1 (ps y.2)) == X.note o (X.go o au vr y' (ps y.2))) = some y.1 := fun y m => by
    obtain ⟨a, b⟩ := ap _ (pm.symm.subset (.tail _ (mem_map_of_mem m))) y.1 (fst_mem_of_mem_zipIdx m) rfl
    obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 (find?_isSome (p := fun y' => X.note o (X.go o au vr y.1 (ps y.2)) == X.note o (X.go o au vr y' (ps y.2))).2
      ⟨_, fst_mem_of_mem_zipIdx m, beq_self_eq_true _⟩)
    exact ⟨a, b z (mem_of_find?_eq_some e) (beq_iff_eq.1 (find?_some e :)) ▸ e⟩
  have c0 : X.isChg o P au vr (X.innN o P au vr (ps 0) 8 (ps 0) r.chg) = true := beq_self_eq_true _
  have one : ((p.q.outsAt P).filter (X.isChg o P au vr ·.1)).length ≤ 1 := by
    have := (pm.filter (X.isChg o P au vr)).length_eq
    rw [filter_cons_of_pos c0, filter_map, length_map, filter_eq_nil_iff.2 (forall_mem_map.2 fun y m => by simp [(pay y m).1])] at this
    exact Nat.le_of_eq this
  obtain ⟨c, mc, e0⟩ := mem_map.1 (pm.symm.subset (.head _))
  have ci : X.isChg o P au vr c.1 = true := e0 ▸ c0
  obtain ⟨c', ec⟩ := Option.isSome_iff_exists.1 (find?_isSome (p := fun y : Note W × Nat => X.isChg o P au vr y.1).2 ⟨c, mc, ci⟩)
  cases one_of one (mem_filter.2 ⟨mc, ci⟩) (mem_filter.2 ⟨mem_of_find?_eq_some ec, (find?_some ec :)⟩)
  let G (n : Note W) := if X.isChg o P au vr n then none else r.2.find? fun y => n == X.note o (X.go o au vr y n.psi)
  have el : X.lines o P r.2 au vr p.q c = some ((p.q.outsAt P).map fun y => (y, G y.1)) := mapM_zip.2 ⟨length_map _, fun y m => by
    rw [← map_id (p.q.outsAt P), map_map, zip_map'] at m
    obtain ⟨y, my, rfl⟩ := mem_map.1 m
    obtain e | u := mem_cons.1 (pm.subset (mem_map_of_mem my))
    · cases one_of one (mem_filter.2 ⟨mc, ci⟩) (mem_filter.2 ⟨my, e ▸ c0⟩)
      simp only [G, ci, id, Function.comp]; exact ite_eq_left (Bool.and_eq_true_iff.2 ⟨beq_self_eq_true _, ci⟩)
    · obtain ⟨z, mz, e⟩ := mem_map.1 u
      obtain ⟨a, b⟩ := pay z mz
      have s : ps z.2 = y.1.psi := congrArg Note.psi e
      rw [e, s] at b; rw [e] at a
      simp only [G, a, b, id, Function.comp]
      refine ite_eq_right fun k => Bool.eq_false_iff.1 a ?_
      have k := beq_iff_eq.1 (Bool.and_eq_true_iff.1 k).2
      exact beq_iff_eq.2 (by rw [show y.1.v = c.1.v from (congrArg Note.v k :)]; exact k)⟩
  generalize hl : X.gs o au vr ((p.q.outsAt P).map fun y => (y, G y.1)) = l
  have pl : l.map (fun y => (y.1, y.2.2)) ~ (r.2.zipIdx 1).map fun y => (X.go o au vr y.1 (ps y.2), y.1.how) := by
    refine (Perm.of_eq ?_).trans ((pm.filterMap fun n => (G n).map fun y => (X.go o au vr y n.psi, y.how)).trans (.of_eq ?_))
    · simp only [← hl, gs, map_filterMap, filterMap_map, Function.comp_def, Option.map_map]
    · rw [filterMap_cons_none (by simp only [G, c0]; rfl), filterMap_map, ← filterMap_eq_map']
      exact filterMap_congr fun y m => by simp only [G, Function.comp, (pay y m).1]; exact congrArg (Option.map _) (pay y m).2
  have of {y} (m : y ∈ l) : ∃ z ∈ r.2.zipIdx 1, y.1 = X.go o au vr z.1 (ps z.2) ∧ y.2.2 = z.1.how :=
    let ⟨z, a, b⟩ := mem_map.1 (pl.subset (mem_map_of_mem m)); ⟨z, a, Prod.ext_iff.1 b.symm⟩
  have nn : p.q.hd.n.toNat = all.length ∧ all.length < 2 ^ 16 := ⟨B.ok.n.1, Nat.lt_of_le_of_lt B.ok.n.2.2 hP.sum.2⟩
  have pc : ∀ y ∈ p.q.outsAt P, y.2 < 2 ^ 16 := fun y m => by
    simp only [SReq.outsAt, mem_flatMap, mem_map, mem_filter, mem_zipIdx_iff_getElem?] at m
    obtain ⟨⟨u, k⟩, a, ⟨_, i⟩, ⟨b, _⟩, rfl⟩ := m
    obtain ⟨_, pv, a', d⟩ := B.ok.has (List.getElem?_eq_some_iff.1 a).1
    have := (List.getElem?_eq_some_iff.1 ((B.ok.cell k u pv a d).acts ▸ b)).1
    simp only [chunk, length_map, length_take, length_drop] at this
    rw [show p.q.lo = 0 from B.ok.lo]; simp only [Nat.zero_add]; omega
  have wc : f.2.2.1.toNat = f.2.2.2.toNat ∧ f.2.2.1.toNat < 2 ^ 56 := by
    have a := B.fee.2; have b := B.bal; have d := UInt64.le_iff_toNat_le.1 B.ok.w.2
    rw [show bOuts P _ = _ from filter_eq_self.2 fun _ _ => by simp [bFold, ow]] at a; omega
  have eA : (p.change o f).psi = p.q.hd.A o := by rw [Hd.A, show p.q.hd.As.length = p.q.cells.length from B.ok.lenAs]; rfl
  have l1 : ((r.2.zipIdx 1).filter fun y => y.1.how.isRight || (X.go o au vr y.1 au).x != 0).length ≤ 1 := by
    rw [← zipIdx_map_fst 1 r.2, filter_map, length_map] at ld; exact ld
  simp only [build, h, memo, en, ec, el, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  refine Option.isSome_iff_exists.2 ⟨_, Option.filter_eq_some_iff.2 ⟨rfl, Option.isSome_iff_exists.2 ⟨_, Option.bind_eq_some_iff.2 ⟨_, en,
    Option.bind_eq_some_iff.2 ⟨_, ec, Option.bind_eq_some_iff.2 ⟨_, el, Option.bind_eq_some_iff.2 ⟨(), gd.2 ?_, rfl⟩⟩⟩⟩⟩⟩⟩
  simp only [hl, Bool.and_eq_true, decide_eq_true_eq, all_eq_true, beq_iff_eq]
  have cw : c.1.v.toNat < 2 ^ 56 := (congrArg Note.v e0 : c.1.v = r.chg) ▸ cv
  refine ⟨⟨⟨⟨⟨⟨?_, wc.2, cw⟩, want_fits ⟨wc.2, cw, pc c mc⟩ tt ⟨?_, nn.1 ▸ nn.2⟩ fun y m => ?_⟩, rfl⟩, fun y m => ?_⟩, ?_⟩, ?_⟩
  · show p.q.plain = true
    rw [SReq.plain, ← all_flatMap, show p.q.cells.flatMap _ = _ from B.ok.flat hP, all_map]; exact all_eq_true.2 fun a m => by simp [(B.ok.item a m).nv]
  · have a := pl.length_eq; have b := pm.length_eq; have d := length_filter_le (·.1.sp == false) all
    rw [outsAt_fst, show p.q.acts false = _ from B.ok.acts hP false] at b
    simp only [length_map, length_cons] at a b; show _ < p.q.hd.n.toNat; omega
  · obtain ⟨z, mz, a, b⟩ := of m
    have k := sz _ (fst_mem_of_mem_zipIdx mz); have w := hw _ (fst_mem_of_mem_zipIdx mz)
    obtain ⟨_, u, e⟩ := mem_filterMap.1 (hl ▸ m); obtain ⟨v, mv, rfl⟩ := mem_map.1 u; obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e
    rw [a, b]; refine ⟨e ▸ pc v mv, k.1, k.2.1, fun d e => ⟨?_, k.2.2 d e⟩⟩
    simp only [e, how, Bool.and_eq_true, decide_eq_true_eq] at w; exact w.2.1
  · obtain ⟨z, mz, a, b⟩ := of m
    have w := hw _ (fst_mem_of_mem_zipIdx mz)
    rw [a, b]; revert w; cases z.1.how <;> exact id
  · have := (pl.filter fun y => y.2.isRight || y.1.x != 0).length_eq
    rw [filter_map, filter_map, length_map, length_map] at this; exact this ▸ l1
  · cases a : l.find? (·.1.x != 0) <;> cases b : (r.2.zipIdx 1).find? fun y => (X.go o au vr y.1 au).x != 0 <;> rw [b] at ef
    · refine beq_iff_eq.2 ?_
      show (⟨f.1, _, f.2.1, _⟩ : Note W) = _
      rw [show f.1 = _ from (congrArg Note.pk ef :), show f.2.1 = _ from (congrArg Note.rcm ef :), show c.1.psi = ps 0 from (congrArg Note.psi e0 :)]; exact congrArg (Note.mk _ · _ _) eA
    · obtain ⟨y, my, e⟩ := mem_map.1 (pl.symm.subset (mem_map_of_mem (mem_of_find?_eq_some b)))
      exact (find?_eq_none.1 a y my (by rw [show y.1 = _ from (Prod.mk.inj e).1]; exact (find?_some b :))).elim
    · obtain ⟨z, mz, e, _⟩ := of (mem_of_find?_eq_some a)
      exact (find?_eq_none.1 b z mz (by have := find?_some a; rw [e] at this; exact this)).elim
    · obtain ⟨z, mz, e, _⟩ := of (mem_of_find?_eq_some a)
      cases one_of l1 (mem_filter.2 ⟨mz, Bool.or_eq_true_iff.2 (.inr (by have := find?_some a; rw [e] at this; exact this))⟩)
        (mem_filter.2 ⟨mem_of_find?_eq_some b, Bool.or_eq_true_iff.2 (.inr (find?_some b :))⟩)
      refine Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 ?_, beq_iff_eq.2 (wc.1.trans (by
        show _ = (Option.map _ p.q.fee).getD 0; rw [show p.q.fee = some f from B.ok.fee hP]; rfl))⟩
      show (⟨f.1, _, f.2.1, _⟩ : Note W) = _
      rw [show f.1 = _ from (congrArg Note.pk ef :), show f.2.1 = _ from (congrArg Note.rcm ef :), e]; exact congrArg (Note.mk _ · _ _) eA
/-- Send's choice, thin or fat, meets the premise hw -/
theorem lead_how (hP : P.Ok) (ow : P.own = false) {Hs low live r p bs ms ok a bx l} (h : X.plan o P Au low live au vr x r = some p)
    (hi : ∀ y ∈ r.ins, y.2.pk = y.1.pk o P ∧ y.1.au = au) (ad : a.j < 2 ^ 128 ∧ X.ok a.ek = true) : let y := X.lead o P Hs au vr bs ms ok (bX1 P x r.ext.till).toNat a bx
    y.1 ∈ r.2 → r.ins = y.2 ++ l → X.how o P au p.q (X.go o au vr y.1 au) y.1.how = true := by
  unfold lead; dsimp only
  cases e : findSome? _ _ with
  | none => intro _ _; simp [how, go, lnk, ad]
  | some y =>
    intro m ei
    obtain ⟨g, _, e⟩ := exists_of_findSome?_eq_some e
    simp only [evid, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, Option.pure_def, Option.some.injEq, beq_iff_eq] at e
    obtain ⟨n, fn, _, ⟨_, _, _, eA, rfl⟩, rfl⟩ := e
    have fn := find?_some fn
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at fn
    obtain ⟨_, _, all, f, B, _, fi, ps, pm, _⟩ := plan_built (rg := False) (m := []) hP ow h hi nofun (.inl (by simp [ei])) (by simp)
    obtain ⟨u, _, a1, _⟩ := B.ok.has (B.ok.cells_pos hP).1
    have n3 : 3 ≤ all.length := by
      have a := B.ins.length_eq; have b := pm.length_eq; have c := (filter_append_perm (·.1.sp) all).length_eq; have d := length_pos_of_mem m
      rw [show p.q.acts false = _ from B.ok.acts hP false] at b
      simp [req, ei] at a b c; omega
    obtain ⟨k, en⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hP.C.1)
    have ps : n.2.psi = g.1.2.A o := congrArg Note.psi fn.1.2
    simp only [how, Option.getD_some, fi (any_eq_true.2 ⟨_, m, rfl⟩) n (by simp [ei]), Bool.and_eq_true, decide_eq_true_eq, any_eq_true, contains_iff_mem,
      Option.toList_some, any_cons, any_nil, Bool.or_false, beq_iff_eq, ps]
    exact ⟨⟨⟨⟨Nat.mod_lt _ (by decide), u, mem_of_getElem? a1, B.ok.win u (mem_of_getElem? a1) ▸ fn.1.1⟩, by rw [en, range_succ_eq_map]; exact .head _⟩,
      UInt64.le_iff_toNat_le.2 (B.ok.n.1 ▸ n3 :)⟩, fn.1.2, eA⟩
/-- SEND ADDS NO REFUSAL. The lead is Send's choice, the other payees are long with x = 0, all addresses pass the key test, the sizes fit and no output has two readings:
    if the ledger's draft answers, so does Build, whose plan passes Check. -/
theorem send_answers (hP : P.Ok) (ow : P.own = false) (mx : P.MAX.toNat < 2 ^ 56) {Hs low live bs ms ok a bx l t} {r : Ask W} {more : List (AdF W × Box W)}
    (h : (draft o P live (fun a => r.ks o au vr a.2) x (X.req o au r) r.z [] none r.lane).isSome = true) (hi : ∀ y ∈ r.ins, y.2.pk = y.1.pk o P ∧ y.1.au = au) (ne : l ≠ [])
    (ad : ∀ u ∈ (a, bx) :: more, (u.1.j < 2 ^ 128 ∧ X.ok u.1.ek = true) ∧ (∀ m, (X.enc u.1.ek m).1.length = X.len) ∧ u.2.1 < 2 ^ 80 ∧ u.2.2.length = t)
    (x0 : ∀ u ∈ more, u.2.1 < 2 ^ 56) (cv : r.chg.toNat < 2 ^ 56) (tt : tc t < 4) :
    let y := X.lead o P Hs au vr bs ms ok (bX1 P x r.ext.till).toNat a bx
    r.2 = y.1 :: more.map (fun u => ⟨u.1.pk, dg o u.1, u.2, .inl u.1⟩) → r.ins = y.2 ++ l →
    (∀ p, X.plan o P Au low live au vr x r = some p → ∀ n ∈ p.q.acts false, ∀ y ∈ r.2, n = X.note o (X.go o au vr y n.psi) →
      X.isChg o P au vr n = false ∧ ∀ y' ∈ r.2, n = X.note o (X.go o au vr y' n.psi) → y' = y) →
    ∃ p, X.build o P Au low live au vr x r = some p ∧ (X.chkS o P r.2 au vr p.q).isSome = true := by
  intro y et ei ap
  obtain ⟨p, h⟩ := Option.isSome_iff_exists.1 (plan_some (Au := Au) (low := low) hP h)
  have ly : y.1.bx = bx ∧ ∀ a', y.1.how = .inl a' → a' = a := by
    simp only [y, lead]
    cases e : findSome? _ _ with
    | none => exact ⟨rfl, fun _ e => (Sum.inl.inj e).symm⟩
    | some z =>
      obtain ⟨g, _, e⟩ := exists_of_findSome?_eq_some e
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
      obtain ⟨_, _, _, _, rfl⟩ := e; exact ⟨rfl, nofun⟩
  have a0 := ad _ (.head _)
  refine (Option.isSome_iff_exists.1 (build_answers (t := t) hP ow mx h hi (.inl (by simp [ei, ne])) (fun z m => ?_) ?_ cv tt (fun z m => ?_) (ap p h))).imp
    fun q e => ⟨e, (Option.filter_eq_some_iff.1 e).2⟩
  · obtain rfl | m := mem_cons.1 (et ▸ m)
    · exact lead_how hP ow h hi a0.1 (et ▸ .head _) ei
    · obtain ⟨u, mu, rfl⟩ := mem_map.1 m; have := (ad u (.tail _ mu)).1; simp [how, go, lnk, this]
  · have : (more.map fun u => (⟨u.1.pk, dg o u.1, u.2, .inl u.1⟩ : PyF W)).filter (fun y => y.how.isRight || (X.go o au vr y au).x != 0) = [] :=
      filter_eq_nil_iff.2 (forall_mem_map.2 fun u mu => by simp [go, GoF.x, Nat.div_eq_of_lt (x0 u mu)])
    rw [et, filter_cons, this]; split <;> simp
  · obtain rfl | m := mem_cons.1 (et ▸ m)
    · rw [ly.1]; exact ⟨a0.2.2.1, a0.2.2.2 ▸ tt, fun a' e => ⟨a0.2.2.2, ly.2 a' e ▸ a0.2.1⟩⟩
    · obtain ⟨u, mu, rfl⟩ := mem_map.1 m; have k := (ad u (.tail _ mu)).2
      exact ⟨k.2.1, k.2.2 ▸ tt, fun _ e => ⟨k.2.2, Sum.inl.inj e ▸ k.1⟩⟩
theorem chkS_len {ys q ls} (h : X.chkS o P ys au vr q = some ls) : ls.length = (q.paid o P).length := by
  simp only [chkS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨n, en, c, _, l, el, _, _, rfl⟩ := h
  simp [SReq.paid, en, (mapM_zip.1 el).1, ← outsAt_fst (P := P) q]
/-- what Build returns from shielded inputs follows the coin rule if it has a baton, and the device signs it -/
theorem build_press (hP : P.Ok) (ow : P.own = false) {low live r p d sd} {c : Card W} (h : X.build o P Au low live (c.avk o d sd) (c.view o sd) x r = some p)
    (hi : ∀ y ∈ r.ins, y.2.pk = y.1.pk o P ∧ y.1.au = c.avk o d sd) (ne : r.ins ≠ []) (lm : p.q.hd.memo.length < 65536)
    {R : ChainCircuits.Reads W} {y s ln} (e : R.surplus o P p.q.hd y = some s) : let au := c.avk o d sd; let vr := c.view o sd
        (r.2.any (fun y => (X.go o au vr y au).x != 0) = true → ∃ u, Coined o P X au vr p.q u) ∧
    ∃ t, pressN o P d sd R (X.chkS o P r.2) c (c.tag o d sd) ln p.q y = some (t, some (y, s)) ∧ t.2.2 = [(c.key, p.q.msg o P)] := by
  intro au vr
  obtain ⟨h1, k⟩ := Option.filter_eq_some_iff.1 h
  obtain ⟨p0, h2, m⟩ := Option.bind_eq_some_iff.1 h1
  clear h h1
  simp only [memo, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at m
  obtain ⟨_, _, _, _, _, _, rfl⟩ := m
  obtain ⟨_, _, all, f, B, _⟩ := plan_built (rg := False) hP ow h2 hi nofun (.inl ne) lm
  obtain ⟨ls, k⟩ := Option.isSome_iff_exists.1 k
  refine ⟨fun w => ?_, pressN_ok hP B ?_ (by simpa [req] using ne) k (chkS_len k) e⟩
  · obtain ⟨_, _, h3⟩ := Option.bind_eq_some_iff.1 h2
    obtain ⟨_, _, h4⟩ := Option.bind_eq_some_iff.1 h3
    obtain ⟨p1, _, h5⟩ := Option.bind_eq_some_iff.1 h4
    cases h5
    have ok := B.ok; rw [w] at ok ⊢
    obtain ⟨u, pv, a, b⟩ := ok.has (Nat.sub_lt (ok.cells_pos hP).1 Nat.one_pos)
    obtain ⟨k1, ⟨ex, k2, k3⟩, _⟩ := ok.cell _ u pv a b
    simp only [recoin, relink, Plan.withMemo, length_mapIdx, getElem?_mapIdx, ← getLast?_eq_getElem?] at a
    obtain ⟨v, a', rfl⟩ := Option.map_eq_some_iff.1 a
    refine recoin_coined (p := p1.shut o) ok.lo a' ?_ (fun z m => ?_) _
    · have := congrArg length k2; rw [length_append, length_map, k3, Nat.add_sub_cancel' (chunk_le ..)] at this
      rw [← this]; split <;> simp
    · obtain ⟨i, mi, rfl⟩ := mem_map.1 (k1 ▸ show z ∈ Cell.acts _ by split <;> exact m)
      exact (ok.item i (chunk_sub _ _ _ mi)).nv
  · obtain ⟨y, l, e⟩ := exists_cons_of_ne_nil ne
    simp only [Ask.ks, e]; exact (hi y (e ▸ .head _)).2
end LedgerRules.ChainCircuits.FeePay
#print axioms LedgerRules.ChainCircuits.FeePay.build_answers
#print axioms LedgerRules.ChainCircuits.FeePay.build_press
#print axioms LedgerRules.ChainCircuits.FeePay.lead_how
#print axioms LedgerRules.ChainCircuits.FeePay.send_answers
