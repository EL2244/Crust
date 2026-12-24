import PrunedLedger.ReleaseKnownNodes
import PrunedLedger.TermPlayEvaluated
/-! The paired Release -/
namespace PrunedLedger
open Hide Classical
variable {U : Nat} {P : Rows} {S : Setup} {rs : List Nat} {ω : K Tag Nat → Nat}
  {G : Entry U T → Prop} {D : List (Id U × Nat)} {ans : List Nat} {n : T → T}
local notation "ET" => envT S rs
local notation "tt" => tm P (envT S rs)
theorem Shows.pairs {η ι} {tm : ι → T} {I : Hid η ι → Prop} {ks x old N sh o} (S : Shows ω tm I ks x old) :
    ∀ (l : List Nat) {d} {K : Bool → η → List (Nat × Nat) → Play Tag},
    (∀ q ∈ l, ∀ b, ks (Key.tg q b) ∧ .tg q b ∉ d.map (·.1)) → l.Nodup →
    (∀ ps d', ps.length = l.length → (∀ y, y ∈ d' ↔ y ∈ d ∨ ∃ z ∈ l.zip ps,
        y = (.tg z.1 false, z.2.1) ∨ y = (.tg z.1 true, z.2.2)) →
      Sim N ω tm sh o (fun s h => K s h ps) (After I ks x old d')) →
    Sim N ω tm sh o (fun s h => each (fun p : T × T => do return (← shw p.1, ← shw p.2))
      (l.map fun q => (tm (x s h (.tg q false)), tm (x s h (.tg q true)))) (K s h)) (After I ks x old d)
  | [], _, _, _, _, h => h [] _ rfl (by simp)
  | q :: l, d, K, a, nd, h => by
    refine S.one (a q (.head _) false).1 (a q (.head _) false).2 fun v => ?_
    refine S.one (a q (.head _) true).1 (by simpa using (a q (.head _) true).2) fun v' => ?_
    refine S.pairs l (K := fun s h ps => K s h ((v, v') :: ps)) (fun j m b => ⟨(a j (.tail _ m) b).1, ?_⟩)
      (List.nodup_cons.1 nd).2 fun ps d' e g => h ((v, v') :: ps) d' (by simp [e]) fun y => ?_
    · have : j ≠ q := fun e => (List.nodup_cons.1 nd).1 (e ▸ m)
      simpa [this] using (a j (.tail _ m) b).2
    · rw [g]; simp only [List.mem_cons, List.zip_cons_cons, exists_eq_or_imp, or_assoc, or_left_comm]
theorem Ctx.tree (C : Ctx P S rs ω G D ans n) {t} (ht : t ≠ .cm) : ∀ d (l : List T) (vs : List Nat),
    l.map n = vs.map .w → n (treeT t d l) = .w (tree (fun a => ω (.call t a)) d vs)
  | d, [], [], _ => by cases d <;> exact C.w 0
  | 0, x :: _, v :: _, e => (List.cons.inj e).1
  | d + 1, x :: l, v :: vs, e => C.pub ht (by
      simp only [List.map_cons, List.map_nil]
      rw [C.tree ht d _ ((v :: vs).take (2 ^ d)) (by rw [List.map_take, e, List.map_take]),
        C.tree ht d _ ((v :: vs).drop (2 ^ d)) (by rw [List.map_drop, e, List.map_drop])])
theorem Ctx.an4 (C : Ctx P S rs ω G D ans n) (ℓ) (c : Chain) {as vs} (e : as.map n = vs.map .w) :
    n (an4 P ℓ c as) = .w (Hω ω .an [ep P ℓ, rt P (Hω ω) c, hist P (Hω ω) c, M.span (tab P) (Hω ω) vs]) := by
  refine C.pub (by simp) ?_
  have l : as.length = vs.length := by simpa using congrArg List.length e
  have hf : ∀ k, n (treeT .spn (P.E.log2 + 1) ((as.zipIdx.filter fun a => ep P a.2 = k).map (·.1))) =
      .w (PrunedLedger.tree (Hω ω .spn) (P.E.log2 + 1) (M.ofEp (tab P) vs k)) := fun k => C.tree (by simp) _ _ _ (by
    rw [half_map n as fun i => decide (ep P i = k), e, ← half_map Tm.w vs fun i => decide (ep P i = k)]; rfl)
  have sp : n (if as.length = 0 then .w 0 else .h .spn [if ep P as.length = 0 then .w 0 else treeT .spn (P.E.log2 + 1)
      ((as.zipIdx.filter fun a => ep P a.2 = ep P as.length - 1).map (·.1)), treeT .spn (P.E.log2 + 1)
      ((as.zipIdx.filter fun a => ep P a.2 = ep P as.length).map (·.1))]) = .w (M.span (tab P) (Hω ω) vs) := by
    simp only [M.span, l, List.length_eq_zero_iff]; split
    · exact C.w 0
    · refine C.pub (by simp) ?_
      simp only [M.spanArgs, List.map_cons, List.map_nil, apply_ite n, apply_ite Tm.w, hf, C.w]; rfl
  simp only [List.map_cons, List.map_nil, sp, C.w, forestT, rt, hist, forest, files, file]
  rw [C.tree (by simp), C.tree (by simp)] <;> simp only [List.map_map] <;> apply List.map_congr_left <;> intro b _
  · refine C.tree (by simp) _ _ _ ?_
    simp only [List.map_map]; exact List.map_congr_left fun g _ => C.pub (by simp) (by simp [C.w])
  · exact C.tree (by simp) _ _ _ (C.F.ws _)
theorem Ctx.ancs (C : Ctx P S rs ω G D ans n) (c : Chain) : ∀ ℓ, (ancsT P c ℓ).map n = (M.ancs (tab P) (Hω ω) c ℓ).map .w
  | 0 => rfl
  | ℓ + 1 => by
    simp only [ancsT, M.ancs, List.map_append, List.map_cons, List.map_nil, C.an4 _ _ (C.ancs c ℓ), C.ancs c ℓ]; rfl
theorem Ctx.anchor (C : Ctx P S rs ω G D ans n) (c : Chain) (ℓ) : n (anchorT P c ℓ) = .w (M.an (tab P) (Hω ω) c ℓ) :=
  C.an4 _ _ (C.ancs c ℓ)
theorem pairs_eq (hP : P.Ok) (e : Entry U T) (ep fee) : e.pairs P ET ep = (List.range e.q.n).map fun q =>
    (tt (rid ET e ep fee (.tg q false)), tt (rid ET e ep fee (.tg q true))) := by
  have l := ord_len (E := ET) e
  simp only [Entry.pairs, Entry.plan, plan, List.flatMap_map, pcell, items, chunk_map, List.map_map]
  rw [← List.map_flatMap, chunks_eq (by
    have := Nat.div_add_mod (e.q.n + (P.of e.q.ext).C - 1) (P.of e.q.ext).C
    have := Nat.mod_lt (e.q.n + (P.of e.q.ext).C - 1) (hP.row e.q.ext).C
    rw [Nat.mul_comm, Req.c]; exact l.le.trans (by omega))]
  apply List.ext_getElem? ; intro q
  by_cases lt : q < e.q.n
  · rw [List.getElem?_map, List.getElem?_map, List.getElem?_range lt, Option.map_some]
    rcases ord_cases (E := ET) e lt with ⟨i, x, _, c⟩ | ⟨i, y, a, c⟩
    · rw [rid_in c, rid_in c, show (order ..)[q]? = _ from c]; rfl
    · rw [rid_out c, rid_out c, show (order ..)[q]? = _ from c]; rfl
  · rw [List.getElem?_eq_none (by rw [List.length_map]; exact l.le.trans (by omega)), List.getElem?_eq_none (by simpa using lt)]
theorem mem_zip_range {α} {c} {A : List α} (l : A.length = c) {z : Nat × α} :
    z ∈ (List.range c).zip A ↔ A[z.1]? = some z.2 := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨i, h⟩; obtain ⟨a, b⟩ := List.getElem?_zip_eq_some.1 h
    obtain ⟨lt, a⟩ := List.getElem?_eq_some_iff.1 a; simp at a; rwa [← a]
  · exact fun h => ⟨z.1, List.getElem?_zip_eq_some.2
      ⟨List.getElem?_range (l ▸ (List.getElem?_eq_some_iff.1 h).1), h⟩⟩

theorem step_release (hP : P.Ok) {N} (p ch ℓ fee) : Step P S rs ω N (.release p ch ℓ fee : Pair U) := by
  intro R B pl cm sh o K k v ev f ih
  obtain ⟨x, hx⟩ : ∃ x, R.plans[p]? = some x := by
    have := v false (.change p fee) (List.mem_append_right _ (.head _))
    cases hx : R.plans[p]? <;> simp [Rec.note, hx] at this ⊢
  have det : ∀ σ n e, Pre P S rs ω R B pl cm (.release p ch ℓ fee) σ → σ.Fix ω tt n → σ.h.plans[p]? = some e →
      Det n (proveT P ET e ch ℓ fee) (R.verdict P false cm (.release p ch ℓ fee)) := fun σ n e q F m =>
    (q.1.prove (q.1.rd hP k F) m f fun y hy => q.good F v (List.mem_append_left _ (List.mem_map_of_mem hy))).eq
      (both (f := fun s => R.verdict P s cm (.release p ch ℓ fee)) ev σ.s)
  cases hv : R.verdict P false cm (.release p ch ℓ fee)
  · refine (ih .refuse B sh o pl k).mono fun σ n q F => ⟨q.1, fun b u g => ?_⟩
    obtain ⟨e, m⟩ := q.1.link.ex hx
    simp only [Pair.move, moveT, m]
    refine det σ n e q F m _ _ _ _ _ _ _ ?_
    simp only [hv, Bool.false_eq_true, and_false, if_false]; exact g
  obtain ⟨two, O⟩ := f.2.2 hv
  have sp := k.shape x (List.mem_of_getElem? hx)
  have hf : ∀ s, fee ≤ (x s).2.1.w := fun s => by
    have := (both (f := fun s => R.verdict P s cm (.release p ch ℓ fee)) ev s).trans hv
    simp [Rec.verdict, hx] at this; have := (sp s).1.2.2.2; omega
  suffices h : ∀ kv, Sim N ω tt sh o (fun s h => moveT P S rs h B (Pair.move s (.release p ch ℓ fee))
      fun r => K s r.1 r.2.1 r.2.2) (Pre1 P S rs ω R B pl cm p ch ℓ fee kv) by
    by_cases t : ∃ r ∈ R.rels, r.1 = p ∧ r.2.e ≠ ep P ℓ
    swap; exact (h []).weak fun σ n q _ => ⟨q, fun c => absurd c t⟩
    have l := both (f := fun s => (x s).2.1.ins.length) (by simpa [Rec.ins, hx] using two t)
    refine Sim.kinds (q := p) (m := (x false).2.1.ins.length) ⟨_, by rw [k.sh, List.getElem?_map, hx]; rfl, l⟩
      fun kv => (h kv).weak fun σ n q _ => ⟨q.1, fun _ e m => ?_⟩
    obtain ⟨-, a, -, b⟩ := q.1.1.link.ent p x e hx m
    rw [← q.2, ← b, List.map_map, ← l σ.s, a]; simp [Ask.get, Function.comp_def]
  intro kv
  let q0 := (x false).2.1
  let c0 := (q0.n + (P.of q0.ext).C - 1) / (P.of q0.ext).C
  choose old hold using classify (S := S) (rs := rs) (ω := ω) (B := B) (pl := pl) (cm := cm) (fee := fee)
    (ch := ch) (kv := kv) (n0 := c0) hP k O
  let X : Bool → Hon U T → Key → Id U := fun _ h κ =>
    match h.plans[p]? with | some e => rid ET e (ep P ℓ) fee κ | none => .r 0
  let I : Hid (Hon U T) (Id U) → Prop := fun σ => Inv P ET ω R B pl σ ∧ ∃ e, σ.h.plans[p]? = some e ∧
    Key.Ok (P.of e.q.ext) e.q.n = Key.Ok (P.of q0.ext) q0.n ∧ ∀ κ : Key, κ.Ok (P.of q0.ext) q0.n → match old κ with
      | some v => Val P ET ω σ.D σ.ans (rid ET e (ep P ℓ) fee κ) v | none => New σ.D (rid ET e (ep P ℓ) fee κ)
  have ex : ∀ σ (d : List (Key × Nat)), I σ → (∀ y ∈ d, y.1.Ok (P.of q0.ext) q0.n ∧ old y.1 = none) → ∀ z ∈
      d.map fun y => (X σ.s σ.h y.1, y.2), New σ.D z.1 ∧ z.1.Wf (· ∈ σ.h.plans) ∧ z.1.tag ∉ [Tag.key, .co, .pk, .ot] := by
    rintro σ d ⟨i, e, m, t, c⟩ g _ mz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 mz
    have := c _ (g y hy).1; rw [(g y hy).2] at this
    simp only [X, m]
    exact ⟨this, rid_wf (List.mem_of_getElem? m) (t ▸ (g y hy).1), rid_tag (t ▸ (g y hy).1)⟩
  have Sw : Shows ω tt I (Key.Ok (P.of q0.ext) q0.n) X old := by
    refine ⟨fun σ d n i g F κ ok => ?_⟩
    have ex := ex σ d i g
    obtain ⟨i, e, m, t, c⟩ := i
    have Y : Rd P S rs ω R sh o σ.s σ.π σ.h _ σ.ans n := ⟨hP, i.link, k, i.know.ext fun z a => (ex z a).2.2,
      mkCtx (i.know.ext fun z a => (ex z a).2.2).msk (fun z a => (List.mem_append.1 a).elim (fun a => (ex z a).2.1) (i.wf z)) F⟩
    have w : (rid ET e (ep P ℓ) fee κ).Wf (· ∈ σ.h.plans) := rid_wf (List.mem_of_getElem? m) (t ▸ ok)
    have c := c κ ok
    rw [show X σ.s σ.h κ = rid ET e (ep P ℓ) fee κ by simp only [X, m]]
    refine ⟨fun v a => ?_, fun a nk => ?_⟩ <;> rw [a] at c
    · exact Y.C.valw w (c.ext fun z a => (ex z a).1)
    refine Y.C.fresh w ?_ fun z mz q => ?_
    · generalize rid ET e (ep P ℓ) fee κ = z at *
      cases z <;> try exact Y.C.closed Tag.noConfusion
      have r := rc_wf (G := (· ∈ σ.h.plans)) (i := ‹_›) w.1
      refine Y.C.cm_closed (Y.C.fresh r.1 (Y.C.closed (by simp [r.2])) fun z mz q => ?_)
      have q := q.eq (.inl (by simp [r.2]))
      rcases List.mem_append.1 mz with a | a
      · exact (ex z a).2.2 (by simp [← q, r.2])
      · exact c.2 _ _ _ _ z.2 rfl (q ▸ a)
    · rcases List.mem_append.1 mz with a | a
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 a
        simp only [X, m] at q
        exact nk (List.mem_map.2 ⟨y, hy, (rid_inj (Y.nd (O _) m) (t ▸ ok) (t ▸ (g y hy).1)
          (Y.rid_eq (O _) m (t ▸ ok) (t ▸ (g y hy).1) q)).symm⟩)
      · exact c.1 z.2 ((i.inD Y (O _) m (t ▸ ok) a q).1 ▸ a)
  let eff : {W : Type} → List W → Eff W := fun A => ⟨q0.n, q0.vb, q0.id, q0.ext, q0.text.tail ++ B.m.getD p [], A⟩
  let As := fun s h => ((List.range c0).map Key.A).map fun κ => tt (X s h κ)
  let B' := fun (Y : Form) an tx => (⟨(List.range Y.eff.c).map (Y.inst (P.of Y.eff.ext) an) ++ B.v,
    (List.range Y.eff.c).map (fun j => (Y.eff.a j, j, tx)) ++ B.s, B.m⟩ : Box)
  refine Sim.mono (I' := After I (Key.Ok (P.of q0.ext) q0.n) X old []) (p' := fun s h => each shw (As s h) fun A =>
    each (fun p : T × T => do return (← shw p.1, ← shw p.2))
      ((List.range q0.n).map fun q => (tt (X s h (.tg q false)), tt (X s h (.tg q true)))) fun ps =>
    .shw (tt (X s h .cms)) fun c => .shw (anchorT P ch ℓ) fun an => .shw ((eff (As s h)).tx .h) fun tx =>
      K s (.form ⟨eff A, ℓ, ep P ℓ, ps, fee, c⟩ an) h (B' ⟨eff A, ℓ, ep P ℓ, ps, fee, c⟩ an tx)) ?_ ?_
  swap
  · intro σ n q F
    obtain ⟨e, m⟩ := q.1.1.link.ex hx
    have a := (q.1.1.link.ent p x e hx m).2.1
    obtain ⟨-, s1, s2, s3, s4, s5⟩ := sp σ.s
    have t : e.q.n = q0.n := by rw [a, get_n, s1]
    have tx : e.q.ext = q0.ext := q.1.1.link.ext k hx m
    refine ⟨.nil ⟨q.1.1, e, m, by rw [t, tx], fun κ ok => hold κ σ n e q F m (by rw [Req.c, t, tx]) (by rw [a]; exact hf _)
      (by rwa [t, tx])⟩, fun b u g => ?_⟩
    simp only [Pair.move, moveT, m]
    refine det σ n e q.1 F m _ _ _ _ _ _ _ ?_
    have e1 : e.eff P ET = { eff (As σ.s σ.h) with memo := q0.text.tail } := by
      simp only [eff, As, X, m, Entry.eff, Entry.plan, plan, Req.c, t, List.map_map, c0, q0, ← s2, ← s3, ← s4, ← s5]
      rw [show (x σ.s).2.1.ext = e.q.ext by rw [a]; rfl]; congr 1 <;> rw [a] <;> rfl
    have e2 : ((e.change P ET fee).tri .h).cm .h = tt (X σ.s σ.h .cms) := by
      have := q.1.1.link.c_pos hP k m
      simp only [X, m, Entry.change, eff_a e (show e.q.c (P.of e.q.ext) - 1 < e.q.c (P.of e.q.ext) by omega)]; rfl
    simp only [hv, and_true, if_pos f.1.1, e2, e1, show e.q.text.tail = q0.text.tail from congrArg Eff.memo e1, pairs_eq hP e _ fee, t]
    simp only [X, m] at g ⊢
    exact g
  refine Sw.all _ (by simp [Key.Ok, c0]) (List.nodup_range.map fun _ _ => Key.A.inj) fun A lA => ?_
  simp only [List.length_map, List.length_range] at lA
  have mA : ∀ y, y ∈ (((List.range c0).map Key.A).zip A).reverse ++ [] ↔ ∃ j, y.1 = .A j ∧ A[j]? = some y.2 := by
    intro y
    simp only [List.append_nil, List.mem_reverse, List.zip_map_left, List.mem_map, mem_zip_range lA]
    exact ⟨fun ⟨z, a, b⟩ => ⟨z.1, b ▸ rfl, b ▸ a⟩, fun ⟨j, a, b⟩ => ⟨(j, y.2), b, Prod.ext a.symm rfl⟩⟩
  refine Sw.pairs _ (fun q m b => ⟨List.mem_range.1 m, fun a => ?_⟩) List.nodup_range fun ps d lp md => ?_
  · obtain ⟨y, hy, a⟩ := List.mem_map.1 a; obtain ⟨j, b, -⟩ := (mA y).1 hy; cases a.symm.trans b
  rw [List.length_range] at lp
  simp only [mA, mem_zip_range lp] at md
  refine Sw.one (k := .cms) trivial (fun a => ?_) fun c => ?_
  · obtain ⟨y, hy, a⟩ := List.mem_map.1 a
    rcases (md y).1 hy with ⟨j, b, -⟩ | ⟨z, -, rfl | rfl⟩ <;> simp_all
  let Y : Form := ⟨eff A, ℓ, ep P ℓ, ps, fee, c⟩
  have mw : ∀ κ : Key, κ.Ok (P.of q0.ext) q0.n → (κ, word Y κ) ∈ (Key.cms, c) :: d := by
    intro κ ok
    cases κ with
    | cms => exact .head _
    | A j =>
      have : j < A.length := lA ▸ ok
      exact .tail _ ((md _).2 (.inl ⟨j, rfl, by simp [word, Y, eff, Eff.a, List.getD, this]⟩))
    | tg q b =>
      have : q < ps.length := lp ▸ ok
      exact .tail _ ((md _).2 (.inr ⟨(q, ps[q]), by simp, by cases b <;> simp [word, Y, List.getD, this]⟩))
  let an := M.an (tab P) (Hω ω) ch ℓ
  let tx := (eff A).tx fun t a => ω (.call t a)
  have k' : RecOk P (R.after (.release p ch ℓ fee) (.form Y an)) sh o :=
    ⟨k.names, k.shape, k.opd, List.forall_mem_cons.2 ⟨⟨x, hx, hf,
      ⟨(sp false).1.1, (sp false).1.2.1, lp, lA, (sp false).1.2.2.1⟩, rfl⟩, k.rel⟩, k.lst, k.sh, k.o⟩
  refine Sim.weak (I' := Inv P ET ω (R.after (.release p ch ℓ fee) (.form Y an)) (B' Y an tx) pl) ?_ ?_
  · refine Sim.old (v := an) (fun σ n i F => (i.rd hP k' F).C.anchor _ _) (Sim.old (v := tx) (fun σ n i F => ?_)
      (ih (.form Y an) _ sh o pl k'))
    have Z := i.rd hP k' F
    obtain ⟨e, m, t, -⟩ := i.link.rel k' (r := (p, Y)) (.head _)
    refine Z.C.pub (by simp) ?_
    have : (As σ.s σ.h).map n = A.map .w := by
      apply List.ext_getElem (by simp [As, lA]); intro j h1 h2
      rw [List.length_map] at h2
      have := i.relw Z (r := (p, Y)) (k := .A j) (.head _) m (by rw [← t, ← i.link.relx k' (r := (p, Y)) (.head _) m]; exact lt_of_lt_of_eq h2 lA)
      simpa [As, X, show σ.h.plans[p]? = _ from m, word, Y, eff, Eff.a, List.getD, h2] using this
    simp [Eff.args, eff, nats, this, cast_w, Z.C.w, Function.comp_def]
  · rintro _ n ⟨a, σ, i, rfl⟩ -
    have ex := ex σ (((Key.cms, c) :: d).filter (old ·.1 = none)) i fun y m => by
      rw [List.mem_filter] at m; exact ⟨(a y m.1).1, by simpa using m.2⟩
    obtain ⟨i, e, m, t, cl⟩ := i
    have W := i.know.ext fun z a => (ex z a).2.2
    refine ⟨⟨i.link.1, i.link.2, i.link.3, i.link.4, i.link.5⟩,
      fun z a => (List.mem_append.1 a).elim (fun a => (ex z a).2.1) (i.wf z), ⟨W.1, W.2, W.3, W.4, W.5, W.6⟩,
      fun z mz => ?_, fun r hr e' m' κ ok => ?_, fun z mz => ?_, i.plc⟩
    · rcases List.mem_append.1 mz with b | b
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 b
        exact .inr (.inr (.inl ⟨(p, Y), .head _, e, m, y.1, t ▸ (a y (List.mem_filter.1 hy).1).1, by simp only [X, m]; rfl⟩))
      · exact (i.src z b).imp_right (.imp_right (.imp_left fun ⟨r, hr, g⟩ => ⟨r, .tail _ hr, g⟩))
    · rcases List.mem_cons.1 hr with rfl | hr
      swap; exact (i.rel r hr e' m' κ ok).ext fun z a => (ex z a).1
      cases m.symm.trans m'
      have cl := cl κ (t ▸ ok); have mw := mw κ (t ▸ ok)
      cases g : old κ with
      | some v => rw [g] at cl; cases (a _ mw).2 v g; exact cl.ext fun z a => (ex z a).1
      | none => exact .inl (List.mem_append_left _ (List.mem_map.2
          ⟨_, List.mem_filter.2 ⟨mw, by simp [g]⟩, by simp only [X, m]; rfl⟩))
    · rcases List.mem_append.1 mz with b | b
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 b
        exact .inl ⟨(p, Y), .head _, j, List.mem_range.1 hj, rfl⟩
      · exact (i.box z b).imp_left fun ⟨r, hr, g⟩ => ⟨r, .tail _ hr, g⟩
end PrunedLedger
