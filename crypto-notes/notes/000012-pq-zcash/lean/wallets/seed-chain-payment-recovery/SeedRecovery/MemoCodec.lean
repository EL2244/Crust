import SeedRecovery.LedgerInterface
/-! The memo codec, boxes, and what Check tested. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe.SeedWalletLaws
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet LedgerRules.ChainCircuits.SeedWallet.Ver List
variable {W β γ : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : Ver W} {B : Bs W β γ}
theorem vch_flat {α} : ∀ ls : List (List α), vch (ls.map length) ls.flatten = ls
  | [] => rfl
  | l :: ls => by rw [map_cons, flatten_cons, vch, take_left' rfl, drop_left' rfl, vch_flat ls]
theorem vch_map {α δ} (f : δ → List α) (es : List δ) {ns} (h : ns = es.map fun e => (f e).length) {r e} (m : es[r]? = some e) :
    (vch ns (es.flatMap f)).getD r [] = f e := by
  have := vch_flat (es.map f); rw [map_map] at this
  rw [h, flatMap_def]; erw [this]; simp [m]
theorem len_flat {α δ} (f : δ → List α) (p : δ → Bool) (k : Nat) : ∀ es : List δ, (∀ e ∈ es, (f e).length = (p e).toNat * k) →
    (es.flatMap f).length = (es.map p).count true * k
  | [], _ => by simp
  | e :: es, h => by
    rw [flatMap_cons, length_append, len_flat f p k es fun x m => h x (.tail _ m), h e (.head _), map_cons, count_cons]
    cases p e <;> simp [Nat.add_mul, Nat.add_comm]
variable (X) in
def WF (e : Ent W) : Prop := e.box.length = 1 + X.t ∧ e.part.length = e.d.isSome.toNat * (4 + X.len)
theorem put_get (num : NumInj o) {rc es} (l : rc.length = 2) (w : ∀ e ∈ es, WF X e) : X.shape o es.length (X.put o rc es) = true ∧
    X.seg o es.length (X.put o rc es) 4 = rc ∧ ∀ r e, es[r]? = some e → X.ent o es.length (X.put o rc es) r = e := by
  have ty : tys o es.length (X.put o rc es) = es.map (·.d.isSome) := by
    simp only [tys, put, flatten_cons, singleton_append, drop_one, tail_cons]
    rw [take_left' (by simp), map_map]
    refine map_congr_left fun e _ => ?_
    cases h : e.d.isSome <;> simp [h]
    exact fun q => absurd (num 0 1 (by decide) (by decide) q) (by decide)
  have a := len_flat (fun e : Ent W => [e.n, e.o]) (fun _ => true) 2 es fun _ _ => rfl
  have b := len_flat (fun e : Ent W => e.d.toList) (·.d.isSome) 1 es fun e _ => by cases e.d <;> rfl
  have c := len_flat (fun e : Ent W => e.box) (fun _ => true) (1 + X.t) es fun e m => by simp [(w e m).1]
  have d := len_flat (fun e : Ent W => e.part) (·.d.isSome) (4 + X.len) es fun e m => (w e m).2
  simp only [map_const', count_replicate_self, Nat.mul_one] at a b c
  have sz : X.sizes o es.length (X.put o rc es) = [[X.par], es.map (fun e => o.num e.d.isSome.toNat), es.flatMap (fun e => [e.n, e.o]),
      es.flatMap (·.d.toList), rc, es.flatMap (·.box), es.flatMap (·.part)].map length := by
    simp only [sizes, ty, map_cons, map_nil, a, b, c, d, l, length_map, length_singleton, Nat.mul_comm 2]
  have sg : ∀ k, X.seg o es.length (X.put o rc es) k = [[X.par], es.map (fun e => o.num e.d.isSome.toNat), es.flatMap (fun e => [e.n, e.o]),
      es.flatMap (·.d.toList), rc, es.flatMap (·.box), es.flatMap (·.part)].getD k [] := fun k => by rw [seg, sz, put, vch_flat]
  refine ⟨?_, sg 4, fun r e m => ?_⟩
  · rw [shape, sz, ← length_flatten]; simp [put]
  · simp only [ent, tg, sg, ty, getD_cons_succ, getD_cons_zero, map_map, Function.comp_def]
    rw [vch_map _ es (by simp) m, vch_map _ es (map_congr_left fun e _ => by cases h : e.d <;> simp) m,
      vch_map _ es (by rw [← map_const']; exact map_congr_left fun e m => (w e m).1.symm) m, vch_map _ es (map_congr_left fun e m => (w e m).2.symm) m]
    obtain ⟨⟨_, _, _ | _⟩, _, _⟩ := e <;> rfl
@[simp] theorem mask_len {r ks l} : (X.mask o r ks l).length = l.length := length_mapIdx
theorem gd {p : Prop} [Decidable p] {u} : (guard p : Option Unit) = some u ↔ p := by unfold guard; split <;> simp [*]
theorem mapM_get {α δ} {f : α → Option δ} : ∀ {l : List α} {m}, l.mapM f = some m → m.length = l.length ∧ ∀ (i : Nat) x, l[i]? = some x → ∃ y, m[i]? = some y ∧ f x = some y
  | [], m, h => by cases h; simp
  | a :: l, m, h => by
    simp only [mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, e, k, g, rfl⟩ := h; obtain ⟨u, v⟩ := mapM_get g
    exact ⟨by simp [u], fun i x => by cases i; exact fun q => ⟨y, rfl, Option.some.inj q ▸ e⟩; exact v _ x⟩
variable (L : Law o P X)
include L
theorem mask_mask {r ks l} : X.mask o r ks (X.mask o r ks l) = l := by
  simp only [mask, mapIdx_mapIdx, Function.comp_def, L.xor]; exact ext_getElem (by simp) (by simp)
theorem get_put {v : U} (h : v ≤ P.MAX) : X.getV (putV o v) = v := by
  have := L.max; have := UInt64.le_iff_toNat_le.1 h
  rw [getV, putV, L.un _ (by omega), Nat.mod_mod, Nat.mod_eq_of_lt (by omega), UInt64.ofNat_toNat]
theorem opn_box {pk fp ch tx} {n : Note W} (e : n = X.note o pk fp ch n.psi n.v (X.ht o tx)) (p : X.v0 ≤ n.v) (h : n.v ≤ P.MAX) :
    X.opn o pk fp ch (X.box o ch n tx) (n.cm o, n.psi) = some (n, tx) := by
  simp only [Ver.opn, Ver.box, mask_mask L, get_put L h, ← e, p, decide_true, Bool.or_true, beq_self_eq_true, Bool.and_self, ite_true]
theorem opn_some {pk fp ch bx g n} (h : X.opn o pk fp ch bx g = some n) :
    n.1 = X.note o pk fp ch n.1.psi n.1.v (X.ht o n.2) ∧ (n.1.cm o, n.1.psi) = g ∧ X.v0 ≤ n.1.v := by
  unfold Ver.opn at h; split at h; swap; cases h
  simp only [L.on, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨⟨a, b⟩, rfl⟩ := h; exact ⟨rfl, Prod.ext b rfl, a⟩
omit L in
variable (o P Hs X B) in
/-- cell r of a checked request: no payee, or one -/
def CellOk (au vr : W) (q : SReq W) (R : W) (x : Cell W) (y : Option (Pay W γ)) (r : Nat) (e : Ent W × List (Line W)) : Prop :=
  let A := q.hd.As.getD r (zero o); let w := X.nonce o q.hd.branch q.hd.till q.hd.As.length A
  ((outsOfCell x).filter (!isVoid o ·) = [] ∧ e.2 = [] ∧ e.1 = ⟨⟨(X.blank o (X.chg o vr) A).1, X.oT o vr (X.blank o (X.chg o vr) A).1 (w false), none⟩, (X.blank o (X.chg o vr) A).2, []⟩) ∨
  ∃ p n, y = some p ∧ (outsOfCell x).filter (!isVoid o ·) = [n] ∧ X.payOk o P Hs B au vr q R n p = true ∧ e.1 = X.payE o vr (w p.isFat) A n p ∧
    e.2 = [⟨r, n, (Pay.face o X vr n.psi p).2.1, (Pay.face o X vr n.psi p).2.2.1, (Pay.face o X vr n.psi p).2.2.2, e.1.d.isSome⟩]
theorem cellE_ok {au vr q R x y r e} (h : X.cellE o P Hs B au vr q R ((x, y), r) = some e) : CellOk o P Hs X B au vr q R x y r e := by
  unfold cellE at h; dsimp only at h; split at h
  · simp only [L.on, Bool.false_or, List.isEmpty_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨a, rfl⟩ := h; exact .inl ⟨a, rfl, rfl⟩
  · next p n e1 =>
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨a, rfl⟩ := h; exact .inr ⟨p, n, rfl, e1, a, rfl, rfl⟩
  · cases h
omit L in
variable (o P Hs X B) in
structure PayOk (au vr : W) (q : SReq W) (R : W) (n : Note W) (y : Pay W γ) (f : W × W × W × List W) : Prop where
  nt : n = X.note o f.1 (X.fp o f.1 f.2.1) f.2.2.1 n.psi n.v (X.ht o f.2.2.2)
  pk : n.pk ≠ zero o
  pos : X.v0 ≤ n.v
  t : f.2.2.2.length = X.t
  fat : ∀ s i tx, y = .fat s i tx → X.ok s.ek = true ∧ s.es.length = X.V ∧ s.ts.length = X.V ∧ i < X.V
  thin : ∀ pk hr ch z tx, y = .thin pk hr ch z tx → ∃ t, B.shows z.g R ((X.note o pk (X.fp o pk hr) ch z.psi z.v z.ht).cm o) (paNf o P Hs au vr z) = some t ∧
    ends P q (t + X.Lam) = true
theorem pay_ok {au vr q R n y} (h : X.payOk o P Hs B au vr q R n y = true) : PayOk o P Hs X B au vr q R n y (Pay.face o X vr n.psi y) := by
  simp only [payOk, L.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := h
  refine ⟨a, b, c, d, ?_, ?_⟩
  · rintro s i tx rfl; simpa [and_assoc] using e
  · rintro pk hr ch z tx rfl; simpa [parent, L.on, Option.any_eq_true, Pay.face] using e
theorem CellOk.wf {au vr q R x y r e} (h : CellOk o P Hs X B au vr q R x y r e) : WF X e.1 ∧
    e.1.o = X.oT o vr e.1.n (X.nonce o q.hd.branch q.hd.till q.hd.As.length (q.hd.As.getD r (zero o)) e.1.d.isSome) := by
  obtain ⟨_, _, h⟩ | ⟨p, n, _, _, k, h, _⟩ := h <;> rw [h]
  · exact ⟨⟨by simp [blank], by simp⟩, rfl⟩
  · have k := pay_ok L k; have t := k.t
    cases p with
    | fat s i tx => exact ⟨⟨by simp only [Pay.face] at t; simp [payE, Ver.box, t, Nat.add_comm], by simp [payE, L.len _ _ (k.fat _ _ _ rfl).1]; omega⟩, rfl⟩
    | thin => exact ⟨⟨by simp only [Pay.face] at t; simp [payE, Ver.box, t, Nat.add_comm], by simp [payE]⟩, rfl⟩
omit L in
variable (o P Hs X B) in
/-- what Check gives, read back through the parser -/
structure Chk (au vr : W) (q : SReq W) (ev : Evd W β γ) (ls : List (Line W)) : Prop where
  lo : q.lo = 0
  c : q.cells.length = q.hd.As.length
  opn : B.opn ev.b q ev.X = true
  n : q.hd.n.toNat = X.C * q.hd.As.length
  till : q.hd.till ≠ 0
  fit : X.fit q.hd.branch q.hd.till = true
  shape : X.shape o q.hd.As.length q.hd.memo = true
  fee : ∃ n, q.chg o P = some n ∧ n = X.feeN o P au vr ev.z n.psi n.v ∧ X.seg o q.hd.As.length q.hd.memo 4 = X.rcd o (X.chg o vr) n.psi [putV o n.v, ev.z]
  cell : ∀ r x, q.cells[r]? = some x → x.blinds.length = X.C ∧ ∃ y l, (x, y) ∈ q.cells.zip ev.ys ∧ l ⊆ ls ∧
    CellOk o P Hs X B au vr q ev.X x y r (X.ent o q.hd.As.length q.hd.memo r, l)
  line : ∀ a ∈ ls, ∃ r x y, q.cells[r]? = some x ∧ (x, y) ∈ q.cells.zip ev.ys ∧ CellOk o P Hs X B au vr q ev.X x y r (X.ent o q.hd.As.length q.hd.memo r, [a])
theorem check_ok (num : NumInj o) {au vr q ev ls} (h : X.check o P Hs B au vr q ev = some ls) : Chk o P Hs X B au vr q ev ls := by
  simp only [check, L.on, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, Option.pure_def, Option.some.injEq, Bool.false_or, Bool.and_eq_true,
    beq_iff_eq, all_eq_true] at h
  obtain ⟨n, en, es, ee, _, ⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, _⟩, d⟩, e⟩, tl⟩, f⟩, g⟩, i⟩, j⟩, rfl⟩ := h
  obtain ⟨l1, l2⟩ := mapM_get ee
  have ln : es.length = q.cells.length := by simp [l1, d]
  have k : ∀ r x, q.cells[r]? = some x → ∃ y u, (x, y) ∈ q.cells.zip ev.ys ∧ es[r]? = some u ∧ CellOk o P Hs X B au vr q ev.X x y r u := fun r x m => by
    have lt := (List.getElem?_eq_some_iff.1 m).1
    have z : (q.cells.zip ev.ys)[r]? = some (x, ev.ys[r]) := getElem?_zip_eq_some.2 ⟨m, getElem?_eq_getElem _⟩
    obtain ⟨u, p, s⟩ := l2 r ((x, ev.ys[r]), r) (by simp [getElem?_zipIdx, z])
    exact ⟨_, u, mem_of_getElem? z, p, cellE_ok L s⟩
  have k' : ∀ r u, es[r]? = some u → ∃ x y, q.cells[r]? = some x ∧ (x, y) ∈ q.cells.zip ev.ys ∧ CellOk o P Hs X B au vr q ev.X x y r u := fun r u m => by
    have m' := getElem?_eq_getElem (ln ▸ (List.getElem?_eq_some_iff.1 m).1)
    obtain ⟨y, v, s, t, w⟩ := k r _ m'; cases m.symm.trans t; exact ⟨_, y, m', s, w⟩
  obtain ⟨p1, p2, p3⟩ := put_get (X := X) num (rc := X.rcd o (X.chg o vr) n.psi [putV o n.v, ev.z]) (es := es.map (·.1)) (by simp [rcd]) fun e m => by
    obtain ⟨u, mu, rfl⟩ := mem_map.1 m; obtain ⟨r, er⟩ := getElem?_of_mem mu; obtain ⟨_, _, _, _, w⟩ := k' r u er; exact (w.wf L).1
  rw [← j, length_map, ln, b] at p1 p2 p3
  have p3 : ∀ r u, es[r]? = some u → X.ent o q.hd.As.length q.hd.memo r = u.1 := fun r u m => p3 r _ (by simp [m])
  refine ⟨a, b, e, b ▸ f, fit_till tl, tl, p1, ⟨n, en, i, p2⟩, fun r x m => ⟨g x (mem_of_getElem? m), ?_⟩, fun a m => ?_⟩
  · obtain ⟨y, u, s, t, w⟩ := k r x m
    exact ⟨y, u.2, s, fun _ z => mem_flatMap.2 ⟨u, mem_of_getElem? t, z⟩, p3 r u t ▸ w⟩
  · obtain ⟨u, mu, ma⟩ := mem_flatMap.1 m; obtain ⟨r, er⟩ := getElem?_of_mem mu; obtain ⟨x, y, s, t, w⟩ := k' r u er
    refine ⟨r, x, y, s, t, p3 r u er ▸ ?_⟩
    have : u.2 = [a] := by
      obtain ⟨_, z, _⟩ | ⟨_, _, _, _, _, _, z⟩ := w <;> rw [z] at ma ⊢
      · cases ma
      · rw [mem_singleton.1 ma]
    exact this ▸ w
end LedgerRules.Safe.SeedWalletLaws
