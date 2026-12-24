import SlhRegistry.RegistryTests
import LedgerRules.RegistryWideSteps
import SlhRegistry.RowPredEnd
/-! The SLH-DSA registry, the pool's ids but val: rows give the frame, and true steps that are FUNCTIONS of the assignment. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.SlhRegistry
variable [S : CompiledCircuits.SlhRegistry.Shp]
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits.FrameRows CompiledCircuits.MaskedVerifierText List Leaf
open CompiledCircuits.Cfg (Asg Lg)
set_option autoImplicit false
variable (c : CompiledCircuits.Cfg) (b : ℕ → ByteArray) (d : AdP) (o : LedgerRules.Ops W4)
def kidR (i : ℕ) (w : Asg) (j : ℕ) : W4 := decW (d4 (fun n => CompiledCircuits.ev w ((d.f i).2.var (1000 * j + n))) 6)
def pin (w : Asg) := (cutQuad c.P false true c.dQuad c.m c.K).inp (wit d.q.p.2 decW w)
def stP (i : ℕ) (w : Asg) : List (StStep W4) := let v := wit (d.a i).2 decW w; let r := kidR d i w; let P := c.P; let u := fun j => wit (d.part i j).2 decW w; let k := (kids i).length
  if i = 5 then [.baseStep (.v (pin c d w).1 (pin c d w).2)] else if i = 6 then [.baseStep (.n mg [r 1, r 2] (mgW P v))] else if i = 7 then [.baseStep (.n (mv (S.mw + 1) true) [r 1] (mvW P v (S.mw + 1)))]
  else if i = 11 then [.r (o.H DomainTagNumber.it [v.w 5, v.w 6]) (rlW P v c.d S.one) (RowPred.runA (val o) (sh v (P.lgE + 43)) c.d 1 [8]).2]
  else if i = 8 ∨ i = 9 then [.g (gw v c.d (i = 9) (if decide (i = 9) then v.w 2 else zero o) (os c i)) (RowPred.runA (val o) v c.d 1 (os c i)).2]
  else if i = 16 ∨ i = 17 then wSt o P k (wm i) S.sn S.sd r (decW (mapD w (c4 (d.part i 0) 0))) u (fun j => u (k + 2 + j)) (u 0) (u (k + 1)) else []
/-- the opening of each row word; the rows of pay's child -/
def calP (T : ℕ → ℕ → UInt64) (i : ℕ) (w : Asg) : List (Call W4) := let v := wit (d.a i).2 decW w
  (os c i).map (fun j => (1033, [v.w j, v.w (j + 2)])) ++ if i = 5 then rowsC o c.dQuad (rowsT c d.q T w) else []
/-- what is read off a table of sl: key word, message word, the call, the signature string -/
def kw (w : Asg) : W4 := decW (d4 (RowChecker.blk w 1023) 168)
def mw (w : Asg) : W4 := decW (d4 (RowChecker.blk w 1023) 172)
def rwC (w : Asg) : Call W4 := (1033, [kw w, mw w])
def bitW (x : W4) : SlhRows.B := SlhRows.un (encW x).l
def sigU (w : Asg) : SlhRows.B := ((outS c b d).map (·.sig (up w))).getD []
/-- id word, and the ids that a child slot may show -/
def Ids (x : Ob) : Prop := x.2 173 = x.1.g.id ∧ ∀ j ∈ x.1.g.ks, x.σ j 0 ∈ x.1.g.ids.getD (j / 1000 - 1) []
variable {c b d o} {i : ℕ} {w : Asg} {p : Bool} {ca : ℕ → Bool}
theorem cut_eq (two : c.two = 0) (ts : c.ts = 1) : let u := cutQuad c.P false true c.dQuad c.m c.K; c.cut.R = u.R ∧ c.cut.inn = u.inn := by cases c; cases two; cases ts; exact ⟨rfl, rfl⟩
theorem satW (r : Rows b d.xb i w) (n : wide i = true) : SatT RealLg (tabW b d i) (ob c b d.f p (i, w)) := ⟨r.1, r.2.1, fun _ m => by
  obtain ⟨q, u, rfl⟩ := Array.mem_map.1 m
  refine (if_pos n).mp r.2.2 q ?_
  simp only [tableF, tableC, List.mem_toArray, List.mem_cons, List.mem_flatMap, List.mem_filter] at u ⊢; exact u.imp_right fun ⟨⟨a, p, q⟩, _⟩ => ⟨a, p.1, q⟩⟩
attribute [local irreducible] CompiledCircuits.check FrameRows.check checkK wideC tabW shOk txOk appOk glueC kA kT trap tableC index in
theorem frame0 (t : oneOk c b d ca i = true) (r : Rows b d.xb i w) (e : i ≠ 14) : Ids (ob c b d.f p (i, w)) ∧ (4 < i → Frm (ob c b d.f p (i, w)) (kn i)) ∧ (i < 5 → FrameRows.check (fr c i) (b i) (cap i) (d.f i).1 (d.f i).2 = true) := by
  replace t := (Bool.and_eq_true_iff.1 t).2; have l : 16 < hn i := by unfold hn; rw [if_neg e]; split_ifs; exacts [S.ok.1.1, S.ok.2.2.2.2.2.2.2, S.ok.1.2]
  cases n : wide i <;> simp only [n, e, Bool.false_eq_true, ite_true, ite_false] at t
  · replace t := (Bool.and_eq_true_iff.1 t).1; have s := r.sat (c := c) (f := d.f) (p := p) n; unfold frOk at t; split at t
    · have z := frame_rows real_graph s.1 s.2.1 s.2.2 t; exact ⟨⟨z.2.1, fun j m => (z.2.2.2.2.2.2.1 j m).2.2⟩, by omega, fun _ => t⟩
    · have z := frame_rowsK real_graph s.1 s.2.1 s.2.2 t; exact ⟨⟨z.2.1, fun j m => (z.2.2.2.2.2.2.1 j m).2.2⟩, fun _ => frm real_graph s t l, by omega⟩
  · replace t := (Bool.and_eq_true_iff.1 t).1; have s := satW (c := c) (p := p) r n; have z := frmW real_graph s t l
    exact ⟨⟨idW real_graph s t, z.2⟩, fun _ => z.1, fun _ => by simp only [wide, decide_eq_true_eq] at n; omega⟩
theorem RowsS.of (r : RowsS b d.xb i w) (e : i ≠ 14) : Rows b d.xb i w := (if_neg e).mp r
attribute [local irreducible] CompiledCircuits.check tabL index shOk txOk kA kT trap outS SlhRows.wf in
theorem leafP (t : oneOk c b d ca 14 = true) (r : RowsS b d.xb 14 w) : let x := ob c b d.f p (14, w); d4 w 169 = kx (fV realC) 0 10 (x.σ 0) kA ∧ w 173 = 14#64 ∧ (pc (d.f 14)).map w = (d4 (x.σ 0) 6).l := by
  intro x; have t : slOk c b d = true := (Bool.and_eq_true_iff.1 t).2; have s : SatT RealLg (tabL b) x := r.1
  exact pl_rows real_graph s (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 t).1).1
attribute [local irreducible] hashT CompiledCircuits.check tabL index shOk txOk SlhRows.wf SlhRows.check SlhRows.verify SlhRows.RegH SlhRows.Out.sig glueC realC in
/-- the root is H_1033(key, message), and FIPS 205 slh_verify accepts the string read off the table -/
theorem leafSl {n pk Kp} (t : oneOk c b d ca 14 = true) (r : RowsS b d.xb 14 w) : let o := (c.instQ n pk Kp).o; decW (d4 ((ob c b d.f p (14, w)).σ 0) 6) = LedgerRules.RecursiveRows.hc o (rwC w) ∧ SlhRows.verify (bitW (mw w)) (sigU c b d w) SlhRows.ctx0 (bitW (kw w)) = true := by
  intro o; have e := (leafP (p := p) t r).2.2; have t : slOk c b d = true := (Bool.and_eq_true_iff.1 t).2
  simp only [slOk, Bool.and_eq_true, decide_eq_true_eq] at t; obtain ⟨x, u⟩ := Option.isSome_iff_exists.1 t.2.2; obtain ⟨r1, r2, r3⟩ := r
  have v := (SlhRows.rows_verify u (SlhRows.env_sat _ r2.1 r2.2.1 r2.2.2)).words; simp (disch := omega) only [SlhRows.env, r3] at v
  refine ⟨?_, by rw [sigU, u]; exact v.2⟩
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := v.1
  obtain ⟨hi, g, -⟩ := (r1.2.1 1023 S.ok.2.2.2.2.2.2.1.1).1 (by rw [RowChecker.blk, v1]; rfl)
  have g := congrArg (·.1) (real_graph _ _ _ _ _ _ _ g)
  rw [show RowChecker.blk w 1023 166 = _ from v0, show RowChecker.blk w 1023 167 = _ from v1, show d4 (RowChecker.blk w 1023) 176 = c.cv 1033 from D.ext v2 v3 v4 v5, Cfg.cv, if_neg (by omega), cvK, if_neg (by unfold mid; omega)] at g
  rw [t.1.2] at e; simp only [range'_succ, range'_zero, map_cons, map_nil, D.l, cons.injEq] at e
  rw [show d4 _ 6 = d4 (RowChecker.blk w 1023) 184 from D.ext e.1.symm e.2.1.symm e.2.2.1.symm e.2.2.2.1.symm, rwC, LedgerRules.RecursiveRows.hc, show o.H 1033 _ = hashT c.nt c.chid 1033 _ from (opsQuad_other _ _ _ _ (by omega) _).trans rfl, hashT_short _ _ (cons_ne_nil _ _) (by simp)]
  exact (congrArg decW g.symm).trans (fV_cmp 0 64 10 _ _ _ (by decide))
attribute [local irreducible] frOk shOk txOk in
/-- fw passes its child's root on -/
theorem wrapP (t : oneOk c b d ca 13 = true) (k : Frm (ob c b d.f p (13, w)) (kn 13)) : let x := ob c b d.f p (13, w); d4 (x.σ 0) 300 = d4 (x.σ 1000) 6 := by
  intro x; have q : x.1.F.take 4 = (x.1.F.drop 4).take 4 := of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 t).2).2
  have e := congrArg (fun l => grp (l.map x.2)) q
  simp only [x, List.map_take, List.map_drop, k.2.2] at e
  exact (List.cons.inj e).1
theorem frame (t : oneOk c b d ca i = true) (r : RowsS b d.xb i w) : Ids (ob c b d.f p (i, w)) ∧ (4 < i → i ≠ 14 → Frm (ob c b d.f p (i, w)) (kn i)) ∧ (i < 5 → FrameRows.check (fr c i) (b i) (cap i) (d.f i).1 (d.f i).2 = true) := by
  by_cases e : i = 14
  · subst e; exact ⟨⟨(leafP (p := p) t r).2.1, nofun⟩, fun _ n => (n rfl).elim, nofun⟩
  · have := frame0 (p := p) t (r.of e) e; exact ⟨this.1, fun l _ => this.2.1 l, this.2.2⟩
theorem Ids.kind {Q : K → Prop} (h : Ids (ob c b d.f p (i, w))) (n : ℕ) (l : n < (kids i).length) (e : ∀ y ∈ (kids i).getD n [], Q (.ofNat 64 y)) : Q ((ob c b d.f p (i, w)).σ (1000 * n + 1000) 0) := by
  have := h.2 (1000 * n + 1000) (mem_map.2 ⟨n, by simpa [ob, fr, FrameRows.Cfg.kids] using l, rfl⟩)
  simp only [ob, fr, show (1000 * n + 1000) / 1000 - 1 = n by omega, getD_eq_getElem?_getD, getElem?_map, getElem?_eq_getElem l, Option.map_some, Option.getD_some] at this e
  obtain ⟨y, m, q⟩ := mem_map.1 this; exact q ▸ e y m
theorem Ids.all (h : Ids (ob c b d.f p (i, w))) (e : ∀ l ∈ kids i, ∀ y ∈ l, nr (.ofNat 64 y)) (_ : p = true) : ∀ o ∈ (ob c b d.f p (i, w)).1.g.ks, nr ((ob c b d.f p (i, w)).σ o 0) := forall_mem_map.2 fun n m =>
  have l : n < (kids i).length := by simpa [ob, fr, FrameRows.Cfg.kids] using m
  h.kind (Q := nr) n l (e _ (by rw [getD_eq_getElem?_getD, getElem?_eq_getElem l]; exact getElem_mem l))
variable (c b d o i w) in
/-- each row word is the root in a child slot that shows id 13 -/
def Slots : Prop := let x := ob c b d.f true (i, w); let v := wit (d.a i).2 decW w
  ∀ j ∈ os c i, ∃ n ∈ x.1.g.ks, x.σ n 0 = 13#64 ∧ decW (d4 (x.σ n) 6) = o.H 1033 [v.w j, v.w (j + 2)]
variable {I : Inst} (cv : c.cv = I.cv) {D : List (Call W4)} {T : ℕ → ℕ → UInt64}
include cv
attribute [local irreducible] CompiledCircuits.check Rel.checkCL Rel.checkC Rel.checkD frOk wideC tabW shOk txOk glueC kA kT trap HiddenChild.checkAsk HiddenChild.okAll CompiledPolyTest.omOk wSt calP FrameRows.Frm in
theorem appP (two : c.two = 0) (ts : c.ts = 1) (m : i ∈ [5, 6, 7, 65, 8, 9, 11, 16, 17, 18, 19]) (t : oneOk c b d ca i = true) (r : Rows b d.xb i w) (k : calP c d I.o T i w ⊆ D) :
    (AppStep I c.P (CachedHistory.outQuad c.P true c.dQuad c.m) c.d (ob c b d.f true (i, w)) (stP c d I.o i w) ∧ Slots c b d I.o i w) ∧ (i = 5 → c.cut.inn I.o (c.cut.R.port (val I.o) (wit d.q.p.2 decW w)) (rowsT c d.q T w) →
      CachedHistory.Kid I.o c.P true c.dQuad D (pin c d w).2.hr ((pin c d w).2.hist.take c.m) false) := by
  have f := frame0 (p := true) t r (by simp only [mem_cons, not_mem_nil, or_false] at m; omega); have h := f.1; replace f := f.2.1 (by simp only [mem_cons, not_mem_nil, or_false] at m; omega); replace t := (Bool.and_eq_true_iff.1 t).2
  have s := r.sat (c := c) (f := d.f) (p := true); have s' := satW (c := c) (p := true) r; have F := f; unfold FrameRows.Frm at F; replace F := F.2.2
  simp only [mem_cons, not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [wide, appOk, wideOk, okQ, Cfg.checkQ, cv, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.reduceLT, ite_true, ite_false, Bool.and_eq_true, decide_eq_true_eq, or_self, or_true, true_or, and_true, and_false, false_and, and_self, le_refl, lt_self_iff_false] at t
  · rw [(cut_eq two ts).1] at t ⊢; rw [(cut_eq two ts).2]; have z := pay_app2 (sg := tt) (lk := ff) (rr := ff) (d := c.d) (alg := 1) real_graph (s rfl) f c.vt_nat t.2.1.1.1.1.1.2 t.2.2
    exact ⟨⟨z.1.toStep fun _ => nofun, nofun⟩, fun _ u => z.2 _ _ u fun _ q => k (by unfold calP; exact mem_append_right _ q)⟩
  · obtain ⟨rs, e, y⟩ := mg_ok (relC_sound real_graph I.real (s rfl).1 (s rfl).2.1 (s rfl).2.2 (mg_nat _) t.2)
    rw [map_append, map_take, map_take, map_drop] at e; erw [F] at e; cases (cons.inj e).2; exact ⟨⟨(nodePub rfl y e).toStep (h.all (by simp only [kids]; decide)), nofun⟩, nofun⟩
  · obtain ⟨rs, e, y⟩ := mv_ok (relC_sound real_graph I.real (s rfl).1 (s rfl).2.1 (s rfl).2.2 (mv_nat _ _) t.2)
    rw [map_take] at e; erw [F] at e; cases (cons.inj e).2; exact ⟨⟨(nodePub rfl y e).toStep (h.all (by simp only [kids]; decide)), nofun⟩, nofun⟩
  · exact ⟨⟨(seal_app2 f rfl rfl t.2).toStep (h.all (by simp only [kids]; decide)), nofun⟩, nofun⟩
  · have u := relD real_graph (RowPred.g_nat _ _ _ _) (s rfl) t.2.1
    have e := (RowPred.g_ok (P := c.P) (Hs := c.Hs) (sg := tt) (lk := ff) (rr := ff) u (kn := []) nofun).2
    rw [show map _ (d.a _).1.port = _ from t.2.2, map_append, map_take, map_take, map_drop] at e; erw [F] at e; have e' := cons.inj (cons.inj e).2
    exact ⟨⟨oneStep (cons.inj e).1 fun _ _ => (RowPred.g_ok u nofun).1 fun _ _ => rfl, forall_mem_cons.2 ⟨⟨1000, .head _, h.kind (Q := (· = 13#64)) 0 (by simp [kids]) (by simp [kids]), e'.1⟩,
      forall_mem_singleton.2 ⟨2000, .tail _ (.head _), h.kind (Q := (· = 13#64)) 1 (by simp [kids]) (by simp [kids]), (cons.inj e'.2).1⟩⟩⟩, nofun⟩
  · have u := relD real_graph (RowPred.g_nat _ _ _ _) (s rfl) t.2.1
    have e := (RowPred.g_ok (P := c.P) (Hs := c.Hs) (sg := tt) (lk := ff) (rr := ff) u (kn := [_]) fun _ => .head _).2
    rw [show map _ (d.a _).1.port = _ from t.2.2, map_append, map_take, map_take, map_drop] at e; erw [F] at e; have e' := cons.inj (cons.inj e).2
    exact ⟨⟨oneStep (cons.inj e).1 fun _ y => (RowPred.g_ok u fun _ => e'.1 ▸ y rfl 1000 (.head _) (h.kind (Q := nr) 0 (by simp [kids]) (by simp only [kids]; decide))).1 fun _ _ => rfl,
      forall_mem_singleton.2 ⟨2000, .tail _ (.head _), h.kind (Q := (· = 13#64)) 1 (by simp [kids]) (by simp [kids]), (cons.inj e'.2).1⟩⟩, nofun⟩
  · obtain ⟨y, e⟩ := RowPred.rl_ok (sg := tt) (Hs := CachedHistory.outQuad c.P true c.dQuad c.m) (relC_sound real_graph I.real (s rfl).1 (s rfl).2.1 (s rfl).2.2 (RowPred.rl_nat _ _ _ _) t.2)
    rw [map_append, map_take, map_take, map_drop] at e; erw [F] at e; have e' := cons.inj (cons.inj e).2
    exact ⟨⟨oneStep (cons.inj e).1 fun _ z => Bool.and_eq_true_iff.2 ⟨contains_iff_mem.2 (e'.1 ▸ z rfl 1000 (.head _) (h.kind (Q := nr) 0 (by simp [kids]) (by simp only [kids]; decide))), y rfl⟩,
      forall_mem_singleton.2 ⟨2000, .tail _ (.head _), h.kind (Q := (· = 13#64)) 1 (by simp [kids]) (by simp [kids]), (cons.inj e'.2).1⟩⟩, nofun⟩
  · exact ⟨⟨(wide_appN real_graph (s' rfl) f rfl (length_map _) (.inl rfl) t.2).toStep (h.all (forall_mem_replicate.2 (.inr (by decide)))), nofun⟩, nofun⟩
  · exact ⟨⟨(wide_appN real_graph (s' rfl) f rfl (length_map _) (.inr ⟨length_replicate.symm, S.ok.2.2.2.2.1.trans_eq length_replicate.symm, S.ok.2.2.2.2.2.1⟩) t.2).toStep (h.all (forall_mem_replicate.2 (.inr (by decide)))), nofun⟩, nofun⟩
  · exact ⟨⟨(seal_app2 f rfl rfl t.2).toStep (h.all (by simp only [kids]; decide)), nofun⟩, nofun⟩
  · exact ⟨⟨(seal_app2 f rfl rfl t.2).toStep (h.all (by simp only [kids]; decide)), nofun⟩, nofun⟩
omit cv in
/-- no step of kind s; v leaves come only from pay -/
theorem stP_kind : (∀ y u, .baseStep (.s y u) ∉ stP c d o i w) ∧ ∀ y u, .v y u ∈ (stP c d o i w).flatMap (·.base) → i = 5 ∧ (y, u) = ((pin c d w).1, (pin c d w).2) := by
  unfold stP; dsimp only; split_ifs <;> simp [StStep.base, wSt, flatMap_map, *]
omit cv in
theorem stP_rws : ∀ s ∈ stP c d o i w, ∀ x ∈ RowPred.rws s, ∃ j ∈ os c i, let v := wit (d.a i).2 decW w; x.2.1.ws = [v.w j, v.w (j + 1)] ∧ x.2.2 = v.w (j + 2) := by
  unfold stP; dsimp only; split_ifs with h1 h2 h3 h4 h5
  iterate 3 simp [RowPred.rws]
  · subst h4; exact forall_mem_singleton.2 (forall_mem_singleton.2 ⟨_, .head _, rfl, rfl⟩)
  iterate 2 exact forall_mem_singleton.2 (forall_mem_map.2 fun j m => ⟨j, m, rfl, rfl⟩)
  · intro s m; obtain ⟨_, rfl⟩ : ∃ y, s = .baseStep y := by revert s; exact forall_mem_cons.2 ⟨⟨_, rfl⟩, forall_mem_map.2 fun _ _ => ⟨_, rfl⟩⟩
    exact fun _ m => nomatch m
  · exact fun _ m => nomatch m
#print axioms leafSl
#print axioms appP
end CompiledCircuits.SlhRegistry
