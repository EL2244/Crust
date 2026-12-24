import LedgerRules.RegistryTestsLemmas
import LedgerRules.RegistryWideSteps
/-! The row registry, the pool's ids but val: rows give the frame, and true steps that are FUNCTIONS of the assignment. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.PaymentCircuits
variable [S : CompiledCircuits.PaymentCircuits.Shp]
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits.FrameRows CompiledCircuits.MaskedVerifierText List Leaf
open CompiledCircuits.Cfg (Asg Lg)
set_option autoImplicit false
variable (c : CompiledCircuits.Cfg) (b : ℕ → ByteArray) (d : AdP) (o : LedgerRules.Ops W4)
def kidR (i : ℕ) (w : Asg) (j : ℕ) : W4 := decW (d4 (fun n => CompiledCircuits.ev w ((d.f i).2.var (1000 * j + n))) 6)
def pin (w : Asg) := (cutQuad c.P false true c.dQuad c.m c.K).inp (wit d.q.p.2 decW w)
/-- the records (label, u, bit) of the row file -/
def recs (i : ℕ) (w : Asg) := rdF (wit (d.w i).g.2 decW w) (osF (gs i))
def stP (i : ℕ) (w : Asg) : List (StStep W4) := let v := wit (d.a i).2 decW w; let r := kidR d i w; let P := c.P; let u := fun j => wit (d.part i j).2 decW w; let k := (kids i).length
  if i = 5 then [.baseStep (.v (pin c d w).1 (pin c d w).2)] else if i = 6 then [.baseStep (.n mg [r 1, r 2] (mgW P v))] else if i = 7 then [.baseStep (.n (mv (S.mw + 1) true) [r 1] (mvW P v (S.mw + 1)))]
  else if i = 11 then [.u (o.H DomainTagNumber.it [v.w 5, v.w 6]) (reU o P v c.d 4 BlakeRowVerifier.cidH S.one) (huW P v c.d 4 BlakeRowVerifier.cidH (recs d i w))] else if i = 12 then [.a (recs d i w)]
  else if i = 16 ∨ i = 17 then wSt o P k (wm i) S.sn S.sd r (decW (mapD w (c4 (d.part i 0) 0))) u (fun j => u (k + 2 + j)) (u 0) (u (k + 1)) else []
/-- the rows of pay's child -/
def calP (T : ℕ → ℕ → UInt64) (i : ℕ) (w : Asg) : List (Call W4) := if i = 5 then rowsC o c.dQuad (rowsT c d.q T w) else []
/-- id word, and the ids that a child slot may show -/
def Ids (x : Ob) : Prop := x.2 173 = x.1.g.id ∧ ∀ j ∈ x.1.g.ks, x.σ j 0 ∈ x.1.g.ids.getD (j / 1000 - 1) []
variable {c b d o} {i : ℕ} {w : Asg} {p : Bool} {ca : ℕ → Bool}
theorem cut_eq (two : c.two = 0) (ts : c.ts = 1) : let u := cutQuad c.P false true c.dQuad c.m c.K; c.cut.R = u.R ∧ c.cut.inn = u.inn := by cases c; cases two; cases ts; exact ⟨rfl, rfl⟩
theorem satW (r : Rows b d.xb i w) (n : wide i = true) : SatT RealLg (tabW b d i) (ob c b d.f p (i, w)) := ⟨r.1, r.2.1, fun _ m => by
  obtain ⟨q, u, rfl⟩ := Array.mem_map.1 m
  refine (if_pos n).mp r.2.2 q ?_
  simp only [tableF, tableC, List.mem_toArray, List.mem_cons, List.mem_flatMap, List.mem_filter] at u ⊢; exact u.imp_right fun ⟨⟨a, p, q⟩, _⟩ => ⟨a, p.1, q⟩⟩
attribute [local irreducible] CompiledCircuits.check FrameRows.check checkK wideC tabW shOk txOk appOk rowsOk glueC kA kT trap in
theorem frame (t : oneOk c b d ca i = true) (r : Rows b d.xb i w) : Ids (ob c b d.f p (i, w)) ∧ (4 < i → Frm (ob c b d.f p (i, w)) (kn i)) ∧ (i < 5 → FrameRows.check (fr c i) (b i) (cap i) (d.f i).1 (d.f i).2 = true) := by
  replace t := (Bool.and_eq_true_iff.1 t).2; have l : 16 < hn i := by unfold hn; split; exacts [S.ok.1.1, S.ok.1.2]
  cases n : wide i <;> simp only [n, Bool.false_eq_true, ite_true, ite_false] at t
  · replace t := (Bool.and_eq_true_iff.1 t).1; have s := r.sat (c := c) (f := d.f) (p := p) n; unfold frOk at t; split at t
    · have z := frame_rows real_graph s.1 s.2.1 s.2.2 t; exact ⟨⟨z.2.1, fun j m => (z.2.2.2.2.2.2.1 j m).2.2⟩, by omega, fun _ => t⟩
    · have z := frame_rowsK real_graph s.1 s.2.1 s.2.2 t; exact ⟨⟨z.2.1, fun j m => (z.2.2.2.2.2.2.1 j m).2.2⟩, fun _ => frm real_graph s t l, by omega⟩
  · replace t := (Bool.and_eq_true_iff.1 t).1; have s := satW (c := c) (p := p) r n; have z := frmW real_graph s t l
    exact ⟨⟨idW real_graph s t, z.2⟩, fun _ => z.1, fun _ => by simp only [wide, decide_eq_true_eq] at n; omega⟩
variable {I : Inst} (cv : c.cv = I.cv) {D : List (Call W4)} {sg rr : W4 → W4 → Bool} {T : ℕ → ℕ → UInt64}
include cv
attribute [local irreducible] BlakeRowVerifier.check Rel.checkC frOk shOk txOk glueC BlakeRowVerifier.cidH BlakeRowVerifier.pinU BlakeRowVerifier.rrU BlakeRowVerifier.fileOk FrameRows.Frm in
/-- every record of a row file is an accepted line on D0 -/
theorem rows_rr {f D0 DR} (gr : ∀ e ∈ D0, TowerProofs.SqueezeOracle.SQ.cell f e.1 = e.2) (m : i = 11 ∨ i = 12) (t : oneOk c b d ca i = true) (r : Rows b d.xb i w) (g : LogsR D0 i w) :
    ∀ z ∈ recs d i w, BlakeRowVerifier.rrU (BlakeRowVerifier.pinU BlakeRowVerifier.cidH) c.nt c.chid 332 (BlakeRowVerifier.phiU BlakeRowVerifier.cidH) 15 D0 DR z.1.1 z.1.2 = true := by
  have F := (frame (p := true) t r).2.1 (by omega); unfold FrameRows.Frm at F; replace F := congrArg length F.2.2; replace t := (Bool.and_eq_true_iff.1 t).2
  have s : (ob c b d.f true (i, w)).Sat (BlakeRowVerifier.Hy D0) := by rcases m with rfl | rfl <;> exact ⟨r.1, fun j l => ⟨g j l (r.2.1 j l).1, (r.2.1 j l).2⟩, (r.sat (c := c) (f := d.f) (p := true) rfl).2.2⟩
  rcases m with rfl | rfl <;> simp only [wide, appOk, rowsOk, cv, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.reduceLT, ite_true, ite_false, Bool.and_eq_true, decide_eq_true_eq, or_self, false_and, and_false, ne_eq, not_true, decide_false, Bool.false_or, Bool.false_eq_true] at t
  · exact (BlakeRowVerifier.file_hy gr s (BlakeRowVerifier.fileOk_pin (.inr rfl) t.2.2) rfl t.2.1.2).2
  · exact (BlakeRowVerifier.file_hy gr s (BlakeRowVerifier.fileOk_pin (.inl rfl) t.2.2) (by rw [length_map, length_append] at F; exact length_take_of_le (F ▸ Nat.le_add_right ..)) t.2.1).2
attribute [local irreducible] CompiledCircuits.check Rel.checkCL Rel.checkC Rel.checkD frOk wideC tabW shOk txOk rowsOk glueC kA kT trap HiddenChild.checkAsk HiddenChild.okAll CompiledPolyTest.omOk wSt calP FrameRows.Frm BlakeRowVerifier.cidH in
theorem appP (two : c.two = 0) (ts : c.ts = 1) (m : i ∈ [5, 6, 7, 65, 12, 11, 16, 17, 18, 19]) (t : oneOk c b d ca i = true) (r : Rows b d.xb i w) (k : calP c d I.o T i w ⊆ D) (h : i = 11 ∨ i = 12 → ∀ z ∈ recs d i w, rr z.1.1 z.1.2 = true) :
    App2 I c.P (CachedHistory.outQuad c.P true c.dQuad c.m) sg (fun _ _ => true) rr c.d 1 (ob c b d.f true (i, w)) (stP c d I.o i w) ∧ (i = 5 → c.cut.inn I.o (c.cut.R.port (val I.o) (wit d.q.p.2 decW w)) (rowsT c d.q T w) →
      CachedHistory.Kid I.o c.P true c.dQuad D (pin c d w).2.hr ((pin c d w).2.hist.take c.m) false) := by
  have f := (frame (p := true) t r).2.1 (by simp only [mem_cons, not_mem_nil, or_false] at m; omega); replace t := (Bool.and_eq_true_iff.1 t).2
  have s := r.sat (c := c) (f := d.f) (p := true); have s' := satW (c := c) (p := true) r; have F := f; unfold FrameRows.Frm at F; replace F := F.2.2
  simp only [mem_cons, not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [wide, appOk, wideOk, okQ, Cfg.checkQ, cv, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.reduceLT, ite_true, ite_false, Bool.and_eq_true, decide_eq_true_eq, or_self, or_true, true_or, and_true, and_false, false_and, and_self, le_refl, lt_self_iff_false] at t
  · rw [(cut_eq two ts).1] at t ⊢; rw [(cut_eq two ts).2]; have z := pay_app2 (sg := sg) (lk := fun _ _ => true) (rr := rr) (d := c.d) (alg := 1) real_graph (s rfl) f c.vt_nat t.2.1.1.1.1.1.1.2 t.2.1.2
    exact ⟨z.1, fun _ u => z.2 _ _ u fun _ q => k (by unfold calP; exact q)⟩
  · obtain ⟨rs, e, y⟩ := mg_ok (relC_sound real_graph I.real (s rfl).1 (s rfl).2.1 (s rfl).2.2 (mg_nat _) t.2.1)
    rw [map_append, map_take, map_take, map_drop] at e; erw [F] at e; cases (cons.inj e).2; exact ⟨nodePub rfl y e, nofun⟩
  · obtain ⟨rs, e, y⟩ := mv_ok (relC_sound real_graph I.real (s rfl).1 (s rfl).2.1 (s rfl).2.2 (mv_nat _ _) t.2.1)
    rw [map_take] at e; erw [F] at e; cases (cons.inj e).2; exact ⟨nodePub rfl y e, nofun⟩
  · exact ⟨seal_app2 f rfl rfl t.2.1, nofun⟩
  · exact ⟨(re_appU real_graph (s rfl) f t.2.1).2 (h (.inr rfl)), nofun⟩
  · obtain ⟨y, u, e⟩ := hu_ok (q := recs d 11 w) (rr := rr) (relC_sound real_graph I.real (s rfl).1 (s rfl).2.1 (s rfl).2.2 (hu_nat _ _ _ _ _) t.2.1.1)
    rw [map_append, map_take] at e; erw [F] at e; have e' := cons.inj (cons.inj e).2
    exact ⟨one (cons.inj e).1 fun _ z => Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨contains_iff_mem.2 (e'.1 ▸ z rfl 1000 (.head _)), y⟩,
      u (h (.inl rfl)) ((cons.inj (file_ok real_graph (s rfl) t.2.1.2)).1.symm.trans (cons.inj e'.2).1)⟩, nofun⟩
  · exact ⟨wide_appN real_graph (s' rfl) f rfl (length_map _) (.inl rfl) t.2, nofun⟩
  · exact ⟨wide_appN real_graph (s' rfl) f rfl (length_map _) (.inr ⟨length_replicate.symm, S.ok.2.2.2.2.1.trans_eq length_replicate.symm, S.ok.2.2.2.2.2⟩) t.2, nofun⟩
  · exact ⟨seal_app2 f rfl rfl t.2, nofun⟩
  · exact ⟨seal_app2 f rfl rfl t.2.1, nofun⟩
omit cv in
/-- steps of the kinds of hu; V leaves only from pay -/
theorem stP_kind : (∀ s ∈ stP c d o i w, s.hu) ∧ ∀ y u, .v y u ∈ (stP c d o i w).flatMap (·.base) → i = 5 ∧ (y, u) = ((pin c d w).1, (pin c d w).2) := by
  unfold stP; dsimp only; split_ifs <;> simp [StStep.base, StStep.hu, or_imp, forall_and, wSt, flatMap_map, *]
  rintro _ _ - - rfl; trivial
#print axioms appP
end CompiledCircuits.PaymentCircuits
