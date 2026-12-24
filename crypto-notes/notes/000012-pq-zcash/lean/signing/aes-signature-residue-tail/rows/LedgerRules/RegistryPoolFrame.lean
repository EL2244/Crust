import LedgerRules.RegistryTests
import LedgerRules.RegistryWideSteps
/-! The registry rows of the pool: rows give the frame and the ids, and, at ids 5, 6, 7, 65, 8, 9, 11 and 16 to 19, true steps that are FUNCTIONS of the assignment. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.DerivationTables
variable [S : CompiledCircuits.DerivationTables.Shp]
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits.FrameRows CompiledCircuits.MaskedVerifierText List Leaf
open CompiledCircuits.Cfg (Asg Lg)
set_option autoImplicit false
variable (c : CompiledCircuits.Cfg) (b : ℕ → ByteArray) (d : AdP) (o : LedgerRules.Ops W4)
def kidR (i : ℕ) (w : Asg) (j : ℕ) : W4 := decW (d4 (fun n => CompiledCircuits.ev w ((d.f i).2.var (1000 * j + n))) 6)
def pin (w : Asg) := (cutQuad c.P false true c.dQuad c.m c.K).inp (wit d.q.p.2 decW w)
/-- the V of the clause, and its bit -/
def cin (w : Asg) := (cutQuad c.P false true c.dQuad 8 c.K).inp (wit d.o.2 decW w)
def on (w : Asg) : Bool := S.fu && (wit d.cl.2 decW w).b 3
def stP (i : ℕ) (w : Asg) : List (StStep W4) := let v := wit (d.a i).2 decW w; let r := kidR d i w; let P := c.P; let u := fun j => wit (d.part i j).2 decW w; let k := (kids i).length
  if i = 5 then [.baseStep (.v (pin c d w).1 (pin c d w).2)] else if i = 6 then [.baseStep (.n mg [r 1, r 2] (mgW P v))] else if i = 7 then [.baseStep (.n (mv (S.mw + 1) true) [r 1] (mvW P v (S.mw + 1)))]
  else if i = 11 then [.r (o.H DomainTagNumber.it [v.w 5, v.w 6]) (Many.rlW P v c.d (S.g i) S.one) (RecursiveSoundness.runA (val o) (sh v (P.lgE + 43)) c.d 1 (Many.seats c.d (S.g i))).2] ++ if on d w then [.baseStep (.v (cin c d w).1 (cin c d w).2)] else []
  else if i = 8 ∨ i = 9 then [.g (gw v c.d (i = 9) (if decide (i = 9) then v.w 2 else zero o) (os c i)) (RecursiveSoundness.runA (val o) v c.d 1 (os c i)).2]
  else if i = 16 ∨ i = 17 then wSt o P k (wm i) S.sn S.sd r (decW (mapD w (c4 (d.part i 0) 0))) u (fun j => u (k + 2 + j)) (u 0) (u (k + 1)) else []
/-- the records in the row files: seats, seat, variables of its copy -/
def sgs (i : ℕ) (w : Asg) : List (ℕ × ℕ × Asg) := (range (os c i).length).map fun n => (S.g i, n % S.g i, fun j => CompiledCircuits.ev w ((d.r i (n / S.g i)).2.var j))
/-- THE PREDICATE: the variables meet every check of the row text on real calls, and this seat reads (key, message) -/
def VerO (σ : ℕ × ℕ × Asg) (y : W4 × W4) : Prop := ((S.G σ.1).seat σ.2.1).Met realC ((encW y.1).l ++ (encW y.2).l) σ.2.2
/-- both openings of each row word; the rows of pay's child -/
def calP (T : ℕ → ℕ → UInt64) (i : ℕ) (w : Asg) : List (Call W4) := let v := wit (d.a i).2 decW w
  (os c i).map (fun j => (1033, [v.w j, v.w (j + 2)])) ++ (range (os c i).length).map (fun n => let u := wit (d.w i n).2 decW w; (1033, [u.w 0, u.w 1])) ++ if i = 5 then rowsC o c.dQuad (rowsT c d.q T w) else
    let v := wit d.cl.2 decW w; let u := cin c d w; if i = 11 ∧ S.fu then [(1041, v.w 1 :: v.w 2 :: (val o).n (v.n 1) :: CachedHistory.pws (val o) (off (val o) v)), (1041, u.1.D (val o) :: u.1.anc :: (val o).n u.2.e :: (wordsQuad (val o) u.2.hr (u.2.hist.take 8)).tail)] else []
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
variable {I : Inst} (cv : c.cv = I.cv) {D : List (Call W4)} (nc : NC I.o.H (zero I.o) D) {sg lk rr : W4 → W4 → Bool} {T : ℕ → ℕ → UInt64} (g8 : c.G.port.length = 8)
include cv nc g8
omit g8 in
attribute [local irreducible] CompiledCircuits.check in
theorem rows_sg (s : (ob c b d.f p (i, w)).Sat RealLg) (t : rowsOk c b d i = true) (k : calP c d I.o T i w ⊆ D) (h : ∀ σ ∈ sgs c d i w, ∀ y, VerO σ y → sg y.1 y.2 = true) : let v := wit (d.a i).2 decW w
    (grp ((rq c d i).map w)).map decW = (os c i).map (fun j => I.o.H 1033 [v.w j, v.w (j + 2)]) → ∀ j ∈ os c i, sg (v.w j) (v.w (j + 2)) = true := fun e j m => by
  obtain ⟨n, l, rfl⟩ := getElem_of_mem m
  have q := mem_range.2 l
  have t := Bool.and_eq_true_iff.1 ((Bool.or_eq_true_iff.1 t).resolve_left fun z => by rw [isEmpty_iff.1 z] at q; cases q)
  have g := check_sat real_graph (fun _ _ => []) s.1 s.2.1 (all_eq_true.1 t.1 _ (mem_eraseDups.2 (mem_map_of_mem q))) (more_holds s.1 (tableC_holds s.2.2))
  have t := Bool.and_eq_true_iff.1 (all_eq_true.1 t.2 n q); rw [cv] at t
  have r := (relD real_graph Many.seat_nat s t.1).2.2; have f := congrArg length (check_sat real_graph (fun _ _ => []) s.1 s.2.1 t.1 (more_holds s.1 (tableC_holds s.2.2))).2.2
  rw [show map _ (d.w i n).1.port = _ from of_decide_eq_true t.2, map_append, map_take, map_drop] at r f
  rw [rq, ← flatMap_map (fun n => c4 (d.w i n) 0) Leaf.D.l, grpFlat] at e
  have e := congrArg (·[n]?) e; simp only [getElem?_map, getElem?_range l, getElem?_eq_getElem l, Option.map_some] at e
  have z := cons.inj (nc.args (k (mem_append_left _ (mem_append_left _ (mem_map_of_mem m)))) (k (mem_append_left _ (mem_append_right _ (mem_map_of_mem q)))) ((Option.some.inj e).symm.trans (cons.inj r).1.symm)).2
  refine (congr (congrArg sg z.1) (cons.inj z.2).1).trans (h _ (mem_map_of_mem q) (_, _) ⟨g.1, ?_⟩)
  simp only [Stm.seat, map_take, map_drop]; erw [g.2.2]
  replace r := (cons.inj r).2; revert r f; erw [length_append]; unfold pc
  generalize take 8 _ = u; intro f r; replace f : u.length = 8 := Nat.add_left_cancel (n := 4) f.symm
  match u, f, r with
  | [_, _, _, _, _, _, _, _], _, r => exact (congrArg₂ (fun a u => (encW a).l ++ (encW u).l) (cons.inj r).1 (cons.inj (cons.inj r).2).1).trans (by rw [I.real.ed, I.real.ed]; rfl) |>.symm
attribute [local irreducible] CompiledCircuits.check Rel.checkCL Rel.checkC Rel.checkD frOk wideC tabW shOk txOk rowsOk glueC kA kT trap HiddenChild.checkAsk HiddenChild.okAll CompiledPolyTest.omOk wSt calP FrameRows.Frm in
theorem appP (two : c.two = 0) (ts : c.ts = 1) (m : i ∈ [5, 6, 7, 65, 8, 9, 11, 16, 17, 18, 19]) (t : oneOk c b d ca i = true) (r : Rows b d.xb i w) (k : calP c d I.o T i w ⊆ D) (h : ∀ σ ∈ sgs c d i w, ∀ y, VerO σ y → sg y.1 y.2 = true) :
    App2 I c.P (CachedHistory.outQuad c.P true c.dQuad c.m) sg lk rr c.d 1 (ob c b d.f true (i, w)) (stP c d I.o i w) ∧ (i = 5 → c.cut.inn I.o (c.cut.R.port (val I.o) (wit d.q.p.2 decW w)) (rowsT c d.q T w) →
      CachedHistory.Kid I.o c.P true c.dQuad D (pin c d w).2.hr ((pin c d w).2.hist.take c.m) false) ∧ (i = 11 → on d w = true → ∀ r ∈ (cin c d w).2.hist.take c.m, r.b (val I.o) 0 = false) := by
  have f := (frame (p := true) t r).2.1 (by simp only [mem_cons, not_mem_nil, or_false] at m; omega); replace t := (Bool.and_eq_true_iff.1 t).2
  have s := r.sat (c := c) (f := d.f) (p := true); have s' := satW (c := c) (p := true) r; have F := f; unfold FrameRows.Frm at F; replace F := F.2.2
  simp only [mem_cons, not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [wide, appOk, wideOk, okQ, Cfg.checkQ, cv, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.reduceLT, ite_true, ite_false, Bool.and_eq_true, decide_eq_true_eq, or_self, or_true, true_or, and_true, and_false, false_and, and_self, le_refl, lt_self_iff_false] at t
  · rw [(cut_eq two ts).1] at t ⊢; rw [(cut_eq two ts).2]; have z := pay_app2 (sg := sg) (lk := lk) (rr := rr) (d := c.d) (alg := 1) real_graph (s rfl) f c.vt_nat t.2.1.1.1.1.1.1.2 t.2.1.2
    exact ⟨z.1, fun _ u => z.2 _ _ u fun _ q => k (by unfold calP; exact mem_append_right _ q), nofun⟩
  · obtain ⟨rs, e, y⟩ := mg_ok (relC_sound real_graph I.real (s rfl).1 (s rfl).2.1 (s rfl).2.2 (mg_nat _) t.2.1)
    rw [map_append, map_take, map_take, map_drop] at e; erw [F] at e; cases (cons.inj e).2; exact ⟨nodePub rfl y e, nofun, nofun⟩
  · obtain ⟨rs, e, y⟩ := mv_ok (relC_sound real_graph I.real (s rfl).1 (s rfl).2.1 (s rfl).2.2 (mv_nat _ _) t.2.1)
    rw [map_take] at e; erw [F] at e; cases (cons.inj e).2; exact ⟨nodePub rfl y e, nofun, nofun⟩
  · exact ⟨seal_app2 f rfl rfl t.2.1, nofun, nofun⟩
  · have u := relD real_graph (g_nat _ _ _ _) (s rfl) t.2.1.1
    have e := (g_ok (P := c.P) (Hs := c.Hs) (sg := sg) (lk := lk) (rr := rr) u (kn := []) nofun).2
    rw [show map _ (d.a _).1.port = _ from t.2.1.2, map_append, map_take] at e; erw [F] at e
    exact ⟨one (cons.inj e).1 fun _ _ => (g_ok u nofun).1 (rows_sg cv nc (s rfl) t.2.2 k h (cons.inj e).2), nofun, nofun⟩
  · have u := relD real_graph (g_nat _ _ _ _) (s rfl) t.2.1.1
    have e := (g_ok (P := c.P) (Hs := c.Hs) (sg := sg) (lk := lk) (rr := rr) u (kn := [_]) fun _ => .head _).2
    rw [show map _ (d.a _).1.port = _ from t.2.1.2, map_append, map_take] at e; erw [F] at e; have e' := cons.inj (cons.inj e).2
    exact ⟨one (cons.inj e).1 fun _ y => (g_ok u fun _ => e'.1 ▸ y rfl 1000 (.head _)).1 (rows_sg cv nc (s rfl) t.2.2 k h e'.2), nofun, nofun⟩
  · obtain ⟨y, e⟩ := Many.rl_ok (sg := sg) (Hs := CachedHistory.outQuad c.P true c.dQuad c.m) (relC_sound real_graph I.real (s rfl).1 (s rfl).2.1 (s rfl).2.2 (Many.rl_nat _ _ _ _ _) t.2.1.1)
    have e1 := cons.inj e; have e' := cons.inj e1.2; replace y := y (rows_sg cv nc (s rfl) t.2.2 k h e'.2)
    have g := congrArg (fun l => (grp (l.map w)).map decW) t.2.1.2.1; simp only [map_take] at g; erw [F] at g; have g1 := cons.inj g; have g2 := (cons.inj g1.2).1
    have u := t.2.1.2.2; unfold stP on; unfold calP at k; revert u e' k; cases S.fu <;> intro k e' u
    · exact ⟨one (g1.1.trans e1.1) fun _ z => Bool.and_eq_true_iff.2 ⟨contains_iff_mem.2 (g2.trans e'.1 ▸ z rfl 1000 (.head _)), y⟩, nofun, nofun⟩
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at u
    obtain ⟨z1, z2, z3⟩ := cl_ok (sg := sg) (lk := lk) (rr := rr) (d := c.d) (alg := 1) (s rfl) nc c.vt_nat (relC_sound real_graph I.real (s rfl).1 (s rfl).2.1 (s rfl).2.2 cl_nat u.1.2) u.2
      (k (mem_append_right _ (.head _))) (k (mem_append_right _ (.tail _ (.head _))))
    refine ⟨?_, nofun, fun _ _ => by rw [u.1.1]; exact z3⟩; rw [u.1.1] at y ⊢; replace z2 := e'.1.symm.trans z2; obtain q | q := (Bool.eq_false_or_eq_true ((wit d.cl.2 decW w).b 3)).symm <;> simp only [ob, q, Bool.true_and, Bool.false_eq_true, ite_true, ite_false, Nat.reduceEqDiff] at z2 ⊢
    · exact one (g1.1.trans e1.1) fun _ z => Bool.and_eq_true_iff.2 ⟨contains_iff_mem.2 (g2.trans z2.symm ▸ z rfl 1000 (.head _)), y⟩
    · exact fun us v _ => ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨contains_iff_mem.2 (z2 ▸ .head _), y⟩, Bool.and_eq_true_iff.2 ⟨z1 _, v⟩⟩, g1.1.trans e1.1 ▸ .head _⟩
  · exact ⟨wide_appN real_graph (s' rfl) f rfl (length_map _) (.inl rfl) t.2, nofun, nofun⟩
  · exact ⟨wide_appN real_graph (s' rfl) f rfl (length_map _) (.inr ⟨length_replicate.symm, S.ok.2.2.2.2.1.trans_eq length_replicate.symm, S.ok.2.2.2.2.2⟩) t.2, nofun, nofun⟩
  · exact ⟨seal_app2 f rfl rfl t.2, nofun, nofun⟩
  · exact ⟨seal_app2 f rfl rfl t.2.1, nofun, nofun⟩
omit cv nc g8 in
/-- no step of kind s; V leaves come only from pay and from the clause -/
theorem stP_kind : (∀ y u, .baseStep (.s y u) ∉ stP c d o i w) ∧ ∀ y u, .v y u ∈ (stP c d o i w).flatMap (·.base) → i = 5 ∧ (y, u) = ((pin c d w).1, (pin c d w).2) ∨ (i = 11 ∧ on d w = true) ∧ (y, u) = ((cin c d w).1, (cin c d w).2) := by
  unfold stP; dsimp only; split_ifs <;> simp [StStep.base, wSt, flatMap_map, *]
#print axioms appP
end CompiledCircuits.DerivationTables
