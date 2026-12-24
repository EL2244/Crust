import SlhRegistry.ClosedTest
import SlhRegistry.ListSplit
import SlhRegistry.CacheSoundness
import SlhRegistry.ListedCalls
/-! THE CLOSED TEST of the SLH-DSA registry, and what it gives on one linked list of assignments. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.SlhRegistry
variable [S : CompiledCircuits.SlhRegistry.Shp]
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows LedgerRules.BackendDecider CompiledCircuits.FrameRows List Leaf
open CompiledCircuits.Cfg (Asg Lg)
set_option autoImplicit false
variable (c : CompiledCircuits.Cfg) (z : Fs)
variable (I : Inst) (tb : ℕ → Asg → ℕ → ℕ → UInt64) (l : List (ℕ × Asg))
def stp (x : ℕ × Asg) : List (StStep W4) := if x.1 = 10 then [.baseStep (.v (vin c z.e x.2).1 (vin c z.e x.2).2)] else stP c z.d I.o x.1 x.2
/-- the stamps' objects with the steps read off them; the caches -/
def pool : List O2 := (l.filter (4 < ·.1)).map fun x => (ob c z.b z.d.f (x.1 != 10) x, kn x.1, stp c z I x)
def cach : List Ob := (l.filter (·.1 < 5)).map (ob c z.b z.d.f true)
/-- calls beside the steps' own -/
def cal : List (Call W4) := liftC I.o (lifts ((pool c z I l).flatMap (·.2.2) |>.flatMap (·.base))) ++ l.flatMap fun x => if x.1 < 5 ∨ x.1 = 10 then calC c z.e I (tb x.1 x.2) x.1 x.2 else calP c z.d I.o (tb x.1 x.2) x.1 x.2
/-- the calls of the tables of sl -/
def calSl : List (Call W4) := (l.filter (·.1 = 14)).flatMap fun x => [rwC x.2]
/-- LostP below a val: two cache headers collide under the keyed hash on a word that is read, or the trap has a preimage -/
def LostC : Prop := ∃ w, (10, w) ∈ l ∧ let h := (ob c z.b z.d.f false (10, w)).σ 1000 :: heads (cach c z l)
  (∃ p ∈ h, ∃ q ∈ h, kh (fV realC) 0 S.hc p kA = kh (fV realC) 0 S.hc q kA ∧ ∃ i < S.hc, p i ≠ q i) ∨ ∃ x ∈ cach c z l, FrameRows.Pre kT (trap c.nt c.chid 0) (trap c.nt c.chid 4) x
/-- tb = the tables decoded from G for hs (1) and pay (5) -/
def Dec (G : Lg) : Prop := ∀ w, ((1, w) ∈ l → c.DecK G (w ∘ z.e.h.hm.c) (tb 1 w)) ∧ ((5, w) ∈ l → c.DecK G (w ∘ z.d.q.hm.c) (tb 5 w))
variable {c z I tb l} {key : W4} (t : recOk c z key = true)
include t
attribute [local irreducible] shOk txOk frOk cacOk okQ
theorem cac {i} (m : i ∈ [1, 2, 3, 4, 10]) : cacOk c z.b z.d.f z.e i = true := by
  have a := (parts t).2.2 i ((by decide : [1, 2, 3, 4, 10] ⊆ ids) m); simp only [mem_cons, not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl <;> exact (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 a).2).2
theorem payQ : okQ c c.cut.R (z.b 5) z.d.j z.d.q = true := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 ((parts t).2.2 5 (by decide))).2).2).1
attribute [local irreducible] HiddenChild.checkAsk HiddenChild.okAll CompiledPolyTest.omOk Rel.checkCL in
theorem dial : (c.ok = true ∧ c.ts = 1 ∧ c.two = 0 ∧ c.m = 8) ∧ ∀ Q : ℕ, Q ≤ 2 ^ 131 → TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ Cfg.AllK c.chid ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ 160) + 1 / 2 * Q ^ 2 / 2 ^ 256)) := by
  have a := (parts t).1; have j := payQ t; unfold okQ at j; simp only [Cfg.next, Cfg.checkQ, Bool.and_eq_true, decide_eq_true_eq, cons.injEq, and_true] at a j
  exact ⟨⟨a.1.1, a.1.2.1, a.1.2.2, j.1.1.1.1.1.2.2.2.1⟩, fun _ l => TowerProofs.Ideal.rare _ (fun _ => id) fun A b => (TowerProofs.Ideal.PrC_empty ..).trans_le (HiddenChild.child_know (pk := c.chid) j.1.2 ((CompiledPolyTest.omOk_eq _).symm.trans j.2) l A b)⟩
attribute [local irreducible] oneOk App2 AppStep rwC kw mw kx FrameRows.Frm CachedHistory.Val CachedHistory.Kid Sem Cfg.DecK calC calP stP vin kA kT trap Rows RowsS Svc rt cE in
/-- one stamp: good objects, and each signature row's key and message are those of a LISTED table of sl. X keeps keyed steps only on chains from cE 9. Svc: the service join -/
theorem goodS (n : c.ts = 1) {G} (g : Cfg.AllK c.chid G) : let I := c.instQ n c.chid QuadByteHash.p12; ∃ tb, ∀ l y, Tree c z l G y → (Dec c z tb l G ∧ Fine I.x.o (cE c 9) (cal c z I tb l)) ∧ ∀ D vs as, NC I.o.H (zero I.o) D → let X := rt I.x.o (cE c 9) D; NC I.x.o.H (zero I.o) X → cal c z I tb l ⊆ D →
    Ctx I.o c.P c.dQuad c.m 5 D vs as → (∀ w, (3, w) ∈ l → Svc c z.e I X w) → calSl l ⊆ D →
    let O := pool c z I l; let H := outQuad c.P true c.dQuad c.m; LostC c z l ∨ (∀ x ∈ O, GoodLeaf I c.P H c.d kA x) ∧ Links (O.map (·.1)) ∧ (∃ x ∈ O.map (·.1), y = d4 x.2 169 ∧ nr (x.2 173)) ∧
      ((∀ a ∈ heads2 O, ∀ b ∈ heads2 O, kx (fV realC) 0 a.1 a.2 kA = kx (fV realC) 0 b.1 b.2 kA → d4 a.2 6 = d4 b.2 6) → (∀ x ∈ O, ¬ x.1.Hit) → ∀ s ∈ O.flatMap (·.2.2), (∀ y w, s ≠ .baseStep (.s y w)) ∧
      ∀ x ∈ RowPred.rws s, ∃ w, (14, w) ∈ l ∧ x.2.1.ws.head? = some (kw w) ∧ x.2.2 = mw w) ∧ TwoLoose I.o c.P c.dQuad c.m 5 D vs as ((O.flatMap (·.2.2)).flatMap (·.base)) := by
  intro I; obtain ⟨-, -, a⟩ := parts t; obtain ⟨⟨ok, -, two, m8⟩, -⟩ := dial t
  obtain ⟨t1, h1⟩ := tabQ (xb := z.d.xb) n (h_nat false) (cac_h (cac t (.head _))) g ⟨S.ok.2.1, rfl⟩
  obtain ⟨t5, h5⟩ := tabQ (xb := z.d.xb) n (cutQuad_ok (o := I.o) c.vt_nat).natural (payQ t) g ⟨rfl, rfl⟩
  refine ⟨fun i => if i = 1 then t1 else t5, fun l y ⟨r, k, w0, top⟩ => ?_⟩
  have fi : Fine I.x.o (cE c 9) (cal c z I (fun i => if i = 1 then t1 else t5) l) := (lift_dom _).fine.app (.flat fun ⟨i, w⟩ m => by
    dsimp only; split; exacts [calC_fine ok two m8 fun q => by subst q; exact (h1 w ((r _ m).1.2.of nofun) ((r _ m).2 (.inl rfl))).2, Dom.fine <| calP_dom ok two fun q => by subst q; exact (h5 w ((r _ m).1.2.of nofun) ((r _ m).2 (.inr rfl))).2])
  refine ⟨⟨fun w => ⟨fun m => (h1 w ((r _ m).1.2.of nofun) ((r _ m).2 (.inl rfl))).1, fun m => (h5 w ((r _ m).1.2.of nofun) ((r _ m).2 (.inr rfl))).1⟩, fi⟩, fun D vs as nc nx u cx sv s => ?_⟩
  refine Classical.or_iff_not_imp_left.2 fun nl => ?_
  have u1 := (append_subset.1 u).1; replace u := (append_subset.1 (List.Subset.trans fi.2 (rt_mono u))).2; replace u := fun x (m : x ∈ l) => forall_mem_flatMap.1 (fun _ q => u q) x m; have r' := fun x m => (r x m).1
  have c4 : ∀ i ∈ ids, i < 5 → i ∈ [1, 2, 3, 4] ∧ wide i = false  := by decide
  have c5 : ∀ i ∈ ids, 4 < i → i ≠ 10 → i ≠ 13 ∧ i ≠ 14 → i ∈ [5, 6, 7, 65, 8, 9, 11, 16, 17, 18, 19] := by decide
  have P : ∀ x ∈ l, 4 < x.1 → x.1 ≠ 10 → x.1 ≠ 13 ∧ x.1 ≠ 14 → _ := fun x m p q q' => appP (I := I) (D := D) rfl two n (c5 _ (r' x m).1 p q q') (a _ (r' x m).1) ((r' x m).2.of q'.2) (by have := u x m; rw [if_neg (by omega)] at this; exact fun _ q => rt_sub (this _ q))
  have V : ∀ w, (10, w) ∈ l → _ := fun w m => valC n ok nx m8 (nc.mono rt_sub) (sg := tt) (lk := ff) (rr := ff) (a := c.d) (alg := 1) ((r' _ m).2.of nofun) ((frame (a _ (r' _ m).1) (r' _ m).2).2.1 (by decide : 4 < 10) nofun) (cac t (by decide)) (u _ m)
  have e : ∀ {Φ : O2 → Prop}, (∀ x ∈ l, 4 < x.1 → Φ (ob c z.b z.d.f (x.1 != 10) x, kn x.1, stp c z I x)) → ∀ x ∈ pool c z I l, Φ x := fun h => forall_mem_map.2 fun x m => h x (mem_filter.1 m).1 (of_decide_eq_true (mem_filter.1 m).2)
  refine ⟨e fun ⟨i, w⟩ m p => ⟨rfl, ?_⟩, ?_, ⟨_, mem_map_of_mem (mem_map_of_mem (mem_filter.2 ⟨top.1, rfl⟩)), top.2, (congrArg nr (frame (p := true) (a _ (r' _ top.1).1) (r' _ top.1).2).1.1).mpr (by decide : nr 65#64)⟩, fun inj nh p v => ?_, u1, fun p q v => ?_⟩
  · have f := frame (p := i != 10) (a _ (r' _ m).1) (r' _ m).2
    by_cases q' : i = 13 ∨ i = 14; obtain rfl | rfl := q' <;> exact .inr ⟨fun j => absurd ((congrArg nr f.1.1).mp j) (fun j => j (by simp [ob, fr])), by unfold stp stP; rfl⟩
    rw [not_or] at q'; refine .inl ⟨f.2.1 p q'.2, ?_⟩
    by_cases q : i = 10
    · subst q; exact (V w m).1.toStep nofun
    · rw [stp, if_neg q, bne_iff_ne.2 q]; exact (P _ m p q q').1.1
  · rw [pool, map_map]; exact links_cut a (Y := (4 < ·)) (q := (· != 10)) (by simp only [decide_eq_true_eq, bne_iff_ne]; omega) r' k
  · obtain ⟨x, m, v⟩ := mem_flatMap.1 v; revert v; refine e (Φ := fun x => _ ∈ x.2.2 → _) (fun ⟨i, w⟩ m l v => ?_) x m
    unfold stp at v; split at v; cases mem_singleton.1 v; exact ⟨nofun, nofun⟩
    refine ⟨fun _ _ e => stP_kind.1 _ _ (e ▸ v), fun x g => ?_⟩
    obtain ⟨j, g, g1, g2⟩ := stP_rws _ v x g
    have q : i ≠ 10 ∧ i ≠ 13 ∧ i ≠ 14 := by refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> cases g
    obtain ⟨n', b1, b2, b4⟩ := (P _ m l q.1 q.2).1.2 j g
    obtain ⟨_, y0, y2, y3⟩ := (Links.mem k (mem_map_of_mem m) rfl).slot ((frame (a _ (r' _ m).1) (r' _ m).2).2.1 l q.2.2) b1
    obtain ⟨⟨i', w'⟩, y1, rfl⟩ := mem_map.1 y0
    obtain rfl : i' = 13 := (by decide : ∀ i ∈ ids, BitVec.ofNat 64 i = 13#64 → i = 13) _ (r' _ y1).1 ((frame (p := true) (a _ (r' _ y1).1) (r' _ y1).2).1.1.symm.trans (y3.symm.trans b2))
    have f := frame (p := true) (a _ (r' _ y1).1) (r' _ y1).2; have f3 := f.2.1 (by decide : 4 < 13) nofun; have f4 := f3; unfold FrameRows.Frm at f4
    have e1 := inj (_, _) (mem_flatMap.2 ⟨_, mem_map_of_mem (mem_filter.2 ⟨m, decide_eq_true l⟩), .tail _ (mem_map.2 ⟨_, b1, rfl⟩)⟩) (_, _) (mem_flatMap.2 ⟨_, mem_map_of_mem (mem_filter.2 ⟨y1, rfl⟩), .head _⟩) (y2.trans f4.1)
    replace e1 := (e1.trans (f4.2.1.resolve_right (nh _ (mem_map_of_mem (mem_filter.2 ⟨y1, rfl⟩))))).trans (wrapP (a _ (r' _ y1).1) f3)
    obtain ⟨_, z0, z2, z3⟩ := (Links.mem k (mem_map_of_mem y1) rfl).slot f3 (o := 1000) (.head _)
    obtain ⟨⟨i', w'⟩, z1, rfl⟩ := mem_map.1 z0
    obtain rfl : i' = 14 := (by decide : ∀ i ∈ ids, BitVec.ofNat 64 i = 14#64 → i = 14) _ (r' _ z1).1 ((frame (p := true) (a _ (r' _ z1).1) (r' _ z1).2).1.1.symm.trans (z3.symm.trans (f.1.kind (Q := (· = 14#64)) 0 (by simp [kids]) (by simp [kids]))))
    replace e1 := e1.trans (inj (_, _) (mem_flatMap.2 ⟨_, mem_map_of_mem (mem_filter.2 ⟨y1, rfl⟩), .tail _ (.head _)⟩) (_, _) (mem_flatMap.2 ⟨_, mem_map_of_mem (mem_filter.2 ⟨z1, rfl⟩), .head _⟩) (z2.trans (leafP (p := true) (a _ (r' _ z1).1) (r' _ z1).2).1))
    replace y1 := z1
    have e2 := nc.inj (1033, _) (by have := u _ m; rw [if_neg (by omega)] at this; exact rt_sub (this _ (by unfold calP; exact mem_append_left _ (mem_map_of_mem g)))) _ (s (mem_flatMap.2 ⟨_, mem_filter.2 ⟨y1, rfl⟩, .head _⟩))
      (b4.symm.trans ((congrArg decW e1).trans (leafSl (p := true) (a _ (r' _ y1).1) (r' _ y1).2).1))
    unfold rwC at e2; simp only [Prod.mk.injEq, cons.injEq, true_and, and_true] at e2
    exact ⟨w', y1, by rw [g1, ← e2.1]; rfl, g2.trans e2.2⟩
  rw [flatMap_assoc] at v; obtain ⟨x, m, v⟩ := mem_flatMap.1 v; revert v; refine e (Φ := fun x => _ ∈ x.2.2.flatMap _ → _) (fun ⟨i, w⟩ m p v => ?_) x m
  unfold stp at v; split at v
  · next q =>
    cases q; cases mem_singleton.1 v
    refine .inr (.inr (sem_x (opsQuad_ord ..) (opsQuad_ends _ _ _ _) cx.rt (fun _ q => cx.rt.2.2.2.1 (files_px (o := I.o) _ _ _ ▸ q)) nx ((V w m).2 ((keptK real_graph ((frame (a _ (r' _ m).1) (r' _ m).2).2.1 p nofun) rfl (l := cach c z l) S.ok.1.1 (forall_mem_map.2 fun x m => ?_) (forall_mem_map.2 fun x m => ⟨rfl, ?_⟩)
      (links_cut a (Y := (· < 5)) (q := fun _ => true) (by simp only [decide_eq_true_eq]; omega) r' k)
      (link_cut a (forall_mem_cons.2 ⟨r' _ m, r'⟩) (Links.mem k (mem_map_of_mem m) rfl) (Y := (· < 5)) (by simp))).resolve_left fun y => nl ⟨w, m, lost_pin (forall_mem_map.2 fun _ _ => ⟨rfl, rfl, rfl⟩) (by have := S.ok.1.1; omega) y⟩))))
    all_goals obtain ⟨m, p⟩ := mem_filter.1 m; replace p := of_decide_eq_true p; have j := r' x m; have i := c4 _ j.1 p; have f := (frame (p := true) (a _ j.1) j.2).2.2 p; replace j := And.intro j.1 (j.2.of (by omega))
    · exact ⟨j.2.sat i.2, f, if_pos p, rfl⟩
    · exact keepsC n ok nx m8 i.1 j.2 f (cac t (mem_append_left [10] i.1)) (by have := u x m; rwa [if_pos (.inl p)] at this) (fun q => by rw [q]; exact (h1 _ (q ▸ j.2) ((r x m).2 (.inl q))).2) fun q => sv _ (q ▸ m)
  · next q =>
    obtain ⟨⟨⟩, ⟨⟩⟩ := stP_kind.2 _ _ v
    exact .inr (.inl ((P _ m p q (by decide : 5 ≠ 13 ∧ 5 ≠ 14)).2 rfl (h5 w ((r' _ m).2.of (by decide : 5 ≠ 14)) ((r _ m).2 (.inr rfl))).2))
#print axioms goodS
end CompiledCircuits.SlhRegistry
