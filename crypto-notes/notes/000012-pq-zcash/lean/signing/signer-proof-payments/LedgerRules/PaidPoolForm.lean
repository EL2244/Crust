import LedgerRules.RidingForm
/-! The paid pool form in closed form: mv on top, at the digest that paidU computes for id 7. -/
set_option maxRecDepth 20000
set_option autoImplicit false
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits CompiledCircuits.FrameRows List
/-- one stamp of node_U0 -/
theorem paid_U {I : Inst} {P Hs sg lk rr d k D B cut Rec} {g : Rgy} {z : Pack W4 × Bytes} {l : List O2} (hP : P.Ok) (nj : Safe.NumInj I.o) (hd : d ≤ 6) (n : 16 < g.n) : let o := I.o; let a := anc o z.1
    let ws := [[(trE o (wsU o k (stmU o P cut z))).1]]; let ev := (cut z.1.length z.2).2; let st := l.flatMap (·.2.2)
    (∀ y ∈ z.1, y.2.2 = a) → NC o.H (zero o) D → (∀ f u, rr f u = true → Owes o D Rec f u) → (∀ x ∈ l, GoodFrame I P Hs sg lk rr d 1 g.ka x) → Links (l.map (·.1)) → (∃ y ∈ l.map (·.1), digest o g true a ws ev = Leaf.d4 y.2 169) →
    (∀ s ∈ st, s.hu) → ownU o P k cut z ++ st.flatMap (·.calls o d 1) ⊆ D → LostHeader g.ka (g.n, hdr o g true a ws ev) l ∨
    ∀ y ∈ z.1, ∀ j < y.1.As.length, Held o P Hs box (st.flatMap (·.base)) (.v (y.1.vpub o P y.2.2 j)) ∧ CelU o P d (RowU Rec) (B ++ D.filter (ledgerTag ·.1)) y.1.toHd j := by
  intro o a ws ev st c1 nc hr e1 e2 ⟨_, u, e3⟩ e4 e6
  refine (derivedHeader (m := (_, _)) e1 e2 u (by rw [kx, ite_eq_right (by omega)]; exact digest_eq.symm.trans e3)).imp_right fun w => ?_
  simp only [ownU, cons_append, cons_subset, append_subset] at e6
  obtain ⟨o1, ⟨⟨⟨o2, o3⟩, o4⟩, o5⟩, o6⟩ := e6
  obtain ⟨t1, t2, t3⟩ := soundU I.num hP hd nc w.1 (fun s i => ⟨fun _ z => o6 (mem_flatMap.2 ⟨s, i, z⟩), e4 s i⟩) o1 (by have := w.2; rwa [show Leaf.d4 _ 6 = encW _ from rfl, I.real.de] at this)
  have bl := fun l (i : l ∈ wsU o k (stmU o P cut z)) w j => (full_op l (fun _ z => o3 (mem_flatMap.2 ⟨l, i, z⟩)) w j).trans
    ((parts_op _ (by rw [flatten_cons, flatten_nil, append_nil]; exact mem_map_of_mem i)).trans .refl o2) (Subset.refl _)
  intro y p j lt
  obtain ⟨i, v⟩ := getElem?_of_mem p
  have mb : buOf o P y.1 y.2.2 _ ∈ stmU o P cut z := mem_map.2 ⟨(y, i), mem_zipIdx_iff_getElem?.2 v, rfl⟩
  have mc : _ ∈ (buOf o P y.1 y.2.2 ((cut z.1.length z.2).1.getD i (zero o))).cs := mem_map_of_mem (mem_range.2 lt)
  have b1 := fun w i => bl _ (mem_flatMap.2 ⟨_, mb, .head _⟩) w (mem_flatMap.2 ⟨_, mc, i⟩)
  have cs := fun w i => o4 (a := w) (mem_flatMap.2 ⟨_, mb, i⟩)
  refine ⟨?_, ju nj nc hr (cs _ (.head _)) (hr _ _ (t3 _ _ (cs _ (.tail _ (.head _))) (bl _ (mem_flatMap.2 ⟨_, mb, .tail _ (.head _)⟩) _ (.head _))))
    (t2 _ _ (cs _ (.tail _ (.tail _ (mem_map.2 ⟨_, mc, rfl⟩)))) (b1 _ (.tail _ (.head _))))⟩
  have b2 := b1 _ (.head _); rw [c1 y p] at b2 ⊢
  refine t1 y.1 j (o5 (mem_map.2 ⟨.v _, mem_flatMap.2 ⟨y, p, mem_flatMap.2 ⟨j, mem_range.2 lt, ?_⟩⟩, rfl⟩)) b2
  rw [hP.on, c1 y p]; exact .head _
end LedgerRules.RecursiveRows.RecursiveSoundness
namespace CompiledCircuits.PaymentCircuits
variable [S : Shp]
open LedgerRules.ChainCircuits LedgerRules.Safe List LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits.FrameRows CompiledCircuits.Cfg CompiledCircuits.BlakeRowVerifier
/-- as RideUReg -/
def PaidUReg (c : CompiledCircuits.Cfg) (n : c.ts = 1) (z : Fs) (g : Rgy) : Prop := let I := c.instQ n c.chid QuadByteHash.p12; let o := I.o
  ∀ G : Lg, AllK c.chid G → ∃ tb : ℕ → Asg → ℕ → ℕ → UInt64, ∀ (ι : Type) (ks : ι → Leaf.Dg × Leaf.Dg) U Lk D0 DR, GoodX ks U Lk (pinU cidH) c.nt c.chid 332 (phiU cidH) 15 D0 DR → ∃ y : W4 × W4 → ℕ → TowerField.K,
  ∀ cut (x : Pack W4 × LedgerRules.Bytes) l (Dx : Cs W4) vs as, let a := anc o x.1; let ws := [[(trE o (wsU o cidH (stmU o c.P cut x))).1]]; let ev := (cut x.1.length x.2).2
  let ob := PaymentCircuits.pool c z I l; let sp := ob.flatMap (·.2.2); let rc := rcs z l
  let D := (ownU o c.P cidH cut x ++ sp.flatMap (·.calls o c.d 1)) ++ (cal c z I tb l ++ (rc.flatMap (fun x => let z := rdX 332 (y x); [tkC z.1, (202, [z.2, LedgerRules.RecursiveRows.hc o (tkC z.1)])]) ++ Dx))
  let E := CachedHistory.rt I.x.o (cE c 9) D; let Row := RowU fun l u z => (l, u) ∈ rc ∧ z = rdX 332 (y (l, u))
  (∀ y ∈ x.1, y.2.2 = a) → TreeP c z l false G D0 (digest o (StampCellCheck.as g 7) true a ws ev) →
  (∀ a ∈ Dx, domD a) → Ctx o c.P c.dQuad c.m 5 D vs as → (∀ w, (3, w) ∈ l → Svc c z.e I E w) →
  PaymentCircuits.Dec c z tb l G ∧ (∀ x ∈ rc, RecU (pinU cidH) c.nt c.chid 332 (phiU cidH) 15 D0 DR x.1 x.2 (y x)) ∧ (∀ f a Y, Row f a → Shut ks U Lk a Y → Y f) ∧ BrkD c.nt c.chid c.chid QuadByteHash.p12 D ((KeyHit I E ∨ LostC c z l) ∨
    LostP c.nt c.chid (g.n, hdr o (StampCellCheck.as g 7) true a ws ev) ob ∨ ∀ B, OwedU Row o c.P c.d c.dQuad c.m 5 B D vs as (sp.flatMap (·.base)) x.1)
open Classical in
attribute [local irreducible] rowU pinU LostP LostC GoodFrame TwoLoose kA LedgerRules.RecursiveRows.RecursiveSoundness.Tied recOk blkW kept TreeP PaymentCircuits.Dec cal Svc recs Links PaymentCircuits.pool AllK digest hdr FrameRows.trap RecU TowerProofs.SqueezeOracle.Good cidH oneOk Shut TowerProofs.SlotPrograms.lane Rows LogsR CachedHistory.rt cE KeyHit OrBreak BlakeRowVerifier.ver verC phiU fileU ownU CelU Held in
theorem paidU_end {c n z ct g} (o : rowU c z ct g = true) : PaidUReg c n z g := by
  obtain ⟨r, r1, r2, -⟩ := rowU_ok o; replace r := (Bool.and_eq_true_iff.1 r).1; have hn : 16 < g.n := (cons.inj r1).1 ▸ S.ok.1.2
  unfold PaidUReg; intro I o G ak; obtain ⟨tb, gd⟩ := goodP (p := false) r n ak
  refine ⟨tb, fun ι ks U Lk D0 DR go => ?_⟩
  obtain ⟨f0, gr⟩ := go.1
  choose! y hy using fun (x : W4 × W4) (u : ∃ y, RecU (pinU cidH) c.nt c.chid 332 (phiU cidH) 15 D0 DR x.1 x.2 y) => u
  refine ⟨y, fun cut x l Dx vs as => ?_⟩
  intro a ws ev ob sp rc D E Row k tr wd cx sv
  obtain ⟨⟨dc, fi⟩, j⟩ := gd _ _ _ tr
  have ry : ∀ x ∈ rc, RecU (pinU cidH) c.nt c.chid 332 (phiU cidH) 15 D0 DR x.1 x.2 (y x) := forall_mem_flatMap.2 fun x m => forall_mem_map.2 fun z v => hy _ (by
    unfold TreeP at tr; obtain ⟨m, i⟩ := mem_filter.1 m; replace i := of_decide_eq_true i; have t := tr.1 x m
    exact of_decide_eq_true (rows_rr (I := c.instQ n c.chid QuadByteHash.p12) rfl gr i ((parts r).2.2 _ t.1.1) t.1.2 (t.2.2 i) z v))
  have t2 : ∀ {l : Cs W4}, T2 l → ∀ c ∈ l, domD c := fun u c m => .inl (by have := u c m; omega)
  refine ⟨dc, ry, fun _ _ _ ⟨u, al, m, z⟩ => shut go _ _ _ ⟨u, al, _, ry _ m, z⟩, brkD (forall_mem_append.2 ⟨t2 (forall_mem_append.2 ⟨ownU_t2 _ _ _ _ _, forall_mem_flatMap.2 fun s _ => st_t2 s⟩), forall_mem_append.2 ⟨fun a v => (fi.1 a v).elim (fun _ => .inl (by omega)) fun w => (w a (.head _)).imp_left (by omega),
    forall_mem_append.2 ⟨forall_mem_flatMap.2 fun _ _ => t2 (by simp [T2, tkC]), wd⟩⟩⟩) fun nc => Classical.or_iff_not_imp_left.2 fun bad => Classical.or_iff_not_imp_left.2 fun nl B => ?_⟩
  obtain ⟨j1, j2, j3, j4, j5⟩ := (j D vs as (fun _ _ => false) (fun l u => (l, u) ∈ rc) nc (nc_x (nc.mono rt_sub) fun v => bad (.inl v)) (fun _ v => mem_append_right _ (mem_append_left _ v)) cx sv
    fun x a i z v => decide_eq_true (mem_flatMap.2 ⟨x, mem_filter.2 ⟨a, decide_eq_true i⟩, mem_map_of_mem v⟩ : _ ∈ rc)).resolve_left fun v => bad (.inr v)
  refine ⟨j5, fun s i _ z => let ⟨u, i, j⟩ := mem_flatMap.1 i; mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨u, i, mem_append_right _ (mem_flatMap.2 ⟨_, j, z⟩)⟩)), ?_⟩
  refine (paid_U (I := c.instQ n c.chid QuadByteHash.p12) (g := StampCellCheck.as g 7) cx.1 (opsQuad_num _ _ _ _) (parts r).1.2.1 hn k nc (fun l u m => ?_) ((show (StampCellCheck.as g 7).ka = kA from r2) ▸ j1) j2 j3 j4 (subset_append_left ..)).resolve_left
    fun v => nl (Tied.lost (by unfold ob PaymentCircuits.pool; exact tied) r2 hn v)
  replace m : (l, u) ∈ rc := of_decide_eq_true m; have v := RecU.good go.2 (ry _ m); have b3 := (LedgerRules.Safe.readsQuad c.nt c.chid c.chid QuadByteHash.p12).b3
  have k : ∀ a ∈ (let z := rdX 332 (y (l, u)); [tkC z.1, (202, [z.2, LedgerRules.RecursiveRows.hc (c.instQ n c.chid QuadByteHash.p12).o (tkC z.1)])]), a ∈ D := fun a i => mem_append_right _ (mem_append_right _ (mem_append_left Dx (mem_flatMap.2 ⟨_, m, i⟩)))
  exact ⟨_, ⟨m, rfl⟩, k _ (.head _), k _ (.tail _ (.head _)), by rw [show LedgerRules.RecursiveRows.hc (c.instQ n c.chid QuadByteHash.p12).o (tkC _) = _ from b3 201 _ (by decide)]; exact v.1.trans (b3 202 _ (by decide)).symm⟩
#print axioms paidU_end
end CompiledCircuits.PaymentCircuits
