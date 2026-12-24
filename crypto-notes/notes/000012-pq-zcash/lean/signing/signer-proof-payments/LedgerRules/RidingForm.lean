import LedgerRules.EndToLedger
import LedgerRules.PoolForms
import SignerRow.NativeVerifierProgram
/-! The riding form, closed: one bundle, its row under the native verifier, rl on top. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.PaymentCircuits
variable [S : Shp]
open LedgerRules.ChainCircuits LedgerRules.Safe List LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits.FrameRows CompiledCircuits.Cfg CompiledCircuits.BlakeRowVerifier
set_option autoImplicit false
/-- as EndUReg, for the pool's test rideU with Ver := ver f on the bytes row, whose calls lie in D0; Dx holds the chain's calls (Ctx) and the service's. The conclusion is what the ledger theorems assume of a stamp of this bundle. -/
def RideUReg (c : CompiledCircuits.Cfg) (n : c.ts = 1) (z : Fs) (g : Rgy) : Prop := let I := c.instQ n c.chid QuadByteHash.p12; let o := I.o; let V := (pinU cidH).at (fileU cidH 4)
  ∀ G : Lg, AllK c.chid G → ∃ tb : ℕ → Asg → ℕ → ℕ → UInt64, ∀ (ι : Type) (ks : ι → Leaf.Dg × Leaf.Dg) U Lk D0 DR, GoodX ks U Lk (pinU cidH) c.nt c.chid 332 (phiU cidH) 15 D0 DR → ∃ y : W4 × W4 → ℕ → TowerField.K,
  ∀ f (x : Body W4) fee a u ev row Vf l (Dx : Cs W4) vs as, let b := buOf o c.P x a u; let ob := PaymentCircuits.pool c z I l; let sp := ob.flatMap (·.2.2); let rc := (b.f, u) :: rcs z l
  let D := (b.v o cidH :: (DomainTagNumber.it, [(LedgerRules.RecursiveRows.full o false (b.lv o cidH)).1, a]) :: (LedgerRules.RecursiveRows.full o false (b.lv o cidH)).2 ++ (range x.As.length).flatMap (fun j => [dvC o (x.vpub o c.P a j), (1050, [(x.spub o c.P j).A, LedgerRules.RecursiveRows.hc o (b.v o cidH)])]) ++
    sp.flatMap (·.calls o c.d 1)) ++ (cal c z I tb l ++ (rc.flatMap (fun x => let z := rdX 332 (y x); [tkC z.1, (202, [z.2, LedgerRules.RecursiveRows.hc o (tkC z.1)])]) ++ Dx))
  let E := CachedHistory.rt I.x.o (cE c 9) D; let Row := RowU fun l u z => (l, u) ∈ rc ∧ z = rdX 332 (y (l, u))
  rideU o cidH g a ev (BlakeRowVerifier.ver f V · · row) Vf b = true → (∀ e ∈ verC f V b.f u row, (e, TowerProofs.SqueezeOracle.SQ.cell f e) ∈ D0) → TreeP c z l true G D0 (digest o (StampCellCheck.as g 11) true a [b.lv o cidH] ev) →
  (∀ a ∈ Dx, domD a) → Ctx o c.P c.dQuad c.m 5 D vs as → (∀ w, (3, w) ∈ l → Svc c z.e I E w) →
  PaymentCircuits.Dec c z tb l G ∧ (∀ x ∈ rc, RecU (pinU cidH) c.nt c.chid 332 (phiU cidH) 15 D0 DR x.1 x.2 (y x)) ∧ (∀ f a Y, Row f a → Shut ks U Lk a Y → Y f) ∧ BrkD c.nt c.chid c.chid QuadByteHash.p12 D ((KeyHit I E ∨ LostC c z l) ∨
    LostP c.nt c.chid (g.n, hdr o (StampCellCheck.as g 11) true a [b.lv o cidH] ev) ob ∨ ∀ B, OwedU Row o c.P c.d c.dQuad c.m 5 B D vs as (sp.flatMap (·.base)) [(x, fee, a)])
theorem ver_pin {k net chw f D0 DR l u b} (h : BlakeRowVerifier.ver f ((pinU k).at (fileU k 4)) l u b = true) (e : ∀ z ∈ verC f ((pinU k).at (fileU k 4)) l u b, (z, TowerProofs.SqueezeOracle.SQ.cell f z) ∈ D0) : ∃ y, RecU (pinU k) net chw 332 (phiU k) 15 D0 DR l u y :=
  ver_ok (j := 14) pin_ok ⟨by decide, rfl⟩ h e
open Classical in
attribute [local irreducible] rowU pinU LostP LostC GoodFrame TwoLoose kA LedgerRules.RecursiveRows.RecursiveSoundness.Tied recOk blkW kept TreeP PaymentCircuits.Dec cal Svc recs Links PaymentCircuits.pool AllK digest hdr FrameRows.trap RecU TowerProofs.SqueezeOracle.Good cidH oneOk Shut TowerProofs.SlotPrograms.lane Rows LogsR CachedHistory.rt cE KeyHit OrBreak BlakeRowVerifier.ver verC phiU fileU formU CelU Held in
theorem rideU_end {c n z ct g} (o : rowU c z ct g = true) : RideUReg c n z g := by
  obtain ⟨r, r1, r2, -⟩ := rowU_ok o; replace r := (Bool.and_eq_true_iff.1 r).1; have hn : 16 < g.n := (cons.inj r1).1 ▸ S.ok.1.2
  unfold RideUReg; intro I o V G ak; obtain ⟨tb, gd⟩ := goodP (p := true) r n ak
  refine ⟨tb, fun ι ks U Lk D0 DR go => ?_⟩
  obtain ⟨f0, gr⟩ := go.1
  choose! y hy using fun (x : W4 × W4) (u : ∃ y, RecU (pinU cidH) c.nt c.chid 332 (phiU cidH) 15 D0 DR x.1 x.2 y) => u
  refine ⟨y, fun f x fee a u ev row Vf l Dx vs as => ?_⟩
  intro b ob sp rc D E Row k vc tr wd cx sv
  obtain ⟨⟨dc, fi⟩, j⟩ := gd _ _ _ tr; simp only [rideU, Bool.and_eq_true] at k
  have ry : ∀ x ∈ rc, RecU (pinU cidH) c.nt c.chid 332 (phiU cidH) 15 D0 DR x.1 x.2 (y x) := forall_mem_cons.2 ⟨hy _ (ver_pin k.1.2 vc), forall_mem_flatMap.2 fun x m => forall_mem_map.2 fun z v => hy _ (by
    unfold TreeP at tr; obtain ⟨m, i⟩ := mem_filter.1 m; replace i := of_decide_eq_true i; have t := tr.1 x m
    exact of_decide_eq_true (rows_rr (I := c.instQ n c.chid QuadByteHash.p12) rfl gr i ((parts r).2.2 _ t.1.1) t.1.2 (t.2.2 i) z v))⟩
  have t2 : ∀ {l : Cs W4}, T2 l → ∀ c ∈ l, domD c := fun u c m => .inl (by have := u c m; omega)
  refine ⟨dc, ry, fun _ _ _ ⟨u, al, m, z⟩ => shut go _ _ _ ⟨u, al, _, ry _ m, z⟩, brkD (forall_mem_append.2 ⟨t2 (forall_mem_append.2 ⟨forall_mem_append.2 ⟨forall_mem_cons.2 ⟨by simp [Bu.v], forall_mem_cons.2 ⟨.inl (by decide : DomainTagNumber.it < 64), T2.of tree_tc⟩⟩,
    forall_mem_flatMap.2 fun _ _ => forall_mem_cons.2 ⟨.inl (by decide : DomainTagNumber.DV < 64), by simp⟩⟩, forall_mem_flatMap.2 fun s _ => st_t2 s⟩), forall_mem_append.2 ⟨fun a v => (fi.1 a v).elim (fun _ => .inl (by omega)) fun w => (w a (.head _)).imp_left (by omega),
    forall_mem_append.2 ⟨forall_mem_flatMap.2 fun _ _ => t2 (by simp [T2, tkC]), wd⟩⟩⟩) fun nc => Classical.or_iff_not_imp_left.2 fun bad => Classical.or_iff_not_imp_left.2 fun nl B => ?_⟩
  obtain ⟨j1, j2, j3, j4, j5⟩ := (j D vs as (fun _ _ => false) (fun l u => (l, u) ∈ rc) nc (nc_x (nc.mono rt_sub) fun v => bad (.inl v)) (fun _ v => mem_append_right _ (mem_append_left _ v)) cx sv
    fun x a i z v => decide_eq_true (.tail _ (mem_flatMap.2 ⟨x, mem_filter.2 ⟨a, decide_eq_true i⟩, mem_map_of_mem v⟩))).resolve_left fun v => bad (.inr v)
  refine ⟨j5, fun s i _ z => let ⟨u, i, j⟩ := mem_flatMap.1 i; mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨u, i, mem_append_right _ (mem_flatMap.2 ⟨_, j, z⟩)⟩)), forall_mem_singleton.2 ?_⟩
  refine (ride_U (I := c.instQ n c.chid QuadByteHash.p12) (Ver := fun l u => (l, u) ∈ rc) (Vf := fun _ _ z _ => z = digest _ (StampCellCheck.as g 11) true a [b.lv _ cidH] ev) cx.1 (opsQuad_num _ _ _ _) (parts r).1.2.1 hn
    (by simp only [rideU, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨k.1.1, .head _⟩, rfl⟩) nc (fun l u m => ?_) (fun _ _ _ e => ⟨r2 ▸ j1, j2, of_decide_eq_true e ▸ j3⟩) j4 (subset_append_left ..)).resolve_left
    fun v => nl (Tied.lost (by unfold ob PaymentCircuits.pool; exact tied) r2 hn v)
  replace m : (l, u) ∈ rc := of_decide_eq_true (m.elim id id); have v := RecU.good go.2 (ry _ m); have b3 := (LedgerRules.Safe.readsQuad c.nt c.chid c.chid QuadByteHash.p12).b3
  have k : ∀ a ∈ (let z := rdX 332 (y (l, u)); [tkC z.1, (202, [z.2, LedgerRules.RecursiveRows.hc (c.instQ n c.chid QuadByteHash.p12).o (tkC z.1)])]), a ∈ D := fun a i => mem_append_right _ (mem_append_right _ (mem_append_left Dx (mem_flatMap.2 ⟨_, m, i⟩)))
  exact ⟨_, ⟨m, rfl⟩, k _ (.head _), k _ (.tail _ (.head _)), by rw [show LedgerRules.RecursiveRows.hc (c.instQ n c.chid QuadByteHash.p12).o (tkC _) = _ from b3 201 _ (by decide)]; exact v.1.trans (b3 202 _ (by decide)).symm⟩
#print axioms rideU_end
end CompiledCircuits.PaymentCircuits
