import SlhRegistry.StampDerivation
/-! Rows of the row-file registry or the SLH-DSA registry (stock) under one name: the test, what is assumed, what it gives. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.Cfg
attribute [-instance] CompiledCircuits.DerivationTables.shpBuilt CompiledCircuits.SlhRegistry.shpSlh
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.ChainCircuits.TransparentLane LedgerRules.ChainCircuits.DevicePress LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits.FrameRows
/-- numbers and files of a row -/
abbrev Rg := DerivationTables.Shp × DerivationTables.Fs ⊕ SlhRegistry.Shp × SlhRegistry.Fs
namespace Rg
variable (c : Cfg) (ct : ℕ → LedgerRules.BackendDecider.CarryBlocks.Ct) (I : Inst) (tb : ℕ → Asg → ℕ → ℕ → UInt64) (l : List (ℕ × Asg)) (G : Lg)
def ok (key : W4) (g : Rgy) : Rg → Bool
  | .inl (_, z) => DerivationTables.recWide c z ct key && [g.n, g.rk + 2, g.top] = [DerivationTables.hn 65, DerivationTables.rk 65, 65] | .inr (_, z) => SlhRegistry.recWide c z ct key && [g.n, g.rk + 2, g.top] = [SlhRegistry.hn 65, SlhRegistry.rk 65, 65]
def rd : Rg → List (ℕ × Asg) | .inl (_, z) => DerivationTables.rdL z ct l | .inr (_, z) => SlhRegistry.rdL z ct l
def pool : Rg → List O2 | .inl (_, z) => DerivationTables.pool c z I l | .inr (_, z) => SlhRegistry.pool c z I l
def cal : Rg → Cs W4 | .inl (_, z) => DerivationTables.cal c z I tb l | .inr (_, z) => SlhRegistry.cal c z I tb l ++ SlhRegistry.calSl l
def Dec : Rg → Prop | .inl (_, z) => DerivationTables.Dec c z tb l G | .inr (_, z) => SlhRegistry.Dec c z tb l G
def LostC : Rg → Prop | .inl (_, z) => DerivationTables.LostC c z l | .inr (_, z) => SlhRegistry.LostC c z l
/-- What is assumed for the digest y: a tree of tables (extraction; raw gives it from the committed tables; for sl they meet the rows of the region file) and the service join -/
def Owes (E : Cs W4) (y : Leaf.Dg) : Rg → Prop
  | .inl (_, z) => DerivationTables.Tree c z l G y ∧ ∀ w, (3, w) ∈ l → DerivationTables.Svc c z.e I E w
  | .inr (_, z) => SlhRegistry.Tree c z l G y ∧ ∀ w, (3, w) ∈ l → SlhRegistry.Svc c z.e I E w
def Raw (y : Leaf.Dg) : Rg → Prop | .inl (_, z) => DerivationTables.TreeR c z l G y | .inr (_, z) => SlhRegistry.TreeR c z l G y
/-- a filled place. Row-file registry: a listed row file verifies under the leaf's key; SLH-DSA registry: Stock -/
def Fills : Rg → List W4 → W4 → Prop
  | .inl (_, z), ws, y => ∃ x ∈ l, ∃ v ∈ DerivationTables.sgs c z.d x.1 x.2, c.Ver v (ws.headD (zero I.o), y) | .inr (_, z), ws, y => SlhRegistry.Stock c z.b z.d l ws y
variable {c ct I tb l G}
/-- committed tables with no hv meet Owes at the reading rd (with hv: add Svc) -/
theorem raw {key g E y} : ∀ z : Rg, z.ok c ct key g = true → z.Raw c l G y → (∀ w, (3, w) ∉ z.rd ct l) → z.Owes c I (z.rd ct l) G E y
  | .inl _, t, r, n => ⟨(DerivationTables.TreeR.tree (S := _) (Bool.and_eq_true_iff.1 t).1 r).2, fun w m => (n w m).elim⟩ | .inr _, t, r, n => ⟨(SlhRegistry.TreeR.tree (S := _) (Bool.and_eq_true_iff.1 t).1 r).2, fun w m => (n w m).elim⟩
open Classical in
attribute [local irreducible] DerivationTables.recOk SlhRegistry.recOk DerivationTables.blkW SlhRegistry.blkW DerivationTables.kept SlhRegistry.kept RowPred.Der TwoLoose LostP kA AllK rt DerivationTables.cE SlhRows.verify SlhRegistry.sigU SlhRegistry.bitW SlhRegistry.kw SlhRegistry.mw SlhRegistry.oneOk SlhRegistry.RowsS DerivationTables.cal SlhRegistry.cal DerivationTables.rdL SlhRegistry.rdL Ver SlhRegistry.rwC GoodLeaf FrameRows.GoodFrame in
theorem gives {key g} (z : Rg) (t : z.ok c ct key g = true) (n : c.ts = 1) {P d nt chw k0} (e : c.instQ n c.chid QuadByteHash.p12 = I ∧ c.P = P ∧ c.d = d ∧ c.nt = nt ∧ c.chid = chw ∧ DerivationTables.cE c = k0) : (∀ Q : ℕ, Q ≤ 2 ^ 131 → TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ AllK chw ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ 160) + 1 / 2 * Q ^ 2 / 2 ^ 256))) ∧ ∀ G, AllK chw G →
    ∃ tb, ∀ W D k m, let E := rt I.x.o (k0 9) D; let st := (z.pool c I W).flatMap (·.2.2); z.Owes c I W G E (kh (fV realC) 0 k m kA) →
    (z.Dec c tb W G ∧ ∀ a ∈ z.cal c I tb W, domD a) ∧ ∀ vs as, NC I.o.H (zero I.o) D → ¬ KeyHit I E → z.cal c I tb W ⊆ D → Ctx I.o P c.dQuad c.m 5 D vs as → d < 64 → 16 < k →
      ¬ z.LostC c W → ¬ LostP nt chw (k, m) (z.pool c I W) → RowPred.Der I.o P (outQuad P true c.dQuad c.m) (z.Fills c I W) d st (decW (Leaf.d4 m 6)) ∧ TwoLoose I.o P c.dQuad c.m 5 D vs as (st.flatMap (·.base)) := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  obtain ⟨S, z⟩ | ⟨S, z⟩ := z <;> replace t := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 t).1).1
  · refine ⟨(DerivationTables.dial t).2, fun G ak => (DerivationTables.goodH t n ak).imp fun tb gd l D k m e => ?_⟩
    replace gd := gd _ _ e.1
    refine ⟨⟨gd.1.1, fun a v => (gd.1.2.1 a v).elim (fun _ => .inl (by omega)) fun w => (w a (.head _)).imp_left (by omega)⟩, fun vs as nc kh u cx a b lc lp => ?_⟩
    obtain ⟨j1, j2, ⟨x, j3, j4⟩, j5, j6⟩ := (gd.2 D vs as (fun a u => decide (∃ x ∈ l, ∃ v ∈ DerivationTables.sgs c z.d x.1 x.2, c.Ver v (a, u))) ff ff nc (nc_x (nc.mono rt_sub) kh) u cx e.2 fun y a v i _ w => decide_eq_true ⟨y, a, v, i, w⟩).resolve_left lc
    have := SlhRegistry.derH DerivationTables.tied b lp j1 j2 j3 j4 j5 a; simp only [decide_eq_true_eq] at this; exact ⟨this, j6⟩
  refine ⟨(SlhRegistry.dial t).2, fun G ak => (SlhRegistry.goodS t n ak).imp fun tb gd l D k m e => ?_⟩
  have tr := e.1; replace gd := gd _ _ tr; have ce : DerivationTables.cE c = SlhRegistry.cE c := by unfold DerivationTables.cE; rfl
  refine ⟨⟨gd.1.1, forall_mem_append.2 ⟨fun a v => (gd.1.2.1 a v).elim (fun _ => .inl (by omega)) fun w => (w a (.head _)).imp_left (by omega), forall_mem_flatMap.2 fun _ _ => by unfold SlhRegistry.rwC; simp [domD]⟩⟩, fun vs as nc kh u cx a b lc lp => ?_⟩
  replace u := append_subset.1 u; rw [ce] at kh e
  obtain ⟨j1, j2, ⟨x, j3, j4, j5⟩, j6, j7⟩ := (gd.2 D vs as nc (nc_x (nc.mono rt_sub) kh) u.1 cx e.2 u.2).resolve_left lc
  refine ⟨SlhRegistry.derS SlhRegistry.tied b lp j1 j2 j3 j4 j5 fun i h s p => (j6 i h s p).imp_right fun v x i => ?_, j7⟩
  obtain ⟨w, q, v1, v2⟩ := v x i
  exact ⟨w, _, q, v1, v2 ▸ (SlhRegistry.leafSl (p := true) (n := n) (pk := c.chid) (Kp := QuadByteHash.p12) ((SlhRegistry.parts t).2.2 14 (by decide)) (tr.1 _ q).1.2).2⟩
end Rg
variable {σ τ ρ : Type} (b : Ln3 σ τ ρ) (l : List (Ln3 σ τ ρ)) (sh : TowerProofs.Rows.D → Rgy) (ex : TowerProofs.Rows.D → Ex) (m : PS W4) (cap cbLn : ℕ) (L : Lim) (z : TowerProofs.Rows.D → Rg) (ct : TowerProofs.Rows.D → ℕ → LedgerRules.BackendDecider.CarryBlocks.Ct)
/-- THE TEST: the table, and the files of each row under its dials -/
def mixUnion : Bool := recRows b l sh ex m cap cbLn L && (b :: l).all fun x => let p := x.2.1.pin; (z p).ok x.2.1.c (ct p) (decW ⟨p.a, p.b, p.c, p.d⟩) (sh p)
end CompiledCircuits.Cfg
