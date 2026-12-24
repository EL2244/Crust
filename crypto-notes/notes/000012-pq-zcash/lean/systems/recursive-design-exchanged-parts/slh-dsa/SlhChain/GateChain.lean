import SlhChain.GateRegistry
import SlhRegistry.RegistryEnd
import RecursiveGate.StampTest
import LedgerRules.RegistryEndService
import ServiceChild.PortStepsTest
/-! The gate test joined to rec_slh: raw blocks, the compiled verifier, ONE set Cs of real calls; rows of either registry. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.SlhRegistry
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness CompiledCircuits.Cfg
variable [S : Shp]
/-- DerivationTables.svOk, svc -/
def svS (c : CompiledCircuits.Cfg) (z : Fs) (s : DerivationTables.AdQ) : Bool := c.checkSv (hR true) (z.b 3) (cap 5) z.e.j (z.e.fi 3).1 (z.e.fi 3).2 s.gh s.hm s.he && (cap 3 = cap 5 ∧ c.dQuad = 13 ∧ cE c 9 = ChildRows.KA0 ∧ ∀ n ∈ [S.hc, S.hp], 128 < n ∧ n ≤ 256)
attribute [local irreducible] ServiceTables.checkAsk ServiceTables.okAll ServicePolyTest.omOk Rel.checkCL cE glueC DecSK Chains rt CachedHistory.Kid in
theorem svcS {c : CompiledCircuits.Cfg} {z s} (n : c.ts = 1) (k : svS c z s = true) : (∀ Q : ℕ, Q ≤ 2 ^ 131 → TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ AllSK c.chid ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ 140) + 1 / 2 * Q ^ 2 / 2 ^ 256))) ∧ ∀ G, AllSK c.chid G → let I := c.instQ n c.chid QuadByteHash.p12; ∃ ts : Asg → _, ∀ w,
    let Y := rt I.x.o ChildRows.KA0 ((c.tabSv (ts w)).calls I.x.o); (∀ a ∈ Y, domD a) ∧ (Rows z.b z.d.xb 3 w → Logs G w → c.DecSK G (w ∘ s.hm.c) (ts w) ∧ ∀ D, Y ⊆ D → Svc c z.e I (rt I.x.o (cE c 9) D) w) := by
  obtain ⟨k, e⟩ := Bool.and_eq_true_iff.1 k; obtain ⟨e1, e2, e3, -⟩ := of_decide_eq_true e; have u := Bool.and_eq_true_iff.1 k
  refine ⟨fun _ l => TowerProofs.Ideal.rare _ (fun _ => id) fun A b => (TowerProofs.Ideal.PrC_empty ..).trans_le (ServiceTables.child_know (pk := c.chid) (Bool.and_eq_true_iff.1 u.1).2 ((ServicePolyTest.omOk_eq _).symm.trans u.2) l A b), fun G d => ?_⟩
  choose! ts t using fun w (r : Rows z.b z.d.xb 3 w ∧ Logs G w) => s_know n (h_nat true) k d w r.1.1 (fun j l => ⟨r.2 j l (r.1.2.1 j (e1 ▸ l)).1, (r.1.2.1 j (e1 ▸ l)).2⟩) r.1.2.2
  exact ⟨ts, fun w => ⟨fun a v => (svL_wf n _ a v).imp_left fun ⟨_, _, _, q⟩ => q ▸ ⟨.inr (by decide : 68 < 1044), (by decide : 1044 < 2 ^ 64)⟩, fun r g => (t w ⟨r, g⟩).imp_right fun y D v => by rw [Svc, e2, e3]; exact kid_rt y v⟩⟩
end CompiledCircuits.SlhRegistry
namespace CompiledCircuits.Cfg
attribute [-instance] CompiledCircuits.DerivationTables.shpBuilt CompiledCircuits.SlhRegistry.shpSlh
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.ChainCircuits.TransparentLane LedgerRules.ChainCircuits.DevicePress LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits.FrameRows
open RecursiveGate hiding Asg Rg
namespace Rg
variable (c : Cfg) (ct : ℕ → LedgerRules.BackendDecider.CarryBlocks.Ct) (a : ℕ → RecursiveVerifier.NodeText.S → _root_.GenericNodeText.AdC) (key : W4) (s : DerivationTables.AdQ)
def gt : Rg → Gt | .inl (_, z) => gtH c z ct a key | .inr (_, z) => gtS c z ct a key
def fit : Rg → Bool | .inl (_, z) => fitB && DerivationTables.svOk c z s | .inr (_, z) => fitS z && SlhRegistry.svS c z s
/-- the named tables as the recursive node's tests read them -/
def rq (l : List (ℕ × Asg)) : Rg → List (ℕ × Asg) | .inl _ => l | .inr _ => l.map RecursiveGate.rdS
variable {c ct a key s}
theorem top {g} : ∀ z : Rg, z.ok c ct key g = true → g.top = 65 | .inl _, t | .inr _, t => (cons.inj (cons.inj (cons.inj (of_decide_eq_true (Bool.and_eq_true_iff.1 t).2)).2).2).1
attribute [local irreducible] Gt.ok Gt.Loc Gt.Lists Gt.nm Gt.Vf nodeR RootCheck.topB fitB fitS checkSv AllSK DecSK tabSv rt digest DerivationTables.Svc SlhRegistry.Svc DerivationTables.Tree SlhRegistry.Tree DerivationTables.Rows SlhRegistry.Rows RecursiveGate.Same in
theorem join (z : Rg) (f : z.fit c s = true) (t : (z.gt c ct a key).ok = true) (n : c.ts = 1) {I chw k0} (e : c.instQ n c.chid QuadByteHash.p12 = I ∧ c.chid = chw ∧ DerivationTables.cE c = k0) :
    (∀ Q : ℕ, Q ≤ 2 ^ 131 → TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ AllSK chw ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ 140) + 1 / 2 * Q ^ 2 / 2 ^ 256))) ∧ ∀ G, AllSK chw G → ∃ ts : Asg → _, let Y := fun w => rt I.x.o ChildRows.KA0 ((c.tabSv (ts w)).calls I.x.o)
    (∀ w, ∀ x ∈ Y w, domD x) ∧ ∀ Cs r o P p e j B, Same Cs G → let g := z.gt c ct a key; let y := g.nm r o P p e; r.top = 65 → RootCheck.topB key g.S r 65 j = true → nodeR o P r true e g.Vf p = true → g.Loc (g.Blocks Cs) B y.2 y.1 →
      ∃ l, g.Lists (g.Blocks Cs) B y.1 l ∧ (∀ w, (3, w) ∈ z.rq l → c.DecSK G (w ∘ s.hm.c) (ts w)) ∧ ∀ D, (∀ w, (3, w) ∈ z.rq l → Y w ⊆ D) → z.Owes c I (z.rq l) G (rt I.x.o (k0 9) D) (digest o r true (anc o p) (opens o P p) e) := by
  obtain ⟨rfl, rfl, rfl⟩ := e; obtain ⟨S, z⟩ | ⟨S, z⟩ := z <;> obtain ⟨f, v⟩ := Bool.and_eq_true_iff.1 f <;> have u := (of_decide_eq_true (Bool.and_eq_true_iff.1 v).2).1
  · exact (svc n v).imp_right fun k G d => (k G d).imp fun ts k => ⟨fun w => (k w).1, fun Cs r o P p e j B m q x y h => (treeG f t m q x y h).imp fun l h =>
      have b := fun w i => (k w).2 (h.1.2.1 (3, w) i).1.2 ((h.1.2.1 _ i).2 u); ⟨h.2, fun w i => (b w i).1, fun D d => ⟨h.1.1, fun w i => (b w i).2 D (d w i)⟩⟩⟩
  · exact (SlhRegistry.svcS n v).imp_right fun k G d => (k G d).imp fun ts k => ⟨fun w => (k w).1, fun Cs r o P p e j B m q x y h => (treeS f t m q x y h).imp fun l h =>
      have b := fun w i => (k w).2 (h.1.2.1 (3, w) i).1.2 ((h.1.2.1 _ i).2 nofun u); ⟨h.2, fun w i => (b w i).1, fun D d => ⟨h.1.1, fun w i => (b w i).2 D (d w i)⟩⟩⟩
end Rg
variable {σ τ ρ : Type} (b : Ln3 σ τ ρ) (l : List (Ln3 σ τ ρ)) (sh : TowerProofs.Rows.D → Rgy) (ex : TowerProofs.Rows.D → Ex) (m : PS W4) (cap cbLn : ℕ) (L : Lim) (z : TowerProofs.Rows.D → Rg) (ct : TowerProofs.Rows.D → ℕ → LedgerRules.BackendDecider.CarryBlocks.Ct) (sv : TowerProofs.Rows.D → DerivationTables.AdQ) (ad : TowerProofs.Rows.D → ℕ → RecursiveVerifier.NodeText.S → _root_.GenericNodeText.AdC)
/-- one row: fit, the gate test, the node's record, the order of both children -/
def stRow (c : Cfg) (p : TowerProofs.Rows.D) : Bool := let k := decW ⟨p.a, p.b, p.c, p.d⟩; let g := (z p).gt c (ct p) (ad p) k
  ((z p).fit c (sv p) && g.ok && RootCheck.topB k g.S (rgy sh p) 65 ((sh p).rk + 2)) && ((RootCheck.rootB k g.k g.S 65 11 7 && MaskedVerifierText.firstOk (HiddenChild.text (HiddenChild.SP c.chid)) 62) &&
    (IndexedVerifierText.firstOk (ServiceTables.text (ServiceTables.SP c.chid)) 29 && let f := fun r : Rgy => [r.n, r.rk, r.pool, r.blk]; f (sh p) = f (RootCheck.rgy k g.k g.S 65 11)))
def stAll : Bool := mixUnion b l sh ex m cap cbLn L z ct && (b :: l).all fun x => stRow sh z ct sv ad x.2.1.c x.2.1.pin
variable {b l sh ex m cap cbLn L z ct sv ad}
set_option maxHeartbeats 800000 in
attribute [local irreducible] DevL tabOk recRows LostP OrBreak BrkD kA AllK AllSK DecSK tabSv digest hdr rt DerivationTables.cE KeyHit Rg.ok Rg.pool Rg.cal Rg.Dec Rg.LostC Rg.Owes Rg.Fills Rg.gt Rg.fit Rg.rq Gt.ok Gt.Loc Gt.Lists Gt.nm Gt.Vf nodeR RootCheck.topB MaskedVerifierText.firstOk IndexedVerifierText.firstOk RootCheck.rootB RootCheck.rgy in
/-- rec_slh, with its hypotheses on trees, regions and the service proofs supplied by Rg.join. The members of each tree are the tables that the list of calls names. Extraction enters as the hypothesis Loc. -/
theorem slh_chain (o : stAll b l sh ex m cap cbLn L z ct sv ad = true) : ∃ k : tabOk b l = true, let h := tab_el k; let cs := cfg b l; let I := I0 h; let c := cs 0; let F := fam h QuadByteHash.p12; let A := tableOf b l ex m cap
    let p := fun t => (rw b l (idx l t)).pin; let g := fun t => rgy sh (p t); let Γ := fun t => (z (p t)).gt (cs t) (ct (p t)) (ad (p t)) (decW (g t).key)
    (∀ t, (Γ t).ok = true) ∧    (∀ Q : ℕ, Q ≤ 2 ^ 131 → TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ AllK c.chid ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ 160) + 1 / 2 * Q ^ 2 / 2 ^ 256))) ∧
    (∀ Q : ℕ, Q ≤ 2 ^ 131 → TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ AllSK c.chid ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ 140) + 1 / 2 * Q ^ 2 / 2 ^ 256))) ∧
    ∀ G, AllK c.chid G → AllSK c.chid G → ∃ (tb : ℕ → _) (ts : ℕ → Asg → _), ∀ (st : LedgerRules.Bytes → LedgerRules.Bytes) Ck ln v0 sub must, let q := laneC b l ln v0 sub must
    ∀ ls ch s Ak Q, AccX I c.P (H0 cs) (schC cs) (brAt b l ex) (fun _ => L) (laneNet (primL ln v0) I.o q) Ck (fun t y => sealOk I.o (cs t).P (g t) (Γ t).Vf st y.1 y.2) ls ch s Ak Q →
    ∀ Cs, Same Cs G → let Bl := WB realC Cs; let M := fun y : ℕ × Pack W4 × LedgerRules.Bytes => (Γ y.1).nm (g y.1) I.o (cs y.1).P y.2.1 (st y.2.2).tail; (∀ y ∈ Q, (Γ y.1).Loc ((Γ y.1).Blocks Cs) Bl (M y).2 (M y).1) →
    ∃ X : ℕ × Pack W4 × LedgerRules.Bytes → List (ℕ × Asg), (∀ y ∈ Q, (Γ y.1).Lists ((Γ y.1).Blocks Cs) Bl (M y).1 (X y)) ∧ let W := fun y => (z (p y.1)).rq (X y)
    let Ds := Q.flatMap fun y => ((W y).filter (·.1 = 3)).flatMap fun x => rt I.x.o ChildRows.KA0 (((cs y.1).tabSv (ts y.1 x.2)).calls I.x.o)
    let vs := viewsM I.o c.P (ch.map (mb I.o)); let as := (archS I.o c.P (H0 cs) F.sch (ch.map (mb I.o))).ancs
    let ob := fun y => (z (p y.1)).pool (cs y.1) I (W y); let sp := fun y => (ob y).flatMap (·.2.2)
    let D := ((range (3 + 5)).map fun j => ca (emp I.o j) (emp I.o j)) ++ (ancsC I.o c.P as ++ filesCQuad I.o false (setOf c.P false vs) (c.P.x vs.length)) ++
      (Q.flatMap (fun y => (evH I.o (F.at' y.1) y.2.1 (sp y) []).own I.o (F.at' y.1) 4094 y.2.1 ++ (sp y).flatMap (·.calls I.o c.d 1)) ++
        (Q.flatMap (fun y => (z (p y.1)).cal (cs y.1) I (tb y.1) (W y)) ++ Ds))
    let E := rt I.x.o (DerivationTables.cE c 9) D
    (∀ y ∈ Q, ∀ w, (3, w) ∈ W y → (cs y.1).DecSK G (w ∘ (sv (p y.1)).hm.c) (ts y.1 w)) ∧
    (∀ y ∈ Q, (z (p y.1)).Dec (cs y.1) (tb y.1) (W y) G) ∧ ∀ Sh Bx, Sm Bx → let lz := ls.map fun x => (cutG x).1; let BL := laneB I.o q Sh Bx (lblks I.o c.P lz ch)
    OrBreak shaW (shaIn ln) (shaH ln) (zero I.o) (BL.map toW) ([] : List Unit) (fun _ => []) (LaneSafe I.o c.P q (q.lim BL) Sh lz ch s.2.1 ∧ BrkD c.nt c.chid c.chid QuadByteHash.p12 D
      ((KeyHit I E ∨ ∃ y ∈ Q, (z (p y.1)).LostC (cs y.1) (W y) ∨ LostP c.nt c.chid ((g y.1).n, hdr I.o (g y.1) true (anc I.o y.2.1) (opens I.o (F.at' y.1) y.2.1) (st y.2.2).tail) (ob y)) ∨
      ∃ R0, ∀ R ≥ R0, DevL h A (fun t ws u => ∃ y ∈ Q, y.1 = t ∧ (z (p t)).Fills (cs t) I (W y) ws u) ch D Q (fun y => (sp y).flatMap (·.base)) R)) := by
  obtain ⟨o, r⟩ := Bool.and_eq_true_iff.1 o; obtain ⟨k, a, H⟩ := rec_slh o; refine ⟨k, ?_⟩; intro h cs I c F A p g Γ
  replace r := fun t => by simpa only [Bool.and_eq_true] using (Bool.and_eq_true_iff.1 (all_eq_true.1 r _ (row_mem b l (idx l t)))).1
  have tp := fun t => Rg.top _ (all_eq_true.1 (Bool.and_eq_true_iff.1 o).2 _ (row_mem b l (idx l t)))
  have j := fun t => Rg.join (c := cs t) (I := I) (chw := c.chid) (z (p t)) (r t).1.1 (r t).1.2 (next_el h t).2.1 ⟨(inst_eq h t).1, (next_el h t).2.2.2.2.2.2.1, (inst_eq h t).2⟩
  refine ⟨fun t => (r t).1.2, a, (j 0).1, fun G ak as => ?_⟩
  obtain ⟨tb, H⟩ := H G ak; choose ts d j using fun t => (j t).2 G as
  refine ⟨tb, ts, fun st Ck ln v0 sub must ls ch s Ak Q ac Cs sm u => ?_⟩
  choose! X x1 x2 x3 using fun y (v : y ∈ Q) => j y.1 Cs (g y.1) _ _ _ _ _ _ sm (tp y.1) (r y.1).2 (Bool.and_eq_true_iff.1 (ac.cy y v)).2 (u y v)
  exact ⟨X, x1, ⟨x2, H st Ck _ ln v0 sub must ls ch s Ak Q ac _ _ (forall_mem_flatMap.2 fun y _ => forall_mem_flatMap.2 fun x _ => d _ _) fun y v => by
    rw [show F.at' y.1 = (cs y.1).P from (next_el h y.1).2.2.1]; exact x3 y v _ fun w i _ q => mem_append_right _ (mem_append_right _ (mem_append_right _ (mem_flatMap.2 ⟨y, v, mem_flatMap.2 ⟨_, mem_filter.2 ⟨i, rfl⟩, q⟩⟩)))⟩⟩
#print axioms slh_chain
end CompiledCircuits.Cfg
