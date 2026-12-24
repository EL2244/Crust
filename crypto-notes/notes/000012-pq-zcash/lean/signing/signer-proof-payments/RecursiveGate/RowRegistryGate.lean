import RecursiveGate.Ends
import ServiceChild.PortStepsTest
import LedgerRules.ClosedTestGood
import LedgerRules.WideBlockTest
import ServiceChild.WitnessDecode
import SignerRow.Blake3Instances
/-! THE GATE for the row registry: forms of checkW_ok (vfW_ok, on Vf directly) and nodeK (Gt.nodeW, any open words), gtH .. endH, treeG. -/
set_option linter.deprecated false
namespace RecursiveGate.RootCheck
open CompiledCircuits TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren RecursiveVerifier.WholeMessageStep RecursiveVerifier.ProductDecider LedgerRules.RecursiveRows
theorem vfW_ok {h R V e o one many blk a ws B} {g : Rgy} (f : Top R V g (idH g one many blk ws)) (c : Vf h R V (idH g one many blk ws) (g.rk + 1 + blk.toNat) (h g.ka (head e o g one many blk a ws) 0).1 e = true) (b : ∀ x ∈ calls h R V e o g one many blk a ws, Has h B x) :
    let n := name h R V e o g one many blk a ws; n.id = idH g one many blk ws ∧ R.Acc B n ∧ R.Tru n := by
  obtain ⟨f, v, k, l, u⟩ := f
  have p := has_pa (by rw [head_len (by omega)]; exact u) (b _ (.head _))
  have q : head e o g one many blk a ws = .ofNat 64 (idH g one many blk ws) :: .ofNat 64 (g.rk + 1 + blk.toNat) :: (R.key.l ++ (LedgerRules.ChainCircuits.encW (o.H LedgerRules.ChainCircuits.DomainTagNumber.it [tree1 o ws, a])).l ++ acc (R.nb (idH g one many blk ws)) (R.ib (idH g one many blk ws)) e) := by
    rw [acc_eq (by simp only [Vf, vf, Bool.and_eq_true, decide_eq_true_eq] at c; exact c.1.1.2), head, l, R_add]
    exact congrArg₂ _ rfl (congrArg₂ _ rfl (congrArg₂ _ (by unfold LedgerRules.RecursiveRows.hdr; rw [k]; rfl) (R_cg fun j _ => by rw [LedgerRules.RecursiveRows.hdr, getD_eq_default _ _ (Nat.le_add_right 10 j), Nat.add_sub_cancel_left])))
  have := vf_ok f (v _) (t := (LedgerRules.ChainCircuits.encW (o.H LedgerRules.ChainCircuits.DomainTagNumber.it [tree1 o ws, a])).l) rfl c fun x m => b x (.tail _ m)
  rw [← q] at this; have := this p; exact ⟨this.1, this.2.1, this.2.2.1⟩
end RecursiveGate.RootCheck
namespace RecursiveGate
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep RecursiveVerifier.ProductDecider LedgerRules.BackendDecider LedgerRules.RecursiveRows CompiledCircuits RecursiveGate.RootCheck
open LedgerRules.ChainCircuits (W4 encW)
/-- name and messages of the node's check on the words ws -/
def Gt.nmW (g : Gt) (r : Rgy) (o : LedgerRules.Ops W4) (a : W4) (ws : List (List W4)) (e : List UInt8) : Nm × List (List TowerField.K) := (name (xof realC) g.R g.V e o r 0 0 true a ws, calls (xof realC) g.R g.V e o r 0 0 true a ws)
attribute [local irreducible] calls digest Gt.Lists WB Rg.Acc topB in
theorem Gt.nodeW {g : Gt} (t : g.ok = true) {r : Rgy} {o a ws e j Ex B} (f : topB g.key g.S r r.top j = true) (c : g.Vf r.top (r.rk + 2) (digest o r true a ws e) e = true) : let n := g.nmW r o a ws e
    g.Loc Ex B n.2 n.1 → n.1.id = r.top ∧ uD n.1.d = digest o r true a ws e ∧ ∃ l, g.Lists Ex B n.1 l := fun h =>
  have p := top_ok (Gt.sp t).1 f; have ⟨i, u, _⟩ := vfW_ok (R := g.R) (V := g.V) (B := B) (one := 0) (many := 0) (blk := true) p.1 (by rw [RootCheck.digest_eq p.2]; exact c) h.2.1; ⟨i, RootCheck.digest_eq p.2, Gt.lists t f i h u⟩
namespace NodeGate
open PaymentCircuits
variable [S : PaymentCircuits.Shp] (c : CompiledCircuits.Cfg) (z : PaymentCircuits.Fs) (ct : ℕ → CarryBlocks.Ct) (a : ℕ → NodeText.S → GenericNodeText.AdC) (key : W4)
/-- the row registry, any numbers -/
def gtH : Gt := ⟨key, z.k, reg z.b, kids, { fxH c with lo := rk, hi := rk, dom := fun i => (shape i)[6]! / 2 ^ 32 }, z.d.xb, ct, fun i => pc (z.d.f i), a⟩
def fitB : Bool := ids.all fun i => decide ((shape i)[8]! = 7) = PaymentCircuits.wide i ∧ capE (shape i) - zbE (shape i) = cap i
/-- rows, links; the block calls lie in G -/
def TrH (G : Cu → Prop) (l : List (ℕ × Asg)) : Prop := (∀ x ∈ l, (x.1 ∈ ids ∧ Rows z.b z.d.xb x.1 x.2) ∧ ∀ u, GenericNodeText.On (Blk (cap x.1) x.2) u → G u) ∧ FrameRows.Links (l.map (ob c z.b z.d.f true))
variable {c z ct a key}
theorem endH (f : fitB = true) (t : (gtH c z ct a key).ok = true) {G B X b l} : let g := gtH c z ct a key; let Ex := g.Blocks G; (g.rd Ex).Lk l → (∀ y ∈ l, g.R.In (g.rd Ex) B X b y) → TrH c z G l := by
  intro g Ex k y
  have lk : ∀ {l : List _}, (g.rd Ex).Lk l → FrameRows.Links (l.map (ob c z.b z.d.f true)) := fun {l} h => by
    induction l with | nil => trivial | cons _ _ j => exact ⟨fun _ s m => have ⟨_, u, e⟩ := h.1 s m; ⟨_, List.mem_map_of_mem u, e⟩, j h.2⟩
  refine ⟨fun x m => ?_, lk k⟩
  obtain ⟨-, u, r, -, d⟩ := y x m; have u' : sp z.b x.1 ∈ g.S := List.mem_toArray.2 (List.mem_map_of_mem u); have e : spec g.S x.1 = sp z.b x.1 := spec_mem (regOk_sp (okB_sp (okR_b (Gt.sp t).1)).1).2.2.2 u'
  have q := of_decide_eq_true (List.all_eq_true.1 f _ u)
  refine ⟨⟨u, ?_⟩, (show g.cap x.1 = cap x.1 by rw [Gt.cap, e]; exact q.2) ▸ d.ex⟩; replace r : g.Rows _ _ := r; unfold Gt.Rows Gt.cap Gt.wd at r; rwa [e, show (sp z.b x.1).wide = _ from q.1, show capE (sp z.b x.1).e - zbE (sp z.b x.1).e = _ from q.2, show g.R.C x.1 = z.b x.1 from (okB_id (okR_b (Gt.sp t).1) u').1.1] at r
/-- THE TEST of the gate on one row; r = the node's record -/
def gateU (c : CompiledCircuits.Cfg) (z : PaymentCircuits.Fs) (ct : ℕ → CarryBlocks.Ct) (a : ℕ → NodeText.S → GenericNodeText.AdC) (r : Rgy) : Bool := let k := LedgerRules.ChainCircuits.decW r.key; (fitB && (gtH c z ct a k).ok && topB k (reg z.b) r 65 (rk 65)) && ((rootB k z.k (reg z.b) 65 11 7 && CompiledCircuits.MaskedVerifierText.firstOk (HiddenChild.text (HiddenChild.SP c.chid)) 62) &&
  (IndexedVerifierText.firstOk (ServiceTables.text (ServiceTables.SP c.chid)) 29 && let f := fun r : Rgy => [r.n, r.rk, r.pool, r.blk]; f r = f (rgy k z.k (reg z.b) 65 11)))
/-- the named tables: rows, links, calls in Cs, a seal at the node's digest -/
theorem treeG {r o b ws e j B Cs} (u : fitB = true) (t : (gtH c z ct a key).ok = true) : let g := gtH c z ct a key; let n := g.nmW r o b ws e; let Ex := g.Blocks Cs
    r.top = 65 → topB key g.S r 65 j = true → g.Vf r.top (r.rk + 2) (digest o r true b ws e) e = true → g.Loc Ex B n.2 n.1 → ∃ l, (TrH c z Cs l ∧ ∃ w, (65, w) ∈ l ∧ digest o r true b ws e = Leaf.d4 w 169) ∧ g.Lists Ex B n.1 l := by
  intro g n Ex q f k h; obtain ⟨i, d, l, w⟩ := Gt.nodeW t (q ▸ f) k h; obtain ⟨v, X, L, rfl, x, y, m⟩ := id w
  exact ⟨_, ⟨endH u t y fun _ u => (m _ u).1, v, by rw [i, q]; exact .head _, by rw [← d, ← x.2.1.d]; rfl⟩, w⟩
theorem TrH.logs {Cs l G x} (h : TrH c z Cs l) (s : Same Cs G) (m : x ∈ l) (e : cap x.1 = cap 5) : Logs G x.2 := s.logs (e ▸ (h.1 x m).2)
#print axioms treeG
end NodeGate
end RecursiveGate
