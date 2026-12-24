import PlainWords.CircuitMeaning
import RecursiveGate.Ends
/-! END: from the check on bytes, through the closed test, to the plain statements on NAMED tables. No chance is stated here. -/
set_option autoImplicit false
set_option maxRecDepth 20000
namespace PlainRecursion
open LedgerRules.ChainCircuits Kit CompiledCircuits CompiledCircuits.DerivationTables CompiledCircuits.FrameRows LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness List RecursiveGate RecursiveGate.RootCheck RecursiveVerifier.WholeMessageStep LedgerRules.BackendDecider
variable (z : DerivationTables.Fs)
/-- two headers collide or the trap is hit; or two listed calls collide or one gives 0; or each cell of the bundles s is held under the anchor a -/
def Plain (l : List (ℕ × Asg)) (m : ℕ → TowerField.K) (s : List (List Cell)) (a : W4) : Prop := let C := (stamp s a).2 ++ cal z l
  LostP 1 chid (175, m) (DerivationTables.pool testCfg z testInst l) ∨ ¬ Clean C ∨ ∀ c ∈ s.flatten, Held z l C a c
variable {z} {ct : ℕ → CarryBlocks.Ct} {ad : ℕ → RecursiveVerifier.NodeText.S → GenericNodeText.AdC} {key : W4} {Ex : ℕ → Asg → Prop} {B : TowerProofs.Log Wi TowerProofs.ChildLayoutSteps.Cell} (t : recAll testCfg z ct ad key = true) {ev : List UInt8}
local notation "g" => gtH testCfg z ct ad key
theorem hw65 : rowOf (reg z.b) 65 = sp z.b 65 ∧ hw (reg z.b) 65 = 175 := by
  have e : rowOf (reg z.b) 65 = sp z.b 65 := spec_mem (s := sp z.b 65) (by decide : ids.Nodup) (mem_toArray.2 (mem_map_of_mem (by decide)))
  have d : dimB (reg z.b) 5 = 17 := by rw [dimB, reg, foldl_toArray' _ _ _ rfl, foldl_map]; exact (by decide : ids.foldl (fun n i => if i < 2 ^ 5 then max n (shape i)[0]! else n) 0 = 17)
  exact ⟨e, by rw [hw, e, show (sp z.b 65).ib = 5 from rfl, d]; rfl⟩
theorem top65 : topB key (reg z.b) (rg key) 65 3 = true := by
  simp only [topB, hw65, Bool.and_eq_true, decide_eq_true_eq, Array.any_eq_true', Bool.not_eq_true']
  exact ⟨⟨⟨_, mem_toArray.2 (mem_map_of_mem (by decide : 65 ∈ ids)), rfl⟩, (by decide : decide ((shape 65)[8]! = 7) = false)⟩, rfl, rfl, (by decide : 128 < 175), (by decide : 175 ≤ 256), (by decide : rk 65 ≤ 3), rfl⟩
include t
theorem tests : recOk testCfg z key = true ∧ fitB = true ∧ (g).ok = true ∧ rootB key z.k (reg z.b) 65 11 7 = true := by
  simp only [recAll, recWide, Bool.and_eq_true] at t; exact ⟨t.1.1.1.1, t.1.1.2, t.1.2, t.2.1⟩
attribute [local irreducible] recOk Gt.ok Held LostP Clean cal stamp dig in
/-- for a node n with 4 < n.id, every list of named tables is linked and gives the plain statements -/
theorem plain {n l} (i : 4 < n.id) : (g).Lists Ex B n l → Linked z l ∧ ∀ m s a, uD n.d = dig m → decW (Leaf.d4 m 6) = (stamp s a).1 → (∀ c ∈ s.flatten, c.1.g.length = 4) → Plain z l m s a := by
  rintro ⟨v, X, L, rfl, ⟨-, s, -⟩, k, y⟩; obtain ⟨t, f, o, -⟩ := tests t
  have lk : ∀ {l : List _}, ((g).rd Ex).Lk l → FrameRows.Links (l.map (ob testCfg z.b z.d.f true)) := fun {l} h => by
    induction l with | nil => trivial | cons _ _ j => exact ⟨fun _ s m => have ⟨_, u, e⟩ := h.1 s m; ⟨_, mem_map_of_mem u, e⟩, j h.2⟩
  have r : Linked z ((n.id, v) :: L) := ⟨fun x m => by
    obtain ⟨-, u, r, -⟩ := (y x m).1; have u' : sp z.b x.1 ∈ (g).S := mem_toArray.2 (mem_map_of_mem u); have e : spec (g).S x.1 = sp z.b x.1 := spec_mem (regOk_sp (okB_sp (okR_b (Gt.sp o).1)).1).2.2.2 u'
    have q := of_decide_eq_true (all_eq_true.1 f _ u)
    refine ⟨u, ?_⟩; replace r : (g).Rows _ _ := r; unfold Gt.Rows Gt.cap Gt.wd at r
    rwa [e, show (sp z.b x.1).wide = _ from q.1, show capE (sp z.b x.1).e - zbE (sp z.b x.1).e = _ from q.2, show (g).R.C x.1 = z.b x.1 from (okB_id (okR_b (Gt.sp o).1) u').1.1] at r, lk k⟩
  exact ⟨r, fun _ _ _ d e f => (stamp_held t r (y := (n.id, v)) ⟨.head _, i⟩ (d.symm.trans (s.d ▸ rfl)) e).imp_right (Or.imp_right fun u c m => u c m (f c m))⟩
attribute [local irreducible] Plain Gt.Loc Gt.Lists Gt.nm stamp dig Linked in
/-- END, from bodies. The plain Check passes with Lean's verifier; n names its run and lists its messages. On any log B with the closed test's premise, named tables give the plain statements. -/
theorem fin {p} (c : Check key (g).Vf p ev) : let n := (g).nm (rg key) testOps testCfg.P p ev; ∃ a, (∀ y ∈ p, y.2.2 = a) ∧ let s := p.map fun y => cells a y.1; let m := head key (stamp s a).1 ev
    (g).Loc Ex B n.2 n.1 → n.1.id = 65 ∧ uD n.1.d = dig m ∧ ∃ l, (g).Lists Ex B n.1 l ∧ Linked z l ∧ Plain z l m s a := by
  have r := (check_iff (o := testOps) rfl).2 c; obtain ⟨a, -, b2, b3, h, -⟩ := c; replace h := fun y m => (h y m).1
  refine ⟨a, h, fun u => ?_⟩; obtain ⟨i, d, l, v⟩ := Gt.nodeK (tests t).2.2.1 (r := rg key) top65 r u
  rw [anc_eq h b2, dig_eq rfl h b3] at d; have y := plain t (by rw [i]; exact (by decide : 4 < 65)) v
  refine ⟨i, d, l, v, y.1, y.2 _ _ _ d (testInst.real.de _) fun c m => ?_⟩
  obtain ⟨_, i, j⟩ := mem_flatten.1 m; obtain ⟨_, -, rfl⟩ := mem_map.1 i; obtain ⟨_, -, rfl⟩ := mem_map.1 j; rfl
attribute [local irreducible] Plain Gt.Loc Gt.Lists Linked calls H FrameRows.kh bytesOf hw in
/-- END, from the bytes of a statement (anchor, open words), pool (ids 11, 7) or block (65): the same for ANY cells s that open the words -/
theorem finB {blk st} (c : RootCheck.Check key z.k (reg z.b) 65 11 7 testOps blk st ev = true) : let r := rgy key z.k (reg z.b) 65 11; let h := xof realC
    ∃ a ws, parse st = some (a, ws) ∧ let n := name h (g).R (g).V ev testOps r 11 7 blk a ws; (g).Loc Ex B (calls h (g).R (g).V ev testOps r 11 7 blk a ws) n → ∃ l, (g).Lists Ex B n l ∧ Linked z l ∧
      ∀ s : List (List Cell), s.map (fun b => (opens b).map hv) = ws → (∀ c ∈ s.flatten, c.1.g.length = 4) → Plain z l (n.m.getD · 0) s a := by
  intro r h; obtain ⟨a, ws, p, q, i, u⟩ := Gt.gateL (tests t).2.2.1 (tests t).2.2.2 c
  refine ⟨a, ws, p, fun v => (u _ _ v).imp fun _ x => have y := plain t (by refine i ▸ ?_; unfold idH; split_ifs; exacts [(by decide : 4 < 65), by decide, by decide]) x; ⟨x, y.1, fun s e => y.2 _ _ _ ?_ ?_⟩⟩
  all_goals have n : r.n = 175 := hw65.2; have l : (RootCheck.head ev testOps r 11 7 blk a ws).length = 175 := (head_len (by omega)).trans n
  · exact (xof_kh realC kA _ (by rw [l]; decide)).trans (by rw [l]; rfl)
  · simp only [form, Bool.and_eq_true, decide_eq_true_eq] at q
    have w : (stamp s a).1 = testOps.H DomainTagNumber.it [tree1 testOps ws, a] := by rw [tree1, top_eq _ (by rw [length_map]; exact q.1.2), ← e, hH (by decide)]; simp only [map_map, Function.comp_def, word_eq, stamp]
    rw [w, ← testInst.real.de (testOps.H _ _)]; show decW (Leaf.d4 ((RootCheck.head ev testOps r 11 7 blk a ws).getD · 0) 6) = _
    rw [RootCheck.head, n]; generalize testOps = o; rfl
#print axioms plain
#print axioms fin
#print axioms finB
end PlainRecursion
