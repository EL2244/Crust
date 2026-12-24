import RecursiveGate.ClosedInstanceTest
import RecursiveGate.HonestLog
/-! THE CLOSED INSTANCE: the test gives every premise of Gt.bytesL, on the log of the honest provers' real calls; Ex (other logs) stays a premise. -/
set_option linter.deprecated false
namespace RecursiveGate
open TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.WholeMessageStep _root_.GenericNodeText RootCheck HonestCodewords LedgerRules.RecursiveRows
open CompiledCircuits (realC)
variable {R : Rg} {g : Gt} {n j : ℕ} {F : ℕ → Fil} {E : Array Cx} {find : UInt64 → ℕ} {ix : K → ℕ} {r : Rgy} {o : LedgerRules.Ops LedgerRules.ChainCircuits.W4} {one many : ℕ} {blk : Bool} {a : LedgerRules.ChainCircuits.W4} {ws : List (List LedgerRules.ChainCircuits.W4)}
theorem nm_x {h V X} (x : Obj) : (x.nm h R V X).x = 1 :: (x.d h R X).l ++ [.ofNat 64 x.id, .ofNat 64 x.rank, 0] := rfl
theorem hon_i (k : R.Ok) (np : find ⟨R.key.a⟩ < 2 ^ 40 ∧ E.size ≤ find ⟨R.key.a⟩) (h : honI R g F E find r j = true) : g.top { r with n := 10 + 3 * (R.np (F j).id + 1) } (F j).id = true ∧
    let y := (obF F j).nm (xof cF) R g.V g.X; let B := WB realC (Calls (trees (pfF R F)) E find); y.id = (F j).id → (R.st y).l = (walkX E find (uD R.key) (F j).st).1.l → R.Acc B y → R.Named B y (asg 208 (F j).w) := by
  simp only [honI, Bool.and_eq_true, decide_eq_true_eq] at h; obtain ⟨⟨⟨⟨s, x⟩, m⟩, q⟩, w⟩ := h
  refine ⟨m, ?_⟩; have e := nm_x (R := R) (h := xof cF) (V := g.V) (X := g.X) (obF F j); generalize (obF F j).nm (xof cF) R g.V g.X = y at e ⊢
  exact fun d u => hon_file (P := pfF R F j) k (by rw [d]; exact s.1) s.2 x ⟨rfl, rfl, congrArg R.lay.en d.symm⟩ np (trees_eq j) w (Rg.l_inj u) (by rw [d, e]; exact q)
theorem name_eq {h V X} {x : Obj} (e1 : idH r one many blk ws = x.id) (e2 : r.rk + 1 + blk.toNat = x.rank) (e3 : r.ka = X.ka) (e4 : RootCheck.head x.e o r one many blk a ws = x.m R) :
    name h R V x.e o r one many blk a ws = x.nm h R V X ∧ calls h R V x.e o r one many blk a ws = (x.pre h R V X).2 := by unfold name RootCheck.calls cρ; rw [e1, e2, e3, e4]; exact ⟨rfl, rfl⟩
variable {Ex} (t : g.ok = true)
include t
attribute [local irreducible] shOf nodeOk txt _root_.GenericNodeText.kd _root_.GenericNodeText.hd slots LedgerRules.BackendDecider.CarryBlocks.rdW CompiledCircuits.tableC CompiledCircuits.glueC instOk honI name RootCheck.calls Obj.nm Obj.pre Obj.m RootCheck.head walkX clR Calls inE Gt.top Gt.V trees asg xof cF Rg.Named Rg.Acc
theorem slots_g : ∀ i ∈ g.R.ids, ∀ w, (g.rd Ex).Rows i w → w4 ((g.rd Ex).hd i w) 2 = g.R.key → ((g.rd Ex).kd i w).map g.R.sl = slots g.R g.X tv g.a i w := fun i m w r =>
  slots_eq (node_ok (tv_ok (okR_ok (Gt.sp t).1)) (fun _ _ _ _ _ _ _ h => CompiledCircuits.real_graph _ _ _ _ _ _ _ h.1) (Bool.and_eq_true_iff.1 ((Gt.sp t).2.2 i m)).1 r.1 (blk_bk r.2.1) (by have := r.2.2; split_ifs at this ⊢; exacts [this, ren_no this])).1
theorem closed_ok (h : closed g n F E find ix r o one many blk a ws = true) (l : ∀ j < n, Ex (F j).id (asg 208 (F j).w)) :
    let B := WB realC (Calls (trees (pfF g.R F)) E find); let y := name (xof cF) g.R g.V (F 0).e o r one many blk a ws; let v := asg 208 (F 0).w
    ¬ sig.Col B ∧ (∀ x ∈ calls (xof cF) g.R g.V (F 0).e o r one many blk a ws, Has (xof cF) B x) ∧ g.R.Named B y v ∧ g.R.Gd (g.rd Ex) B (tabX g.R (obF F) ix) y.id v := by
  replace h : clR g.R g n F E find ix r o one many blk a ws = true := by simp only [closed, memo_eq] at h; exact h
  simp only [clR, Bool.and_eq_true, decide_eq_true_eq, all_eq_true, mem_range] at h
  obtain ⟨⟨⟨p, np, e1, e2, e3, e4⟩, i⟩, h⟩ := h; replace h := fun j u => hon_i (okR_ok (Gt.sp t).1) np (h j u); have m := fun j u => Gt.tops Ex t (h j u).1
  obtain ⟨q1, -, q2, q3, q4⟩ := inst (Cl := Calls (trees (pfF g.R F)) E find) (mem := fun u => inE E find (ofCu u)) (cap := g.cap) (c := cF) (fun u h => cu_of u ▸ inE_ok h) (Gt.reads Ex t) rfl
    (fun i w e b => b.imp_right fun b u v => let ⟨_, _, _, j, l, p, q⟩ := b u v; mem_filterMap.2 ⟨j, mem_range.2 l, (if_pos p).trans (congrArg some q.symm)⟩) (slots_g t) (congrArg _ cF_eq) (fun _ _ => by rw [cF_eq]) hon_nc
    (hon_np (k := uD g.R.key) np) i (fun j u => ⟨⟨(m j u).1.1, (m j u).1.2.1 _⟩, (h j u).2, (congrArg _ (congrFun (m j u).2 _)).mpr (l j u)⟩) 0 p
  obtain ⟨u, v⟩ := name_eq (h := xof cF) (V := g.V) (x := obF F 0) e1 e2 e3 e4
  rw [← u] at q1 q2; rw [← v] at q4
  exact ⟨hon_nc, q4, q2, (congrArg₂ _ q1.symm (congrFun (m 0 p).2 _)).mp q3⟩
/-- so bytesL gives its end on these bytes -/
theorem closed_end {s} (f : [r.top, one, many].all (g.top r) = true) (c : check (xof cF) (F 0).e o r one many (Vf (xof cF) g.R g.V) blk s = true) (p : parse s = some (a, ws)) (h : closed g n F E find ix r o one many blk a ws = true)
    (l : ∀ j < n, Ex (F j).id (asg 208 (F j).w)) : g.End Ex (WB realC (Calls (trees (pfF g.R F)) E find)) (tabX g.R (obF F) ix) (name (xof cF) g.R g.V (F 0).e o r one many blk a ws) (asg 208 (F 0).w) := by
  obtain ⟨_, _, q, -, u⟩ := Gt.bytesL t (Ex := Ex) (X := tabX g.R (obF F) ix) f c; cases p.symm.trans q; have ⟨b, d, e, k⟩ := closed_ok t h l; exact (u _ _ b d e k).2
#print axioms closed_ok
#print axioms closed_end
end RecursiveGate
