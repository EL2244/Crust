import RecursiveGate.ClosedWideTest
import RecursiveGate.ClosedInstanceEnd
import RecursiveGate.HonestWideFile
import UnpinnedLevels.HonestFileTable
import RecursiveGate.ListedVerifiers
/-! THE CLOSED INSTANCE with wide members: the test gives every premise of Gt.bytesL, on the log of the honest provers' real calls; Ex (other logs) stays a premise. -/
set_option linter.deprecated false
namespace RecursiveGate
open TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.WholeMessageStep _root_.GenericNodeText RootCheck HonestCodewords LedgerRules.RecursiveRows
open CompiledCircuits (realC)
variable {R : Rg} {g : Gt} {n j : ℕ} {F : ℕ → Fil} {E : Array Cx} {find : UInt64 → ℕ} {ix : K → ℕ} {r : Rgy} {o : LedgerRules.Ops LedgerRules.ChainCircuits.W4} {one many : ℕ} {blk : Bool} {a : LedgerRules.ChainCircuits.W4} {ws : List (List LedgerRules.ChainCircuits.W4)}
theorem treeW_eq {l} (h : l < 16) : treeW R F (16 * j + l) = (trsW R F j).getD l noT := by rw [treeW, show (16 * j + l) / 16 = j by omega, show (16 * j + l) % 16 = l by omega]
attribute [local irreducible] honP honW honU rowsB walkX asg Pf.T0 Pf.T1 Pw.Y Pu.Y treeW in
theorem hon_j (k : R.Ok) (np : find ⟨R.key.a⟩ < 2 ^ 40 ∧ E.size ≤ find ⟨R.key.a⟩) (h : honJ R g F E find j = true) : (F j).id ∈ R.ids ∧
    let y := (obW R F j).nm (xof cF) R g.VA g.X; let B := WB realC (Calls (treeW R F) E find); y.id = (F j).id → (R.st y).l = (walkX E find (uD R.key) (F j).st).1.l → R.Acc B y → R.Named B y (obW R F j).w := by
  simp only [honJ, Bool.and_eq_true, decide_eq_true_eq] at h; obtain ⟨⟨m, q⟩, w⟩ := h
  refine ⟨m, ?_⟩; dsimp only; have e := nm_x (R := R) (h := xof cF) (V := g.VA) (X := g.X) (obW R F j); generalize (obW R F j).nm (xof cF) R g.VA g.X = y at e ⊢
  intro d u; have f := @treeW_eq R j F; replace q := (congrArg _ e).trans q; show _ → R.Named _ y (asg (stv R (F j).id) _); unfold trsW at f
  cases x : Sx.un (R.sh (F j).id) <;> rw [x] at w f; swap
  · obtain ⟨z, w⟩ := Bool.and_eq_true_iff.1 w; have z := of_decide_eq_true z; have v := show stv R (F j).id = _ from congrArg (Option.elim · _ _) x
    exact hon_fileU (P := puF R F _ j) k (d ▸ x) ⟨z.2.1, v.le, z.2.2.1, z.2.2.2.trans_eq (congrArg (· * _) v).symm⟩ ⟨⟨rfl, rfl, rfl⟩, rfl, congrArg R.lay.en d.symm⟩ np (fun l v => f (by omega)) w (Rg.l_inj u) (d ▸ q)
  have pn : (Sx.s (R.sh (F j).id)).lv = [] := head?_eq_none_iff.1 (Option.map_eq_none_iff.1 x)
  rw [stv, x, Option.elim_none] at q ⊢; rw [← d] at q
  cases s : R.sh (F j).id <;> rw [s] at w f pn <;> simp only [Sum.elim_inl, Sum.elim_inr, Bool.and_eq_true, decide_eq_true_eq] at w f <;> rw [← d] at s
  · rw [if_neg (by simp [s])] at q; exact hon_file (P := pfF R F j) k s pn w.1 ⟨by rw [pfF, Rg.s, ← d, s]; rfl, by rw [pfF, Rg.s, ← d, s]; rfl, congrArg R.lay.en d.symm⟩ np ⟨f (l := 0) (by omega), f (by omega)⟩ w.2 (Rg.l_inj u) q
  · rw [if_pos (by simp [s])] at q; exact hon_fileW (P := pwF R F _ j) k s pn w.1.2 ⟨rfl, rfl, rfl, rfl, congrArg R.lay.en d.symm⟩ np (fun l v => f (by omega)) w.2 (Rg.l_inj u) q
theorem nm_cg {h X} {V U : ℕ → ℕ → Vr} {x : Obj} (e : V x.id x.rank = U x.id x.rank) : x.nm h R V X = x.nm h R U X ∧ x.pre h R V X = x.pre h R U X := by unfold Obj.nm Obj.pre Obj.ρ; rw [e]; exact ⟨rfl, rfl⟩
theorem va_eq {i} (_ : g.wd i = false) (q) : g.VA i q = g.V i q := rfl
variable {Ex : ℕ → Asg → Prop} (t : g.ok = true) (h : closedW g n F E find ix r o one many blk a ws = true) (l : ∀ j < n, Ex (F j).id ((g.rd Ex).nar (F j).id (obW g.R F j).w))
include t h l
attribute [local irreducible] shOf nodeOk txt _root_.GenericNodeText.kd _root_.GenericNodeText.hd slots LedgerRules.BackendDecider.CarryBlocks.rdW CompiledCircuits.tableC CompiledCircuits.glueC instOk honJ name RootCheck.calls Obj.nm Obj.pre Obj.m RootCheck.head walkX clW Calls inE Gt.V vrA treeW asg xof cF Rg.Named Rg.Acc
theorem closedW_ok : let B := WB realC (Calls (treeW g.R F) E find); let y := name (xof cF) g.R g.V (F 0).e o r one many blk a ws; let v := (obW g.R F 0).w
    ¬ sig.Col B ∧ (∀ x ∈ calls (xof cF) g.R g.V (F 0).e o r one many blk a ws, Has (xof cF) B x) ∧ g.R.Named B y v ∧ g.R.Gd (g.rd Ex) B (tabX g.R (obW g.R F) ix) y.id v := by
  replace h : clW g.R g n F E find ix r o one many blk a ws = true := by simp only [closedW, memo_eq] at h; exact h
  simp only [clW, Bool.and_eq_true, decide_eq_true_eq, par_eq, Array.all_eq_true_iff_forall_mem, Array.forall_mem_map, Array.mem_range, id] at h
  obtain ⟨⟨⟨p, np, z, e1, e2, e3, e4⟩, i⟩, h⟩ := h; have k := (Gt.sp t).1; replace h := fun j u => hon_j (okR_ok k) np (h j u)
  obtain ⟨q1, -, q2, q3, q4⟩ := inst (Cl := Calls (treeW g.R F) E find) (mem := fun u => inE E find (ofCu u)) (cap := g.cap) (c := cF) (fun u h => cu_of u ▸ inE_ok h) (Gt.reads Ex t) rfl
    (fun i w e b => b.imp_right fun b u v => let ⟨_, _, _, j, l, p, q⟩ := b u v; mem_filterMap.2 ⟨j, mem_range.2 l, (if_pos p).trans (congrArg some q.symm)⟩) (slots_g t) (congrArg _ cF_eq) (fun _ _ => by rw [cF_eq]) hon_nc
    (hon_np (k := uD g.R.key) np) i (fun j u => ⟨have ⟨s, m, e, _⟩ := Gt.row t (h j u).1; (show s.id = (obW g.R F j).id from e) ▸ ⟨(fine k m).1, fineA k m _⟩, (h j u).2, l j u⟩) 0 p
  obtain ⟨u, v⟩ := name_eq (h := xof cF) (V := g.V) (x := obW g.R F 0) e1 e2 e3 e4; obtain ⟨c, d⟩ := nm_cg (R := g.R) (h := xof cF) (X := g.X) (x := obW g.R F 0) (va_eq z _)
  rw [c, ← u] at q1 q2; rw [d, ← v] at q4
  exact ⟨hon_nc, q4, q2, (congrArg₂ _ q1.symm (if_neg (Bool.eq_false_iff.1 z))).mp q3⟩
/-- so bytesL gives its end on these bytes -/
theorem closedW_end {s} (f : [r.top, one, many].all (g.top r) = true) (c : check (xof cF) (F 0).e o r one many (Vf (xof cF) g.R g.V) blk s = true) (p : parse s = some (a, ws)) :
    g.End Ex (WB realC (Calls (treeW g.R F) E find)) (tabX g.R (obW g.R F) ix) (name (xof cF) g.R g.V (F 0).e o r one many blk a ws) (obW g.R F 0).w := by
  obtain ⟨_, _, q, -, u⟩ := Gt.bytesL t (Ex := Ex) (X := tabX g.R (obW g.R F) ix) f c; cases p.symm.trans q; have ⟨b, d, e, k⟩ := closedW_ok t h l; exact (u _ _ b d e k).2
#print axioms closedW_ok
#print axioms closedW_end
end RecursiveGate
