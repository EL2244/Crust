import LedgerRules.RegistryPoolFrame
import LedgerRules.RegistryCacheSteps
import ServiceChild.KeyedSteps
import LedgerRules.QuadCallCollisions
/-! The listed calls are tagged BLAKE3 calls or well formed history calls, but for bd's keyed steps (tag 1044), which chain from the constant cE 9. -/
namespace CompiledCircuits.DerivationTables
variable [S : CompiledCircuits.DerivationTables.Shp]
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.RecursiveRows LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows List
set_option linter.unusedSectionVars false
def Dom (l : List (Call W4)) : Prop := ∀ a ∈ l, (a.1 < 64 ∨ 68 < a.1 ∧ a.1 < 1044) ∨ WfQuad a.1 a.2
variable {o : LedgerRules.Ops W4} {P : LedgerRules.ChainCircuits.Par} {E : ℕ → W4} {v : Vars W4 U Bool}
theorem dom_cons {a l} : Dom (a :: l) ↔ ((a.1 < 64 ∨ 68 < a.1 ∧ a.1 < 1044) ∨ WfQuad a.1 a.2) ∧ Dom l := forall_mem_cons
theorem dom_app {k l} : Dom (k ++ l) ↔ Dom k ∧ Dom l := forall_mem_append
theorem dom_nil : Dom [] := nofun
theorem dom_flat {α} {l : List α} {f} : Dom (l.flatMap f) ↔ ∀ x ∈ l, Dom (f x) := forall_mem_flatMap
theorem dom_map {α} {l : List α} {f : α → Call W4} : Dom (l.map f) ↔ ∀ x ∈ l, Dom [f x] := by simp [Dom]
theorem un_dom (f : CachedHistory.Un W4) : 68 < (f.c o).1 ∧ (f.c o).1 < 1044 := by unfold CachedHistory.Un.c; split <;> simp
theorem ev_dom : ∀ x p, Dom (evL o x p) | _, [] => nofun | _, s :: p => dom_cons.2 ⟨by unfold st; split <;> simp [ca], ev_dom _ p⟩
theorem full_dom (g) : ∀ k i, Dom (fullL o g k i) | 0, _ => nofun | k + 1, _ => dom_cons.2 ⟨by simp [ca], dom_app.2 ⟨full_dom g k _, full_dom g k _⟩⟩
theorem lift_dom (l) : Dom (liftC o l) := fun a m => .inl (.inl (by
  obtain ⟨_, -, m⟩ := mem_flatMap.1 m; obtain rfl | m := mem_cons.1 m; exact (by decide : DomainTagNumber.an < 64)
  obtain ⟨_, -, rfl⟩ := mem_map.1 m; exact (by decide : DomainTagNumber.sp < 64)))
variable (o) in
/-- each call is in Dom, or a keyed step on a chain from k -/
def Fine (k : W4) (l : List (Call W4)) : Prop := (∀ a ∈ l, a.1 = 1044 ∨ Dom [a]) ∧ l ⊆ rt o k l
theorem Dom.fine {k l} (h : Dom l) : Fine o k l := ⟨fun a m => .inr (forall_mem_singleton.2 (h a m)), sub_rt (fun ⟨_, _⟩ m e => (h _ m).elim (by omega) fun w => by cases w <;> cases e) (Subset.refl _)⟩
theorem Fine.app {k l r} (a : Fine o k l) (b : Fine o k r) : Fine o k (l ++ r) := ⟨forall_mem_append.2 ⟨a.1, b.1⟩, append_subset.2 ⟨List.Subset.trans a.2 (rt_mono (subset_append_left ..)), List.Subset.trans b.2 (rt_mono (subset_append_right ..))⟩⟩
theorem Fine.flat {α k} {f : α → _} : ∀ {l : List α}, (∀ x ∈ l, Fine o k (f x)) → Fine o k (l.flatMap f) | [], _ => Dom.fine nofun | _ :: _, h => (h _ (.head _)).app (Fine.flat (forall_mem_cons.1 h).2)
theorem ln_fine (n i) : Fine o (CachedHistory.cw (val o) E 9) (lnL o P E v n i) := by
  have s : ∀ {D k p s}, stE P o D v k p s n → stL o P v k p s n ⊆ D := fun h _ m => by obtain ⟨j, u, rfl⟩ := mem_map.1 m; exact h j (mem_range.1 u)
  have : ∀ {D} i, lnE P E o D v n i → lnL o P E v n i ⊆ D := fun i h => by induction i with | zero => exact s h | succ i r => exact append_subset.2 ⟨r h.1, s h.2⟩
  refine ⟨fun a m => .inl ?_, this i (ln_of (Subset.refl _)).rt.1⟩
  induction i with | zero => obtain ⟨_, -, rfl⟩ := mem_map.1 m; rfl | succ i r => exact (mem_append.1 m).elim r fun m => by obtain ⟨_, -, rfl⟩ := mem_map.1 m; rfl
variable {c : CompiledCircuits.Cfg} {n : c.ts = 1} {T i w} (ok : c.ok = true) (two : c.two = 0)
local notation "I" => CompiledCircuits.Cfg.instQ c n (CompiledCircuits.Cfg.chid c) QuadByteHash.p12
include ok two
theorem wid {hr ports rs} (l : ports.length = c.m) (h : c.cut.inn (I).o (wordsQuad (val (I).o) hr ports) rs) : Dom (rowsC (I).o c.dQuad rs) ∧ Dom (rowsC (I).x.o c.dQuad rs) := by
  rw [(cut_eq two n).2] at h; have h := ((innerQuad_iff _ _ _ (c.ok_P ok) ..).1 (h.2 _ _ l rfl)).1.1
  constructor <;> intro a m <;> simp only [rowsC, rowCQuad, mem_flatMap, mem_cons, mem_map] at m <;> obtain ⟨r, m, rfl | ⟨_, _, rfl⟩⟩ := m
  exacts [.inr (link_wf c.nt c.chid c.chid QuadByteHash.p12 (h r m)), .inr (tree_wf ..), .inr (link_wf c.nt c.chid c.chid QuadByteHash.p12 (h r m)), .inr (tree_wf ..)]
theorem calP_dom {d} (h : i = 5 → c.cut.inn (I).o (c.cut.R.port (val (I).o) (wit d.q.p.2 decW w)) (rowsT c d.q T w)) : Dom (calP c d (I).o T i w) := by
  refine dom_app.2 ⟨by simp [Dom, or_imp, forall_and], ?_⟩; split; swap; (dsimp only; split <;> simp [Dom])
  have sh := (VIn.shape_iff c.P c.cut.out (c.cut.inp (wit d.q.p.2 decW w))).2 (Tr.vin.unit_ofVars _ _)
  have l : (c.cut.inp (wit d.q.p.2 decW w)).2.hist.length = c.m + c.P.C := by have l := congrArg length (beq_iff_eq.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 sh).2).2); rw [length_map] at l; exact l.trans (by simp [Cfg.cut, Cfg.cutP, cutQuad, hQuad])
  exact (wid (n := n) ok two (length_take_of_le ((Nat.le_add_right _ _).trans_eq l.symm)) (h ‹_›)).1
theorem calC_dom {e} (m : c.m = 8) (h : i = 1 → c.cut.inn (I).o ((hR false).port (val (I).o) (wit e.h.p.2 decW w)) (rowsT c e.h T w)) :
    if i = 4 then ∃ a r, calC c e (I) T i w = a :: (lnL (I).x.o c.P (cE c) (wit (e.g i).2 decW w) S.lb 7 ++ r) ∧ Dom (a :: r) else Dom (calC c e (I) T i w) := by
  split; subst i; refine ⟨_, _, rfl, ?_⟩; simp [pageL, dom_cons, dom_app, dom_nil, dom_flat, dom_map, un_dom, ev_dom, full_dom, cr, ca]
  have t : 68 < tagC i ∧ tagC i < 1044 := by unfold tagC; split_ifs <;> decide
  have a : LedgerRules.ChainCircuits.DomainTagNumber.an < 64 := by decide
  unfold calC; dsimp only; have y' := fun q => (wid ok two (by simp [m]) (h q)).2; generalize (I).x.o = x at *
  generalize tagC i = j at *; clear h
  split_ifs <;> simp [upL, bdL, hsL, valL, opnL, oL, pageL, dom_cons, dom_app, dom_nil, dom_flat, dom_map, un_dom, ev_dom, full_dom, lift_dom, cr, ca, LedgerRules.ChainCircuits.ancC, *]
theorem calC_fine {e} (m : c.m = 8) (h : i = 1 → c.cut.inn (I).o ((hR false).port (val (I).o) (wit e.h.p.2 decW w)) (rowsT c e.h T w)) : Fine (I).x.o (cE c 9) (calC c e (I) T i w) := by
  have z := calC_dom ok two m h; split at z; swap; exact z.fine
  obtain ⟨a, r, q, z⟩ := z; have y := ln_fine (o := (I).x.o) (P := c.P) (E := cE c) (v := wit (e.g i).2 decW w) S.lb 7
  rw [show CachedHistory.cw (val (I).x.o) (cE c) 9 = cE c 9 by unfold CachedHistory.cw; generalize cE c 9 = u; exact ((I).x.real.num (encW u)).trans ((I).x.real.de u)] at y
  rw [q]; exact (Dom.fine ((dom_app (k := [a])).1 z).1).app (y.app (dom_cons.1 z).2.fine)
end CompiledCircuits.DerivationTables
