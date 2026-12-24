import LedgerRules.CachedValLeaf
/-! The keyed step is counted only under KA0 or earlier outputs. rt o k0 D keeps of D every call of another tag, and a call of tag 1044 only if its key is k0 or the output of a kept call. Every demand of the cache's steps on D passes to rt o k0 D. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.CachedHistory
open Safe PrunedWindows RecursiveRows Classical
variable {W : Type} [DecidableEq W] (o : Ops W) (k0 : W) (D : List (Safe.Call W))
/-- the chain of keyed steps from k0 over (value, index) pairs, last pair first -/
def casc : List (W × U) → W | [] => k0 | x :: l => hc o (dg o (casc l) x.1 x.2)
def cascC : List (W × U) → List (Safe.Call W) | [] => [] | x :: l => dg o (casc o k0 l) x.1 x.2 :: cascC l
def Rt (k : W) : Prop := ∃ l, cascC o k0 l ⊆ D ∧ k = casc o k0 l
noncomputable def rt : List (Safe.Call W) := D.filter fun c => c.1 ≠ 1044 ∨ ∃ k g w, c = dg o k g w ∧ Rt o k0 D k
variable {o k0 D} {D' : List (Safe.Call W)} {P : Par} {d dp : Nat}
theorem rt_sub : rt o k0 D ⊆ D := List.filter_sublist.subset
theorem rt_of {c} (m : c ∈ D) (n : c.1 ≠ 1044) : c ∈ rt o k0 D := List.mem_filter.2 ⟨m, decide_eq_true (.inl n)⟩
theorem Rt.mem {k g w} (r : Rt o k0 D k) (m : dg o k g w ∈ D) : dg o k g w ∈ rt o k0 D := List.mem_filter.2 ⟨m, decide_eq_true (.inr ⟨_, _, _, rfl, r⟩)⟩
theorem Rt.top : Rt o k0 D k0 := ⟨[], nofun, rfl⟩
theorem Rt.dn {k g w} (r : Rt o k0 D k) (m : dg o k g w ∈ D) : Rt o k0 D (hc o (dg o k g w)) := by
  obtain ⟨l, s, rfl⟩ := r; exact ⟨(g, w) :: l, List.cons_subset.2 ⟨m, s⟩, rfl⟩
theorem rt_mono (s : D ⊆ D') : rt o k0 D ⊆ rt o k0 D' := fun c m => have ⟨a, b⟩ := List.mem_filter.1 m
  (of_decide_eq_true b).elim (rt_of (s a)) fun ⟨_, _, _, e, l, u, v⟩ => e ▸ Rt.mem ⟨l, List.Subset.trans u s, v⟩ (e ▸ s a)
/-- What is counted: a kept call of tag 1044 is the last step of a chain from k0 -/
theorem rt_key {c} (m : c ∈ rt o k0 D) (t : c.1 = 1044) : ∃ x l, cascC o k0 (x :: l) ⊆ D ∧ c = dg o (casc o k0 l) x.1 x.2 := by
  have ⟨a, b⟩ := List.mem_filter.1 m
  obtain ⟨_, g, w, rfl, l, u, rfl⟩ := (of_decide_eq_true b).resolve_left (· t); exact ⟨(g, w), l, List.cons_subset.2 ⟨a, u⟩, rfl⟩
/-- so a collision of two kept calls is a collision of the chain from the fixed key on two different lists -/
theorem rt_coll {a b} (m : a ∈ rt o k0 D) (n : b ∈ rt o k0 D) (s : a.1 = 1044) (t : b.1 = 1044) (e : hc o a = hc o b) (z : a ≠ b) : ∃ l r, l ≠ r ∧ l ≠ [] ∧ r ≠ [] ∧ cascC o k0 l ++ cascC o k0 r ⊆ D ∧ casc o k0 l = casc o k0 r := by
  obtain ⟨x, l, u, rfl⟩ := rt_key m s; obtain ⟨y, r, v, rfl⟩ := rt_key n t
  exact ⟨x :: l, y :: r, fun q => z (by cases q; rfl), nofun, nofun, List.append_subset.2 ⟨u, v⟩, e⟩
theorem sub_rt {l} (t : ∀ c ∈ l, c.1 ≠ 1044) (s : l ⊆ D) : l ⊆ rt o k0 D := fun c m => rt_of (s m) (t c m)
theorem tg_rt {l} (t : Tg l) (s : l ⊆ D) : l ⊆ rt o k0 D := sub_rt (fun c m => by have := t c m; unfold ledgerTag at this; omega) s
theorem tagQuad_ne (l) : tagQuad l ≠ 1044 := by unfold tagQuad; split <;> decide
theorem row_rt {o' : Ops W} {r} (s : rowCQuad o' d r ⊆ D) : rowCQuad o' d r ⊆ rt o k0 D := sub_rt (List.forall_mem_cons.2 ⟨(by decide : DomainTagNumber.record ≠ 1044), List.forall_mem_map.2 fun _ _ => tagQuad_ne _⟩) s
theorem rows_rt {o' : Ops W} {rs} (s : rowsC o' d rs ⊆ D) : rowsC o' d rs ⊆ rt o k0 D := fun _ m => let ⟨r, a, b⟩ := List.mem_flatMap.1 m; row_rt (fun _ z => s (List.mem_flatMap.2 ⟨r, a, z⟩)) b
theorem files_rt {o' : Ops W} {f n} (s : filesCQuad o' false f n ⊆ D) : filesCQuad o' false f n ⊆ rt o k0 D := sub_rt (List.forall_mem_flatMap.2 fun _ _ => List.forall_mem_cons.2 ⟨(by decide : DomainTagNumber.record ≠ 1044),
  List.forall_mem_flatMap.2 fun _ _ => List.forall_mem_map.2 fun _ _ => tagQuad_ne _⟩) s
theorem lift_rt {o' : Ops W} {ls} (s : liftC o' ls ⊆ D) : liftC o' ls ⊆ rt o k0 D := tg_rt (by unfold liftC ChainCircuits.ancC; tg) s
theorem un_rt {o' : Ops W} {f : Un W} (m : f.c o' ∈ D) : f.c o' ∈ rt o k0 D := rt_of m (by unfold Un.c; split <;> simp)
theorem cr_rt {a b c} (m : cr a b c ∈ D) : cr a b c ∈ rt o k0 D := rt_of m (by simp [cr])
theorem ca_rt {a b} (m : ca a b ∈ D) : ca a b ∈ rt o k0 D := rt_of m (by simp [ca])
theorem Srv.rt {lo out c k} (h : Srv o d D lo out c k) : Rt o k0 D k → Srv o d (rt o k0 D) lo out c k := by
  induction h with
  | one a b c m e f => exact fun r => .one a b (row_rt c) (r.mem m) e f
  | more a b c m _ ih => exact fun r => .more a b (row_rt c) (r.mem m) (ih (r.dn m))
theorem Srv.mono {lo out c k} (h : Srv o d D lo out c k) (s : D ⊆ D') : Srv o d D' lo out c k := by
  induction h with
  | one a b c m e f => exact .one a b (List.Subset.trans c s) (s m) e f
  | more a b c m _ ih => exact .more a b (List.Subset.trans c s) (s m) ih
theorem Ev.rt : ∀ {p x}, Ev o D x p → Ev o (rt o k0 D) x p
  | [], _, _ => trivial | _ :: _, _, e => ⟨rt_of e.1 (by unfold st; split <;> simp [ca]), e.2.rt⟩
theorem Full.rt {f} : ∀ {k i}, Full o D f k i → Full o (rt o k0 D) f k i
  | 0, _, _ => trivial | _ + 1, _, e => ⟨ca_rt e.1, e.2.1.rt, e.2.2.rt⟩
theorem Page.rt {f} (h : Page o dp D f) : Page o dp (rt o k0 D) f := ⟨h.1.rt, fun l z => ca_rt (h.2 l z)⟩
theorem _root_.LedgerRules.RecursiveRows.Ctx.rt {o' : Ops W} {m vs as} (c : Ctx o' P d m dp D vs as) : Ctx o' P d m dp (rt o k0 D) vs as :=
  ⟨c.1, c.2.1, tg_rt (ancsC_tg _) c.2.2.1, files_rt c.2.2.2.1, fun k l => ca_rt (c.2.2.2.2.1 k l), c.2.2.2.2.2⟩
theorem _root_.LedgerRules.RecursiveRows.Ctx.mono {m vs as} (c : Ctx o P d m dp D vs as) (s : D ⊆ D') : Ctx o P d m dp D' vs as :=
  ⟨c.1, c.2.1, List.Subset.trans c.2.2.1 s, List.Subset.trans c.2.2.2.1 s, fun k l => s (c.2.2.2.2.1 k l), c.2.2.2.2.2⟩
theorem casc_rt : ∀ {l}, cascC o k0 l ⊆ D → cascC o k0 l ⊆ rt o k0 D
  | [], _ => nofun | _ :: l, s => have s := List.cons_subset.1 s; List.cons_subset.2 ⟨Rt.mem ⟨l, s.2, rfl⟩ s.1, casc_rt s.2⟩
theorem rt_rt (s : rt o k0 D ⊆ D') : rt o k0 D ⊆ rt o k0 D' := fun c m => if t : c.1 = 1044 then let ⟨_, _, u, e⟩ := rt_key m t; e ▸ casc_rt (List.Subset.trans (casc_rt u) s) (.head _) else rt_of (s m) t
theorem files_px (g f n) : filesCQuad (px o g) false f n = filesCQuad o false f n := by
  have a : ∀ ks l, nodeQuad (px o g) ks l = nodeQuad o ks l := fun ks l => by
    induction l with | zero => funext p; rw [nodeQuad, nodeQuad]; rfl | succ l ih => funext p; rw [nodeQuad, nodeQuad, ih]; rfl
  have s : sortW (px o g) = sortW o := by
    have i : ∀ x l, insW (px o g) x l = insW o x l := fun x l => by induction l with | nil => rfl | cons _ _ ih => simp only [insW, ih]; rfl
    funext l; simp only [sortW, funext₂ i]
  have t : topQuad (px o g) = topQuad o := by funext ks; rw [topQuad, topQuad, a]
  have b : ∀ ks l, blkQuad (px o g) ks l = blkQuad o ks l := fun ks l => by funext p; cases l; rfl; rw [blkQuad, blkQuad, a]
  have c : ∀ n, chQuad (px o g) false f n = chQuad o false f n := fun n => by
    induction n with | zero => rw [chQuad, chQuad]; rfl | succ n ih => rw [chQuad, chQuad, s, t, show nxt false n = n from rfl, ih]; rfl
  simp only [filesCQuad, treeCQuad, s, t, b, c]; rfl
variable {v : CompiledCircuits.Vars W U Bool} {E : Nat → W4}
theorem stE.rt {k p s} (r : Rt o k0 D s.2) : ∀ {n}, stE P o D v k p s n → stE P o (rt o k0 D) v k p s n ∧ Rt o k0 D (stA (val o) v k p s n).2
  | 0, _ => ⟨nofun, r⟩
  | n + 1, e => by
    have ⟨a, b⟩ := stE.rt (n := n) r fun j z => e j (by omega)
    have e := e n (by omega)
    refine ⟨fun j z => if y : j = n then y ▸ b.mem e else a j (by omega), ?_⟩
    have := b.dn e
    simp only [stA] at this ⊢
    cases q : v.b (p + n) <;> rw [q] at this; exacts [b, this]
/-- bd's lanes start at the constant E 9 -/
theorem lnE.rt {n} : ∀ {i}, lnE P E o D v n i → lnE P E o (rt o (cw (val o) E 9) D) v n i ∧ Rt o (cw (val o) E 9) D (lnA (val o) E v n i).2.2
  | 0, e => stE.rt .top e
  | i + 1, e => by
    have ⟨a, b⟩ := lnE.rt e.1; have e := e.2
    rw [lnE, lnA]
    cases q : v.b (20 + (n + 12) * (i+1)) <;> rw [q] at e
    · exact have := stE.rt .top e; ⟨⟨a, this.1⟩, this.2⟩
    · exact have := stE.rt b e; ⟨⟨a, this.1⟩, this.2⟩
end LedgerRules.ChainCircuits.CachedHistory
namespace CompiledCircuits.FrameRows
open LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory
variable {o : LedgerRules.Ops W4} {P : LedgerRules.ChainCircuits.Par} {D : Cs W4} {E : Nat → W4} {v : Vars W4 U Bool} {k : W4}
theorem UpC.rt : UpC D v o → UpC (rt o k D) v o := fun ⟨a, b, c, e, f, g, i, j⟩ =>
  ⟨cr_rt a, cr_rt b, fun i l => let ⟨p, q, r, s⟩ := c i l; ⟨un_rt p, un_rt q, un_rt r, s.rt⟩, e.rt, f.rt, g.rt, i.rt, cr_rt j⟩
theorem BdC.rt {n} (z : CachedHistory.cw (val o) E 9 = k) : BdC P D E v o n → BdC P (rt o k D) E v o n := fun ⟨a, b, c, e, f⟩ =>
  ⟨cr_rt a, z ▸ b.rt.1, fun i l => let ⟨p, q, r⟩ := c i l; ⟨un_rt p, q.rt, un_rt r⟩, e.rt, cr_rt f⟩
theorem HsC.rt {sv n} : HsC P D v o sv n → HsC P (rt o k D) v o sv n := fun ⟨a, b, c, e, f⟩ => ⟨rt_of a (by decide : DomainTagNumber.an ≠ 1044), lift_rt b, fun j l => un_rt (c j l), e.rt, cr_rt f⟩
theorem ValC.rt : ValC P D v o → ValC P (rt o k D) v o := fun ⟨a, b, c, e⟩ => ⟨cr_rt a, lift_rt b, fun j l => ⟨un_rt (c j l).1, (c j l).2.rt⟩, rt_of e (by simp)⟩
end CompiledCircuits.FrameRows
#print axioms LedgerRules.ChainCircuits.CachedHistory.rt_coll
#print axioms LedgerRules.ChainCircuits.CachedHistory.Srv.rt
#print axioms CompiledCircuits.FrameRows.BdC.rt
