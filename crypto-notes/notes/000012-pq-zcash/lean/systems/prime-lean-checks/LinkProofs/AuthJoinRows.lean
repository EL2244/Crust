import LinkProofs.ListTestGather
import LinkProofs.AddersShifts
/-! Rows: AuthJoin, Close, Gather (one child), and the join that closes. -/
namespace PrimeDesign.CircuitLink
variable {X : Ctx} {y : Tab} {E : Env} {C : Ev → Prop} {base : Base}
attribute [local irreducible] swap Dv.val ev md
theorem kid15 {x : HF} (h : (15 : K) ≠ 0 → ev y x.t = 15 ∧ Has E C base (x.val y)) : Der E C base (.stamp (x.b.w y) (x.c.w y)) := hf15 (h (by decide)).1 ▸ (h (by decide)).2.2.2
theorem kid16 {x : HF} (h : (16 : K) ≠ 0 → ev y x.t = 16 ∧ Has E C base (x.val y)) : Der E C base (.auths (x.d.w y) (x.e.w y) (x.c.w y)) :=
  hf16 (h (by decide)).1 ▸ (h (by decide)).2.2.2
theorem kid18 {x : HF} (h : (18 : K) ≠ 0 → ev y x.t = 18 ∧ Has E C base (x.val y)) : Der E C base (.bun (x.b.w y) (x.d.w y) (x.c.w y)) :=
  hf18 (h (by decide)).1 ▸ (h (by decide)).2.2.2
theorem kid14 {x : HF} (h : (14 : K) ≠ 0 → ev y x.t = 14 ∧ Has E C base (x.val y)) :
    Der E C base (.act (x.b.w y) (.ofNat 72 ((ev y x.i).toNat + 2 ^ 64 * (ev y x.j).toNat)) (x.c.w y)) := hf14 (h (by decide)).1 ▸ (h (by decide)).2.2.2
theorem kid13 {x : HF} (h : (13 : K) ≠ 0 → ev y x.t = 13 ∧ Has E C base (x.val y)) : Der E C base (.ouh (x.a.w y) (x.b.w y) (ev y x.i).toNat) :=
  hf13 (h (by decide)).1 ▸ (h (by decide)).2.2.2
theorem Der.close {a l A u} (h : Der E C base (.bun a l A)) (c : Hs E C .wd [A] u) : Der E C base (.loose (.stamp a 0) [.word u]) :=
  h.one (wt := .soft .close) (ok_bind.mpr ⟨_, ok_h.mpr c, ok_pure.mpr rfl⟩)
theorem Der.join {a l o A A' p q} (h : Der E C base (.loose (.bun a l A) p)) (h' : Der E C base (.loose (.auths 0 o A') q)) (lt : swap l < swap o)
    (n : p.length + q.length ≤ 64 := by simp) : Der E C base (.loose (.bun a o 0) (p ++ q)) :=
  h.two h' (wt := .merge ⟨0, [], [], [], 0⟩) (ok_bind.mpr ⟨(), ok_need.mpr ⟨rfl, lt⟩, ok_bind.mpr ⟨_, cat_ok n, ok_pure.mpr rfl⟩⟩)
theorem Der.acts {a n n' A A' p q} (h : Der E C base (.loose (.act a n A) p)) (h' : Der E C base (.loose (.act a n' A') q))
    (k : p.length + q.length ≤ 64 := by simp) : Der E C base (.loose (.act a (n + n') 0) (p ++ q)) :=
  h.two h' (wt := .merge ⟨0, [], [], [], 0⟩) (ok_bind.mpr ⟨(), ok_need.mpr rfl, ok_bind.mpr ⟨_, cat_ok k, ok_pure.mpr rfl⟩⟩)
theorem close_ok : (r1 18 closeRow).Sound := fun _ _ _ _ _ _ _ _ w _ hl _ => (lone_ok w).bind fun _ f => (h1_ok w).bind fun _ c =>
  (extra_ok w.toOk).bind fun _ ex => stampOut_ok w.toOk (f ex ((kid18 hl).close c) rfl)
theorem gather1_ok : (r1 15 gather1).Sound := fun _ _ _ _ _ l _ _ w _ hl _ =>
  (sums_fin w).bind fun s ⟨_, lL, lR, _, hL, hR, f⟩ => (eqd_ok w.toOk).bind fun _ e1 => (eqd_ok w.toOk).bind fun _ e2 => (extra_ok w.toOk).bind fun _ ex =>
    stampOut_ok w.toOk (f (.inl rfl) (.lst hL) (by rw [nil_eps w hR e2, lst_mem, List.append_nil]) ex (by rw [w_eq e1]; exact (kid15 hl).loosen lL) rfl)
theorem sub_ok (o : X.Ok y) {a b c} (hc : Bit (ev y c)) : Sp (alu X a (add b (X.k (-1))) c) fun r => Bit (ev y r.2) ∧
    ∃ s, s < 2 ^ 64 ∧ s + 2 ^ 64 * (ev y r.2).toNat + (ev y b).toNat + 1 = (ev y a).toNat + 2 ^ 64 + (ev y c).toNat := (alu_ok o hc).mono fun r h =>
  ⟨h.1, _, (ev y r.1).isLt, by have := h.2; have := (ev y b).isLt; rw [ev_add, ev_k o, not_nat] at *; omega⟩
theorem joinG_ok (w : Wd X y E C) {l r : HF} (dl : Der E C base (.bun (l.b.w y) (l.d.w y) (l.c.w y))) (dr : Der E C base (.auths (r.d.w y) (r.e.w y) (r.c.w y))) :
    Sp (joinG X l r) fun s => Der E C base (.bun (l.b.w y) (r.e.w y) (s.Y.w y)) :=
  have o := w.toOk
  (both_ok w).bind fun s ⟨lL, lR, f⟩ => (eqd_ok o).bind fun _ e => (sub_ok o (.inr (ev_k o 1))).bind fun _ ⟨b1, _, _, h1⟩ => (sub_ok o b1).bind fun _ ⟨b2, _, _, h2⟩ =>
    (sub_ok o b2).bind fun _ ⟨b3, _, _, h3⟩ => (sub_ok o b3).bind fun _ ⟨_, _, _, h4⟩ => (eq1_ok o).bind fun _ z => Sp.pure (by
      rw [w_eq e, w_d0] at dr
      refine f ((dl.loose lL).join (dr.loose lR) ?_) rfl
      rw [ev_k o, show (1 : K).toNat = 1 from rfl] at h1; rw [z, ev_nil, show (0 : K).toNat = 0 from rfl] at h4
      rw [sw, sw, BitVec.lt_def, Dv.val, Dv.val, w4_nat, w4_nat]; omega)
theorem authJoin_ok : Rule.Sound ⟨18, 16, authJoin⟩ := fun _ _ _ _ _ _ _ _ w _ hl hr => (joinG_ok w (kid18 hl) (kid16 hr)).bind fun _ d => bunOut_ok w.toOk d
theorem joinClose_ok : Rule.Sound ⟨18, 16, joinClose⟩ := fun _ _ _ _ _ _ _ _ w _ hl hr => (joinG_ok w (kid18 hl) (kid16 hr)).bind fun _ d => (h1_ok w).bind fun _ c =>
  (oneChunk_ok w).bind fun _ f => stampOut_ok w.toOk (f (fun m => w.G.ne0 c (List.mem_singleton.mp m).symm) (d.close c) rfl)
end PrimeDesign.CircuitLink
#print axioms PrimeDesign.CircuitLink.joinClose_ok
