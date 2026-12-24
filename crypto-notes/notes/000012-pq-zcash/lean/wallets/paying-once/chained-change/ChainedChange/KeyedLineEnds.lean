import ChainedChange.KeyedLines
import ChainedChange.DummyByteSystem
/-! Ends: who is in the line; survival with dummies. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.LineRules List Fam
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {Au : Auth} {N : Slot o P Hs} {Sg : W × W → Prop} {D : List (Call W)} {z : WB W} (c : Cx o P D)
include c
/-- a body that spends a note of an address of au has a cell on au (so khas applies) -/
theorem BOk.own (h : BOk Au N Sg D z) {a} {K : PK W} (m : a ∈ z.sps o P) (kc : keyC o K ⊆ D) (pk : (a.note o P).pk = K.pk o P) : z.on K.au = true :=
  let ⟨k, mc, p⟩ := h.ap (mem_filter.1 m).1; any_eq_true.2 ⟨k, mem_range.2 p.lt, beq_iff_eq.2 (c.owner h p.lt mc (mem_filter.1 m).2 kc pk)⟩
/-- A witnessed body that passes the native checks is accepted next, whatever was mined, unless a mined
    bundle shares an input, the lane id or a dummy key with it. With the slot empty there is no key: presses on disjoint inputs both run. -/
theorem COk.dlive {ι lv vs Z as s y} (i : IsD ι N) (law : Law o P Hs) (H : COk Au N Sg D lv vs Z) (sp : Spec o P Hs vs as s) (b : BOk Au N Sg D z)
    (an : Anch o P Hs lv vs z) (ok : BodyOk o P Hs as vs.length (z.b, y)) (room : vs.length + 1 < 2 ^ P.dH)
    (free : ∀ x ∈ Z, (∀ n ∈ (z.mv o P).ins, n ∉ (x.mv o P).ins) ∧ (z.b.coin = 0 ∨ x.b.coin ≠ z.b.coin) ∧ ∀ u ∈ z.dks o P, u ∉ x.dks o P) :
    ∃ s', apply o P Hs s [[(z.b, y)]] = .ok s' := by
  have v : (Blk.view o P [[(z.b, y)]]).pairs = z.b.pairs.map (z.b.x.toNat, ·) := by simp [Blk.view]
  refine sp.accepts c.ok law room ?_ (by simp [Pack.one]) (by simpa using ok) (v ▸ .of_map Prod.snd ?_) fun d m md => ?_
  · have := b.count; have := c.ok.room; simp [Blk.leaves, Body.leaves]; omega
  · simpa [ChainCircuits.shown, ChainCircuits.dated, map_flatMap, flatMap_map] using (nodup_cons.1 b.nodup).2
  · obtain ⟨_, mg, e⟩ := mem_flatMap.1 (v ▸ m)
    obtain ⟨g, mp, rfl⟩ := mem_map.1 mg
    obtain ⟨x, mx, ⟨n, m1, m2⟩ | ⟨q1, q2⟩ | ⟨u, m1, m2⟩⟩ := (H.fam c).droad c (fun _ => i) b an mp md
      (by simp only [ChainCircuits.dated, mem_cons, not_mem_nil, or_false] at e; exact e.imp (congrArg _) (congrArg _))
    · exact (free x mx).1 n m1 m2
    · exact (free x mx).2.1.elim q1 (· q2)
    · exact (free x mx).2.2 u m1 m2
end
end LedgerRules.Safe
#print axioms LedgerRules.Safe.COk.dlive
