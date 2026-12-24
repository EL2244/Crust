import ShieldedLedger.ComposedChain
import ShieldedLedger.DigestWire
/-! The validator's view: public fields, proven digests, raw paths and the pruned state. No witness, no full log. -/
namespace ShieldedLedgerModel
open Tm (z)
open Wire

structure WireOK (P : Params) (E : Env) (ctx : List (Tm × Nat)) (q : QS) (w : WTx) (rt : Tm → Tm) : Prop where
  ne : w.cells ≠ []
  native : Native (w.skel.P E (ctx.getD w.h (z, 0))) w.cells.length
  anchor : w.h % 8 = 0 ∧ ctx.length ≤ w.h + 64 ∧ w.h + 11 ≤ ctx.length
  proven : CellProofs {} E P w (ctx.getD w.h (z, 0)) rt
  fresh : w.skel.nfs.Nodup ∧ ∀ x ∈ w.skel.nfs, x ≠ z ∧ x ∉ (q.sh (shard P x)).win.map (·.1)
  roots : ∀ x ∈ w.skel.nfs, named P q.t (q.sh (shard P x)) w.h (rt x) = true
  cleared : ∀ (i : Nat) x, w.cells[i]? = some x →
    (rt x.nf0 = Zr ∨ (∃ e, Proven {} E P (w.d' {} E (ctx.getD w.h (z, 0)) rt i x true e)) ∨ ∃ p, xCheck P.dig P.c (rt x.nf0) x.nf0 p = true) ∧
    (rt x.nf1 = Zr ∨ (∃ e, Proven {} E P (w.d' {} E (ctx.getD w.h (z, 0)) rt i x e true)) ∨ ∃ p, xCheck P.dig P.c (rt x.nf1) x.nf1 p = true)

/-- whatever the validator accepts is a step of the witnessed chain, with the same public fields -/
theorem wire_step {P E s w rt} (hP : P.ok) (hg : P.g = 8) (hG : 64 ≤ P.G) (h : QReach P E s) (V : WireOK P E s.1.ctx s.2 w rt) :
    ∃ cs evs q', cs.map pubOf = w.cells ∧ qstep P E s.1 s.2 ⟨.tx (w.fill cs), evs, []⟩ = some q' ∧
      QReach P E (apply {} E s.1 (.tx (w.fill cs)), q') := by
  have I := (qsteps_refine hP (cinv_init P) h).2
  obtain ⟨tx, a, b, c, _, _, _, d, e⟩ := wire_sound V.native V.proven
  have ev : ∀ x ∈ w.skel.nfs, ∃ how, evOK P x ⟨w.h, rt x, how⟩ = true := by
    intro x hx
    simp only [Tx.nfs, Tx.acts, WTx.skel, WTx.fill, actsOf, List.mem_map, List.mem_flatMap] at hx
    obtain ⟨y, ⟨_, ⟨k, hk, rfl⟩, hy⟩, rfl⟩ := hx
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hk
    obtain ⟨n0, n1⟩ := V.cleared i k hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · rcases n0 with g | ⟨_, g⟩ | ⟨p, g⟩
      · exact ⟨.isZ, decide_eq_true g⟩
      · obtain ⟨p, g⟩ := (cleared_iff.1 g).2.1 rfl; exact ⟨_, g⟩
      · exact ⟨.raw p, g⟩
    · rcases n1 with g | ⟨_, g⟩ | ⟨p, g⟩
      · exact ⟨.isZ, decide_eq_true g⟩
      · obtain ⟨p, g⟩ := (cleared_iff.1 g).2.2 rfl; exact ⟨_, g⟩
      · exact ⟨.raw p, g⟩
  have ok : StepOK {} E s.1 (.tx tx) := by
    refine ⟨⟨fun g => V.ne (by rw [← b, g]; rfl), d ▸ V.anchor.1, fun _ => d ▸ V.anchor.2.1, d ▸ V.anchor.2.2, d ▸ e⟩,
      fun _ => ⟨c ▸ V.fresh.1, fun x hx => ?_⟩⟩
    rw [c] at hx
    obtain ⟨how, g⟩ := ev x hx
    refine ⟨(V.fresh.2 x hx).1, (file_sound (e := ⟨w.h, rt x, how⟩) hP I.inv (ite_eq_left ?_)).1⟩
    exact ⟨fun _ => (V.fresh.2 x hx).1, fun _ => (V.fresh.2 x hx).2, V.roots x hx, g⟩
  obtain ⟨evs, q', f, g⟩ := evidence hP hg hG h ok
  exact ⟨tx.cells, evs, q', b, a ▸ g, a ▸ .step ⟨.tx tx, evs, []⟩ h f g⟩

/-- converse (so WireOK is satisfiable): a natively valid transaction has a wire form the validator accepts -/
theorem wire_step_complete {P E s tx} (sl : Tm) (hP : P.ok) (hg : P.g = 8) (hG : 64 ≤ P.G) (h : QReach P E s)
    (ok : StepOK {} E s.1 (.tx tx)) : ∃ rt, WireOK P E s.1.ctx s.2 (wireOf tx sl) rt := by
  have I := (qsteps_refine hP (cinv_init P) h).2
  obtain ⟨⟨c1, c2, c3, c4, c5⟩, fr⟩ := ok
  have c3 := c3 rfl; have fr := fr rfl; have ht := I.t
  obtain ⟨f1, _, _, _, f5, f6⟩ := fill_pub (E := E) (w := wireOf tx sl) (cs := tx.cells) rfl (s.1.c tx.h)
  have f1 : tx.nfs = (wireOf tx sl).skel.nfs := f1
  have ex : ∀ x, ∃ r, named P s.2.t (s.2.sh (shard P x)) tx.h r = true ∧
      (x ≠ z → x ∉ s.1.filed → ∃ p, xCheck P.dig P.c r x p = true) := fun x => by
    obtain ⟨k, hk, kb⟩ := (I.inv.1.2 (shard P x)).ex tx.h (hg ▸ c2) (by omega) (by omega)
    exact ⟨k.root, decide_eq_true ⟨k, hk, rfl, kb, by omega⟩, fun a b =>
      xCheck_complete ((I.inv.2 _).kept k hk).2.1 a fun m => b (List.mem_filter.1 (List.mem_of_mem_take m)).1⟩
  obtain ⟨rt, hrt⟩ := Classical.axiomOfChoice ex
  refine ⟨rt, by simpa [wireOf] using c1, ?_, ⟨c2, c3, c4⟩, fun i x hx => .inl ((wire_complete c5).2.2 i x hx),
    ⟨f1 ▸ fr.1, fun x hx => ⟨(fr.2 x (f1 ▸ hx)).1, ?_⟩⟩, fun x _ => (hrt x).1, fun i x hx => ?_⟩
  · obtain ⟨c, l, e⟩ := List.exists_cons_of_ne_nil c1
    have r : CellOK {} E (tx.P E (s.1.c tx.h)) 0 tx.cells.length c := (cells_idx tx.cells 0 0 c c5 (by simp [e])).1
    have f5 : tx.P E (s.1.c tx.h) = (wireOf tx sl).skel.P E (s.1.ctx.getD (wireOf tx sl).h (z, 0)) := f5
    rw [← f5, ← f6]
    obtain ⟨⟨_, r2, r3, r4, r5, r6⟩, _⟩ := r
    exact ⟨r2, by omega, by omega, r5, r6⟩
  · rw [(I.inv.2 _).win]
    exact fun m => (fr.2 x (f1 ▸ hx)).2 (List.mem_filter.1 (List.mem_of_mem_drop m)).1
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hx)
    have m0 : c.a0.nf ∈ tx.nfs := List.mem_map.2 ⟨_, List.mem_flatMap.2 ⟨c, hc, by simp⟩, rfl⟩
    have m1 : c.a1.nf ∈ tx.nfs := List.mem_map.2 ⟨_, List.mem_flatMap.2 ⟨c, hc, by simp⟩, rfl⟩
    exact ⟨.inr (.inr ((hrt _).2 (fr.2 _ m0).1 (fr.2 _ m0).2)), .inr (.inr ((hrt _).2 (fr.2 _ m1).1 (fr.2 _ m1).2))⟩
end ShieldedLedgerModel
