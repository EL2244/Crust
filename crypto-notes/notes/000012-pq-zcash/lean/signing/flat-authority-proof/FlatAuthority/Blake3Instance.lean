import FlatAuthority.Cut
import FlatAuthority.Spend
import SealedCellSteps.Blake3Chain
/-! A16 on the base design's chain over real BLAKE3: one proof authorizes the joint transaction of a 2-of-2 account and a single account. -/
set_option maxRecDepth 100000
noncomputable section
namespace SealedCell.Flat.Chain
open TowerField Leaf SealedCell.Chain
attribute [local irreducible] Fast.H Fast.T Fast.xof Fast.last

theorem climbs {E : Env} {m} {g : Sg} {s s'} (a : g.act) (r : SgRel { E with Vf := fun _ _ _ => True } m g s s') : climb E pn (ev E (plQ g.kd g.uw)) g.path 4 = g.kr := by
  rw [SgRel, if_pos a] at r; exact (climb_vf (V := fun _ _ _ => True) 4).symm.trans r.2.1
/-- What a closing step of Au evaluates: its signer, its message and the commitments of its cells. -/
theorem closing {E : Env} {Q} {w : AWit} (c : w.cl) (q : All Q (w.Q E)) : All Q (w.g.Q E) ∧ Q (msgQ (w.m w.k) w.mask) ∧
    ∀ i < 32, w.mask.testBit i → All Q (com2Q E "rk" (w.opM i) (w.op i).2.2) := by
  simp only [All, AWit.Q, c, if_true, List.forall_mem_append, List.forall_mem_cons] at q
  exact ⟨q.1.2, q.2.1, fun i l b y m => q.2.2 y (List.mem_flatMap.2 ⟨i, List.mem_filter.2 ⟨List.mem_range.2 l, b⟩, m⟩)⟩

def groups : List Group := [⟨1, 1, [⟨2, aA.kr E, aA.s, [rowOf (sg aA 0 0 true mA), rowOf uA.g]⟩]⟩, ⟨2, 0, [⟨1, aB.kr E, aB.s, [rowOf uB.g]⟩]⟩]

theorem obj16 : Obj E Q 16 (ev E (tx.aQ E P x)) := by
  obtain ⟨a1, a2, a3⟩ := closing (w := uA) rfl (inQ 5)
  obtain ⟨b1, b2, b3⟩ := closing (w := uB) rfl (inQ 6)
  have s0 : All Q ((sg aA 0 0 true mA).Q E) := fun y m => inQ 4 (by decide) y (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, .head _, m⟩))
  have r0 := row_ok (msg := mA) rfl s0 (climbs rfl au.1) vf.1
  have r1 := row_ok (msg := mA) rfl a1 (climbs rfl au.2.1.1) vf.2.1
  have r2 := row_ok (msg := mB) rfl b1 (climbs rfl au.2.2.1.1) vf.2.2.1
  have eA : mA = ev E (msgQ (tx.m P x 1) 1) := au.2.1.2.1
  have eB : mB = ev E (msgQ (tx.m P x 0) 2) := au.2.2.1.2.1
  refine tx_obj (G := groups) (Nat.le_refl 16) nofun
    (List.forall_mem_cons.2 ⟨⟨by decide, nofun, a2, List.forall_mem_singleton.2 ⟨rfl, nofun, List.pairwise_pair.2 (by decide), ?_, r0.2⟩, fun i b => ?_⟩,
      List.forall_mem_singleton.2 ⟨by decide, nofun, b2, List.forall_mem_singleton.2 ⟨rfl, nofun, List.pairwise_singleton _ _, ?_, r2.2⟩, fun i b => ?_⟩⟩)
    (List.pairwise_pair.2 (by decide)) (by decide) (by decide) (inQ 9)
  · show ∀ a ∈ [_, _], Row.OK E Q (aA.kr E) (ev E (msgQ (tx.m P x 1) 1)) a
    rw [← eA]; exact List.forall_mem_cons.2 ⟨r0.1, List.forall_mem_singleton.2 r1.1⟩
  · have l : i < 2 := bit_lt (n := 2) (m := 1) (by decide) b
    exact ⟨_, .head _, _, .head _, mk 8, (au.2.1.2.2 i l b).1, a3 i (by omega) b⟩
  · show ∀ a ∈ [_], Row.OK E Q (aB.kr E) (ev E (msgQ (tx.m P x 0) 2)) a
    rw [← eB]; exact List.forall_mem_singleton.2 r2.1
  · have l : i < 2 := bit_lt (n := 2) (m := 2) (by decide) b
    exact ⟨_, .head _, _, .head _, mk 9, (au.2.2.1.2.2 i l b).1, b3 i (by omega) b⟩

theorem okTx : tx.OK E P Q (Obj E Q 16) x :=
  have o := okSt (c := 0) (by decide)
  ⟨o.c1, o.c2, .inl ⟨List.forall_mem_cons.2 ⟨.inl ⟨d0 tx, _, p0.1, inQ 2, rfl⟩,
    List.forall_mem_singleton.2 (.inl ⟨d1, _, p0.2, inQ 3, rfl⟩)⟩, obj16⟩, o.tok, o.q⟩
theorem paid : ∃ s, Reach E P Q (Obj E Q 16) s ∧ s.acc = [(x, tx)] ∧ s.pool = 1486000 ∧ s.filed = nfs tx.cells :=
  ⟨_, .tx tx (SealedCell.Chain.blocks 8202 (by decide)) okTx nodup fun _ _ => List.not_mem_nil, rfl, by decide, List.nil_append _⟩
/-- The hypotheses of main hold on a chain with an accepted joint transaction under one A16. -/
theorem ex : Inj E Q ∧ ∃ s, Reach E P Q (Obj E Q 16) s ∧ s.acc = [(x, tx)] ∧ s.pool = 1486000 :=
  have ⟨s, a, b, c, _⟩ := paid; ⟨inj, s, a, b, c⟩
/-- The hypotheses of no_theft, for A's note, with one member leaked. -/
theorem ex_theft : Inj E Q ∧ ∃ s, Reach E P Q (Obj E Q 16) s ∧ Opens E Q nA ∧ nA.nf E ∈ s.filed ∧ nA.pol = aA.pol E ∧
    All Q (aA.qs E) ∧ [0].length < aA.t.toNat ∧
    ∀ u ∈ s.acc, ∀ j < aA.n, j ∉ [0] → Honest E P Q [pA 0, pA 1] (fun _ => False) (aA.kd j) u.1 u.2 :=
  have ⟨s, r, ac, _, fl⟩ := paid
  ⟨inj, s, r, (parts (inQ 2)).1, by rw [fl]; exact .head _, rfl, inQ 12, by decide,
    by rw [ac]; exact List.forall_mem_singleton.2 fun j l _ => hon j l⟩
/-- The hypotheses of no_theft_run under the full signature check, for which Honest itself fails. -/
theorem ex_run : Inj Full Q ∧ ¬ Honest Full P Q [pA 0, pA 1] (fun _ => False) (aA.kd 0) x tx ∧
    ∃ s ws, Reach Full P Q (Held Full Q 16 ws) s ∧ Opens Full Q nA ∧ nA.nf Full ∈ s.filed ∧ nA.pol = aA.pol Full ∧
    All Q (aA.qs Full) ∧ ([] : List Nat).length < aA.t.toNat ∧ s.acc = [(x, tx)] ∧
    ∀ u ∈ s.acc, ∀ j < aA.n, j ∉ ([] : List Nat) → Honest (Full.cut (sigs Full 16 ws)) P Q [pA 0, pA 1] (fun _ => False) (aA.kd j) u.1 u.2 :=
  have ⟨s, r, ac, _, fl⟩ := paid
  have ⟨ws, v, k⟩ := Reach.held r
  ⟨⟨inj.inj, inj.nz⟩, not_honest, s, ws, reach_map (fun _ => Held.check fun _ _ => And.right) k, (parts (inQ 2)).1,
    by rw [fl]; exact .head _, (pol_vf (E := E) aA).symm, (qs_vf (E := E) aA).symm ▸ inQ 12 (by decide), by decide, ac,
    by rw [ac]; exact List.forall_mem_singleton.2 fun j l _ => honest_less (E := E) (fun _ _ m => sigs_valid v _ m) (hon j l)⟩
/-- With two signers, the base design's prover evaluates every input that A needs. -/
theorem two_signers {E : Env} {P Q x i} {u : Spend} (e : u.I = [i]) (q : All Q (u.Q E P x)) : All Q (spendQ E P u x) := by
  simp only [All, Spend.Q, e, Spend.steps, List.forall_mem_append] at q
  obtain ⟨⟨⟨qp, q0⟩, q1, q2⟩, qt⟩ := q
  obtain ⟨-, c1, c2⟩ := closing (Q := Q) rfl q2
  simp only [All, spendQ, e, List.forall_mem_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine ⟨⟨⟨⟨qp, List.forall_mem_singleton.2 c1⟩, c2 0 (by omega) (show (1 : Nat).testBit 0 = true by decide)⟩,
    fun y m => q0 y (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, .head _, m⟩)), fun y m => q1 y ?_⟩, qt⟩
  exact List.mem_append_left _ (List.mem_append_right _ m)
/-- can_spend applies under the full signature check, on inputs that have no collision. -/
theorem ex_spend : Inj Full Q ∧ ∃ s, Reach Full P Q (Obj Full Q 16) s ∧ s.acc = [(x, req.tx Full P x)] := by
  have k : climb Full nt (nA.lam Full) req.path 48 = spine 47 ∧ nA.nf Full ≠ w0.a1.n.nf Full ∧ nA.pol = aA.pol Full := by decide +kernel
  have q' : All Q (spendQ Full P req x) := two_signers rfl (inQ 21)
  have R : Reach Full P Q (Obj Full Q 16) (st 0 8202) := reach_map (fun _ => id) (SealedCell.Chain.blocks 8202 (by decide))
  exact ⟨⟨inj.inj, inj.nz⟩, can_spend (s := st 0 8202) R req q' (Nat.le_refl 16) (by decide) (by decide) rfl (by decide)
    (List.forall_mem_cons.2 ⟨⟨by decide, keys.1.trans (sign_ok 0 _)⟩, List.forall_mem_singleton.2 ⟨by decide, keys.2.1.trans (sign_ok 1 _)⟩⟩)
    (window (st_len _ _)) (by decide) (by rw [st_get (by decide)]; exact k.1) ⟨k.2.2, k.2.2⟩ ⟨rfl, rfl, rfl⟩ (by decide) (by decide)
    ⟨List.not_mem_nil, List.not_mem_nil, k.2.1⟩⟩
end SealedCell.Flat.Chain
#print axioms SealedCell.Flat.Chain.ex
#print axioms SealedCell.Flat.Chain.ex_theft
#print axioms SealedCell.Flat.Chain.ex_run
#print axioms SealedCell.Flat.Chain.ex_spend
