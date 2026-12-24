import SealedCellSteps.Device
/-! End-to-end corollaries: no filing without a press, loss per account, one run a txid, ATTEST, input lengths. -/
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace SealedCell
open TowerField Leaf
variable {E : Env} {P : Par} {Q : Qy → Prop}
theorem S_part {f : Nat → Int} {n} : ∀ H : List (Nat × Fin 3), (H.Pairwise fun M N => ∀ i, M.1.testBit i → ¬ N.1.testBit i) →
    S (fun i => on (H.any (·.1.testBit i)) (f i)) n = (H.map fun M => S (fun i => on (M.1.testBit i) (f i)) n).sum
  | [], _ => by have := S_const (y := 0) n; simp [on] at *; omega
  | M :: H, a => by
    rw [List.pairwise_cons] at a
    rw [S_congr (g := fun i => on (M.1.testBit i) (f i) + on (H.any (·.1.testBit i)) (f i)) n fun i _ => ?_, S_add, S_part H a.2]; rfl
    rw [List.any_cons]; cases e : M.1.testBit i
    · rw [Bool.false_or]; exact (Int.zero_add _).symm
    · have : H.any (·.1.testBit i) = false := by simpa using fun N k m => by simpa using a.1 (N, k) m i e
      simp [on, this]
/-- any per-cell quantity is counted exactly once over a cover -/
theorem Cover.sum {x tx L} (C : Cover E P Q x tx L) (f : Nat → Int) : S f tx.cells.length = (L.map fun M => S (fun i => on (M.1.testBit i) (f i)) tx.cells.length).sum := by
  rw [← S_part L C.apart]; exact S_congr _ fun i l => by rw [List.any_eq_true.2 ((C.cover i).1 l)]; rfl
open Classical in
/-- value spent at nf y under policy pol -/
noncomputable def spent (E : Env) (Q : Qy → Prop) (pol y : Dg) : Int := if ∃ N, Opens E Q N ∧ N.nf E = y ∧ N.pol = pol then VN E Q y else 0
/-- in[ref] of a screen, shielded part -/
def Press.inRef (p : Press) (pol : Dg) : Int := p.sum fun i => on ((p.i0 i).pol == pol) (p.i0 i).val + on ((p.i1 i).pol == pol) (p.i1 i).val
section
variable (J : Inj E Q)
include J
theorem spent_open {N pol} (o : Opens E Q N) : spent E Q pol (N.nf E) = on (N.pol == pol) N.val := by
  unfold spent on; split
  · next h => obtain ⟨M, a, b, rfl⟩ := h; simp [(nf_fix J a o b).1, VN_open J o]
  · next h => rw [if_neg]; exact fun e => h ⟨N, o, rfl, by simpa using e⟩
/-- per account: for any choice of one press for each mask that holds an nf of pol, what the transaction spends under pol is the sum of the screens' in[ref] -/
theorem loss_acct {x tx L pol} (C : Cover E P Q x tx L) (pr : Nat × Fin 3 → Option Press) (h : ∀ M ∈ L, match pr M with
      | some p => p.OK E P Q ∧ p.On P x tx M
      | none => ∀ i c N, M.1.testBit i → tx.cells[i]? = some c → Opens E Q N → N.nf E = c.nf0 ∨ N.nf E = c.nf1 → N.pol ≠ pol) :
    S (fun i => spent E Q pol (tx.cells.getD i default).nf0 + spent E Q pol (tx.cells.getD i default).nf1) tx.cells.length = (L.map fun M => ((pr M).map (·.inRef pol)).getD 0).sum := by
  rw [C.sum]; refine congrArg _ (List.map_congr_left fun M m => ?_)
  have h := h M m; have g : ∀ i < tx.cells.length, tx.cells[i]? = some (tx.cells.getD i default) := fun i l => by simp [List.getD, l]
  split at h
  · next p e =>
    obtain ⟨o, f, -, k, -⟩ := h; simp only [e, Option.map_some, Option.getD_some, Press.inRef, Press.sum, f, k]
    refine S_congr _ fun i l => ?_; cases z : M.1.testBit i; rfl
    obtain ⟨⟨o0, n0, -⟩, ⟨o1, n1, -⟩, -⟩ := o.a2 i (tx.cells.getD i default) (k ▸ z) (by rw [f]; exact g i l); rw [← n0, ← n1, spent_open J o0, spent_open J o1]
  · next e =>
    rw [e, S_congr (g := fun _ => (0 : Nat)) _ fun i l => ?_, S_const]; rfl
    cases z : M.1.testBit i; rfl
    simp only [on, spent, if_true]; rw [if_neg fun ⟨N, a, b, c⟩ => h i _ N z (g i l) a (.inl b) c, if_neg fun ⟨N, a, b, c⟩ => h i _ N z (g i l) a (.inr b) c]; rfl
/-- for an honest account such presses exist, in the log -/
theorem spent_shown {x tx L log att} {a : Acct} {leak : List Nat} (C : Cover E P Q x tx L) (q : All Q (a.qs E)) (l : leak.length < a.t.toNat) (H : ∀ j < a.n, j ∉ leak → Honest E P Q log att (a.kd j) x tx) :
    ∃ pr : Nat × Fin 3 → Option Press, (∀ M ∈ L, ∀ p ∈ pr M, p ∈ log ∧ p.OK E P Q ∧ p.On P x tx M) ∧
      S (fun i => spent E Q (a.pol E) (tx.cells.getD i default).nf0 + spent E Q (a.pol E) (tx.cells.getD i default).nf1) tx.cells.length = (L.map fun M => ((pr M).map (·.inRef (a.pol E))).getD 0).sum := by
  classical
  let pr := fun M => if h : ∃ p, p ∈ log ∧ p.OK E P Q ∧ p.On P x tx M then some h.choose else none
  refine ⟨pr, fun M _ p e => ?_, loss_acct J C pr fun M m => ?_⟩ <;> by_cases h : ∃ p, p ∈ log ∧ p.OK E P Q ∧ p.On P x tx M
  · simp only [pr, dif_pos h, Option.mem_def, Option.some.injEq] at e; exact e ▸ h.choose_spec
  · simp [pr, dif_neg h] at e
  · simp only [pr, dif_pos h]; exact h.choose_spec.2
  · simp only [pr, dif_neg h]; intro i c N b ec o n e
    obtain ⟨I, -, -, i3, i4⟩ := authority J C m b ec o n e q H; obtain ⟨j, jI, jl⟩ := i3 l; obtain ⟨p, p1, -, p3, p4, -⟩ := (i4 j jI).2 jl; exact h ⟨p, p1, p3, p4⟩
/-- a filed nf, real or dummy, that opens under an enrolled policy with under t leaks has an honest press on the transaction that filed it,
on a mask that holds its cell, on this chain's pin block, in a class the ref allows, inside the window -/
theorem no_theft {s N log att} {a : Acct} {leak : List Nat} (r : Reach E P Q (ObjA E Q) s) (o : Opens E Q N) (f : N.nf E ∈ s.filed) (e : N.pol = a.pol E) (q : All Q (a.qs E))
    (l : leak.length < a.t.toNat) (H : ∀ u ∈ s.acc, ∀ j < a.n, j ∉ leak → Honest E P Q log att (a.kd j) u.1 u.2) :
    ∃ u ∈ s.acc, ∃ p ∈ log, p.OK E P Q ∧ p.eff = u.2.toEff ∧ (∃ i c, p.mask.testBit i ∧ u.2.cells[i]? = some c ∧ (N.nf E = c.nf0 ∨ N.nf E = c.nf1)) ∧
      (∃ j < a.n, j ∉ leak ∧ p.key = a.kd j) ∧ (∃ r ∈ p.refs, r.pol E = a.pol E ∧ p.k.val ≤ r.kmax) ∧
      (s.ctx[p.eff.h - P.del p.k]?.map (·.2)) = some p.hash ∧ u.1.length ≤ (p.eff.h - P.del p.k) + P.del p.k + 64 := by
  obtain ⟨-, -, fl, ac⟩ := main J r; rw [fl] at f
  obtain ⟨u, m, n⟩ := List.mem_flatMap.1 f; obtain ⟨⟨y, pre⟩, ⟨w1, w2, w3⟩, ⟨L, C⟩, -⟩ := ac u m
  obtain ⟨c, mc, n'⟩ := List.mem_flatMap.1 n; obtain ⟨i, il, ec⟩ := List.getElem_of_mem mc
  obtain ⟨M, mM, b⟩ := (C.cover i).1 il
  obtain ⟨I, -, -, i3, i4⟩ := authority J C mM b (c := c) (by simp [il, ec]) o (by simpa using n') e q (H u m)
  obtain ⟨j, jI, jl⟩ := i3 l; obtain ⟨p, p1, p2, p3, ⟨o1, o2, o3, o4⟩, p5⟩ := (i4 j jI).2 jl
  have hl : u.2.h - P.del M.2 < u.1.length := by omega
  refine ⟨u, m, p, p1, p3, o1, ⟨i, c, o3 ▸ b, by simp [il, ec], by simpa using n'⟩, ⟨j, (i4 j jI).1, jl, p2⟩, o2 ▸ p5, ?_, by rw [o1]; show _ ≤ u.2.h - _ + _ + _; omega⟩
  rw [o4, o1, o2, ← pre, List.getElem?_append_left hl]; simp [List.getD, hl]
/-- an output is bound to the nf beside it -/
theorem cm_bound {A x tx} (t : Tx.OK E P Q A x tx) : (cms tx.cells).map (RC E Q) = nfs tx.cells := have ⟨_, L, _⟩ := tx_loc J t; L.rho
/-- a verified shadow has the policies of both its nf met on KH_msg(m', 1) -/
theorem attest {d : Stmt} {m' rk N} (p : ObjP E Q (ev E d.Q)) (r0 : rk 0 = d.rk) (a : ObjA E Q (ev E (snQ (ev E (partQ 1 (ev E (scQ fun _ => m')) (ev E (rQ rk)))) Z)))
    (q : All Q [d.Q, snQ (ev E (partQ 1 (ev E (scQ fun _ => m')) (ev E (rQ rk)))) Z, partQ 1 (ev E (scQ fun _ => m')) (ev E (rQ rk)), scQ fun _ => m', rQ rk])
    (o : Opens E Q N) (n : N.nf E = d.nf0 ∨ N.nf E = d.nf1) : Met E Q (ev E (msgQ m' 1)) N.pol := by
  simp only [All, List.forall_mem_cons] at q; obtain ⟨q0, q1, q2, q3, q4, -⟩ := q
  obtain ⟨w, R, u⟩ := ((Tw.p (A := fun _ => True) p).sound J).inv_d J q0
  simp only [All, PQ, Act.Q, List.forall_mem_append] at u
  obtain ⟨-, L, t, f⟩ := ((a.sound J) _ _ q1 rfl).1 _ _ _ (by omega) q2 rfl
  obtain ⟨M, m, b⟩ := (t.cover 0).1 rfl; obtain ⟨-, ms, ⟨b1, b2, -⟩, rk', c1, c2, g⟩ := f M m
  have e := J.inj q3 b1 rfl b2; simp only [scQ, List.append_assoc] at e
  have e : (fun _ => m') = ms := funext fun k => match k with | 0 => (l_inj e).1 | 1 => (l_inj2 (l_inj e).2).1 | 2 => (l_inj2 (l_inj e).2).2
  have e1 : M.1 = 1 := Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.2 ⟨fun z => (t.cover i).2 ⟨M, m, z⟩, fun z => by have := bit_lt (n := 1) (by omega) z; rwa [show i = 0 by omega]⟩
  obtain ⟨p0, p1, s, u1, u2, m0, m1⟩ := g 0 b
  obtain ⟨rfl, rfl⟩ := l_inj2 (J.com2 u.1.1.2 u1 (R.rk.symm.trans (r0.symm.trans ((flat_inj _ (J.inj q4 c1 rfl c2) 0 (by simp)).trans u2))))
  simp only [mq, ← e, e1] at m0 m1
  have o0 : Opens E Q w.a0.n := by simp only [Opens, All]; exact u.1.1.1.1.2.1.1
  have o1 : Opens E Q w.a1.n := by simp only [Opens, All]; exact u.1.1.1.2.1.1
  exact n.elim (fun n => (nf_fix J o o0 (n.trans R.act0.S1.1.symm)).1 ▸ m0) fun n => (nf_fix J o o1 (n.trans R.act1.S1.1.symm)).1 ▸ m1
end
/-- accepted transactions share no nf, so a body runs once -/
theorem once {A s} (r : Reach E P Q A s) : s.acc.Pairwise fun a b => (∀ y ∈ nfs a.2.cells, y ∉ nfs b.2.cells) ∧ a.2.toEff ≠ b.2.toEff := by
  have n := r.nodup.1; rw [r.nodup.2, List.Nodup, List.pairwise_flatMap] at n
  refine n.2.imp_of_mem fun {a b} m _ h => ⟨fun y u v => h y u y v rfl, fun e => ?_⟩
  obtain ⟨c, cs, ec⟩ := List.exists_cons_of_ne_nil (r.acc a m).2.1.c1.1
  have u : c.nf0 ∈ nfs a.2.cells := by rw [ec]; exact .head _
  exact h _ u _ (e ▸ u) rfl
/-! Every listed input has at most 128 words, one BLAKE3 chunk, the range on which Cell.KH is BLAKE3's keyed hash. -/
abbrev Short := All fun q => q.2.length ≤ 128
theorem s_com {d m s} (h : List.length m ≤ 128) : Short (com2Q E d m s) := List.forall_mem_cons.2 ⟨by simp [com2, comQ, Cell.Mask.l, D.l], List.forall_mem_singleton.2 h⟩
theorem s_climb {d x p n} : Short (climbQ E d x p n) := by simp only [All, climbQ, List.forall_mem_map, pairQ]; intro j _; split <;> simp [D.l]
theorem s_note {N : Note} : Short (N.Q E) := by
  simp only [All, Note.Q, List.forall_mem_append]
  exact ⟨⟨⟨by simp [Note.nfQ, Note.lamQ, comQ, leafQ, Cell.Mask.l, D.l], s_com (by simp [Note.cmIn, cmM, D.l])⟩, s_com (by simp [Note.pkM, D.l])⟩, s_com (by simp [Note.owM, D.l])⟩
theorem s_act {a : Act} {n} : Short (a.Q E n) := by
  simp only [All, Act.Q, List.forall_mem_append]; refine ⟨⟨s_note, s_com (by simp [cmM, D.l])⟩, ?_⟩; split; simp; exact s_climb
theorem s_P {x w} : Short (PQ E x w) := by
  simp only [All, PQ, List.forall_mem_append]
  refine ⟨⟨⟨⟨⟨by simp [Stmt.Q, D.l], s_act⟩, s_act⟩, s_com (by simp [D.l])⟩, ?_⟩, ?_⟩ <;> split <;> simp [fgQ, cvQ, comQ, Cell.Mask.l, D.l]
theorem s_r {rk} : (rQ rk).2.length ≤ 128 := Nat.le_refl 128
theorem s_sg {g : Sg} : Short (g.Q E) := by
  unfold Sg.Q; split
  · simp only [All, List.forall_mem_append]; exact ⟨⟨s_com (by simp [polM, D.l]), by simp [plQ, D.l]⟩, s_climb⟩
  · simp [All]
theorem s_au {w : AWit} : Short (w.Q E) := by
  simp only [All, AWit.Q, List.forall_mem_append]
  refine ⟨⟨⟨⟨⟨⟨by simp [s_r, AWit.out, AWit.outP, snQ, partQ, scQ, D.l], ?_⟩, ?_⟩, ?_⟩, ?_⟩, s_sg⟩, ?_⟩
  iterate 4 split <;> simp [okQ, snQ, partQ, D.l]
  split
  · exact List.forall_mem_cons.2 ⟨by simp [msgQ, D.l], fun q m => have ⟨_, _, m⟩ := List.mem_flatMap.1 m; s_com (by simp [AWit.opM, D.l]) q m⟩
  · simp
end SealedCell
