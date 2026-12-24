import FlatAuthority.Sound
import SealedCellSteps.EndToEnd
/-! The base design's ledger theorems with A as the authority proof. They read only the meaning of b. -/
namespace SealedCell.Flat
open TowerField Leaf
variable {E : Env} {P : Par} {Q : Qy → Prop} {r : Nat}

theorem PartT.authorized (J : Inj E Q) {cov m rk} (h : PartT E Q cov (ev E (scQ m)) (ev E (rQ rk))) (a : Q (scQ m)) (b : Q (rQ rk)) :
    Authorized E Q cov m rk := by
  obtain ⟨-, L, t, f⟩ := h
  refine ⟨L, t, fun M x => ?_⟩
  obtain ⟨c, ms, ⟨b1, b2, b3⟩, rk', c1, c2, d⟩ := f M x
  have e := J.inj a b1 rfl b2; simp only [scQ, List.append_assoc] at e
  have e : m = ms := funext fun k => match k with | 0 => (l_inj e).1 | 1 => (l_inj2 (l_inj e).2).1 | 2 => (l_inj2 (l_inj e).2).2
  subst e
  exact ⟨c, b3, fun i y => flat_inj _ (J.inj b c1 rfl c2) i (List.mem_range.2 (bit_lt c y)) ▸ d i y⟩

/-- Theorems F and A, first clause: the cells of an accepted transaction split into masks whose policies are met. -/
theorem cover (J : Inj E Q) (r16 : r ≤ 16) {x tx} (h : Tx.OK E P Q (Obj E Q r) x tx) : ∃ L, Cover E P Q x tx L := by
  have q := h.q; simp only [All, Tx.Q, List.forall_mem_append, List.forall_mem_cons] at q; obtain ⟨q1, q2, q3, q4, -⟩ := q.1.1.2
  have lt : 2 ^ tx.cells.length - 1 < 2 ^ 32 := by have := Nat.pow_le_pow_right (n := 2) (by omega) h.c1.2.1; omega
  obtain ⟨L, t, f⟩ := PartT.authorized J ((((h.facts J).2.sound J r16) _ _ q1 rfl).1 _ _ _ lt q2 rfl) q3 q4
  obtain ⟨_, I, -⟩ := tx_loc J h
  refine ⟨L, fun i => by rw [← t.cover, Nat.testBit_two_pow_sub_one, decide_eq_true_eq], t.apart, fun M m => ?_⟩
  obtain ⟨a, b3, d⟩ := f M m
  refine ⟨a, b3, fun i c b ec N o n => ?_⟩
  obtain ⟨p0, p1, s, u1, u2, m0, m1⟩ := d i b
  obtain ⟨N0, N1, s', o0, o1, n0, n1, v1, v2⟩ := I.rk c (List.mem_of_getElem? ec)
  have : tx.rks i = c.rk := by simp [Tx.rks, List.getD, ec]
  obtain ⟨rfl, rfl⟩ := l_inj2 (J.com2 v1 u1 (v2.symm.trans (this.symm.trans u2)))
  rcases n with n | n
  · exact (nf_fix J o o0 (n.trans n0.symm)).1 ▸ m0
  · exact (nf_fix J o o1 (n.trans n1.symm)).1 ▸ m1

/-- SealedCell.main, with A in place of Au. -/
theorem main (J : Inj E Q) (r16 : r ≤ 16) {s} (c : Reach E P Q (Obj E Q r) s) :
    Exact E Q s ∧ s.pool + s.ext ≤ (((List.range s.ctx.length).map P.subsidy).sum : Nat) ∧
    s.filed = s.acc.flatMap (nfs ·.2.cells) ∧ ∀ a ∈ s.acc, a.1 <+: s.ctx ∧
      (a.2.h + 11 ≤ a.1.length ∧ a.1.length ≤ a.2.h + 64 ∧ ∀ k, P.del k ≤ a.2.h) ∧ (∃ L, Cover E P Q a.1 a.2 L) ∧
      ∀ c ∈ a.2.cells.head?, ∀ g1 g2, Gate E Q c.lk g1 g2 → a.2.rung P a.1 ≤ max g1.toNat g2.toNat :=
  ⟨supply J c, by have := c.books; omega, c.nodup.2, fun a m => have ⟨p, o, _⟩ := c.acc a m
    ⟨p, ⟨o.c2.2.2.1, o.c2.2.2.2, o.c2.2.1⟩, cover J r16 o, fun c n _ _ g => have ⟨_, _, _, _, u⟩ := tx_loc J o; ((u c n).2 _ _ g).1⟩⟩

/-- SealedCell.no_theft, with A in place of Au. -/
theorem no_theft (J : Inj E Q) (r16 : r ≤ 16) {s N log att} {a : Acct} {leak : List Nat} (c : Reach E P Q (Obj E Q r) s)
    (o : Opens E Q N) (f : N.nf E ∈ s.filed) (e : N.pol = a.pol E) (q : All Q (a.qs E)) (l : leak.length < a.t.toNat)
    (H : ∀ u ∈ s.acc, ∀ j < a.n, j ∉ leak → Honest E P Q log att (a.kd j) u.1 u.2) :
    ∃ u ∈ s.acc, ∃ p ∈ log, p.OK E P Q ∧ p.eff = u.2.toEff ∧
      (∃ i c, p.mask.testBit i ∧ u.2.cells[i]? = some c ∧ (N.nf E = c.nf0 ∨ N.nf E = c.nf1)) ∧ (∃ j < a.n, j ∉ leak ∧ p.key = a.kd j) ∧
      (∃ r ∈ p.refs, r.pol E = a.pol E ∧ p.k.val ≤ r.kmax) ∧
      (s.ctx[p.eff.h - P.del p.k]?.map (·.2)) = some p.hash ∧ u.1.length ≤ (p.eff.h - P.del p.k) + P.del p.k + 64 := by
  obtain ⟨-, -, fl, ac⟩ := main J r16 c; rw [fl] at f
  obtain ⟨u, m, n⟩ := List.mem_flatMap.1 f; obtain ⟨⟨y, pre⟩, ⟨w1, w2, w3⟩, ⟨L, C⟩, -⟩ := ac u m
  obtain ⟨c, mc, n'⟩ := List.mem_flatMap.1 n; obtain ⟨i, il, ec⟩ := List.getElem_of_mem mc
  obtain ⟨M, mM, b⟩ := (C.cover i).1 il
  obtain ⟨I, -, -, i3, i4⟩ := authority J C mM b (c := c) (by simp [il, ec]) o (by simpa using n') e q (H u m)
  obtain ⟨j, jI, jl⟩ := i3 l; obtain ⟨p, p1, p2, p3, ⟨o1, o2, o3, o4⟩, p5⟩ := (i4 j jI).2 jl
  have hl : u.2.h - P.del M.2 < u.1.length := by omega
  refine ⟨u, m, p, p1, p3, o1, ⟨i, c, o3 ▸ b, by simp [il, ec], by simpa using n'⟩, ⟨j, (i4 j jI).1, jl, p2⟩, o2 ▸ p5, ?_, by rw [o1]; show _ ≤ u.2.h - _ + _ + _; omega⟩
  rw [o4, o1, o2, ← pre, List.getElem?_append_left hl]; simp [List.getD, hl]

/-- SealedCell.attest, with A in place of Au. -/
theorem attest (J : Inj E Q) (r16 : r ≤ 16) {d : Stmt} {m' rk N} (p : ObjP E Q (ev E d.Q)) (r0 : rk 0 = d.rk)
    (a : Obj E Q r (ev E (snQ (ev E (partQ 1 (ev E (scQ fun _ => m')) (ev E (rQ rk)))) Z)))
    (q : All Q [d.Q, snQ (ev E (partQ 1 (ev E (scQ fun _ => m')) (ev E (rQ rk)))) Z, partQ 1 (ev E (scQ fun _ => m')) (ev E (rQ rk)), scQ fun _ => m', rQ rk])
    (o : Opens E Q N) (n : N.nf E = d.nf0 ∨ N.nf E = d.nf1) : Met E Q (ev E (msgQ m' 1)) N.pol := by
  simp only [All, List.forall_mem_cons] at q; obtain ⟨q0, q1, q2, q3, q4, -⟩ := q
  obtain ⟨w, R, u⟩ := ((Tw.p (A := fun _ => True) p).sound J).inv_d J q0
  simp only [All, PQ, Act.Q, List.forall_mem_append] at u
  obtain ⟨L, t, f⟩ := PartT.authorized J (((a.sound J r16) _ _ q1 rfl).1 _ _ _ (by omega) q2 rfl) q3 q4
  obtain ⟨M, m, b⟩ := (t.cover 0).1 rfl
  have e1 : M.1 = 1 := Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.2 ⟨fun z => (t.cover i).2 ⟨M, m, z⟩, fun z => by
    have := bit_lt (n := 1) (by omega) z; rwa [show i = 0 by omega]⟩
  obtain ⟨p0, p1, s, u1, u2, m0, m1⟩ := (f M m).2.2 0 b
  obtain ⟨rfl, rfl⟩ := l_inj2 (J.com2 u.1.1.2 u1 (R.rk.symm.trans (r0.symm.trans u2)))
  simp only [mq, e1] at m0 m1
  have o0 : Opens E Q w.a0.n := by simp only [Opens, All]; exact u.1.1.1.1.2.1.1
  have o1 : Opens E Q w.a1.n := by simp only [Opens, All]; exact u.1.1.1.2.1.1
  exact n.elim (fun n => (nf_fix J o o0 (n.trans R.act0.S1.1.symm)).1 ▸ m0) fun n => (nf_fix J o o1 (n.trans R.act1.S1.1.symm)).1 ▸ m1

/-- The signature check may be cut down to the signatures that occur in the witness, as the hypothesis Honest intends. -/
theorem Rel.mono {V w} (h : Rel E r w) (v : ∀ j < r, V (w.c j).kd (ev E ((w.c j).msgIn w.m)) (w.c j).sig) : Rel { E with Vf := V } r w := fun k => by
  have pol : ∀ c : Check, c.pol { E with Vf := V } = c.pol E := fun c => by simp only [Check.pol, Check.kr, climb_vf]; rfl
  have p : ∀ i l n, w.p { E with Vf := V } i l n = w.p E i l n := fun i l n => by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Wit.p, ih, pol]
  cases k
  case sig => exact v
  case samePolicy => intro j l z; rw [pol, pol]; exact h .samePolicy j l z
  case opens => intro i l b; simp only [Wit.rkIn, p]; exact h .opens i l b
  exacts [h .first, h .newPolicy, h .disjoint, h .sameMask, h .restart, h .rise, h .step, h .cover, h .count, h .inMask, h .high]
end SealedCell.Flat
#print axioms SealedCell.Flat.main
#print axioms SealedCell.Flat.no_theft
#print axioms SealedCell.Flat.attest
