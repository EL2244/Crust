import Proofs.TakesCosts
import Proofs.Ready
import Proofs.Completeness
import Proofs.CheckGives
/-! Lands; the last lemmas carry it to the statement. Also Drawn. -/
set_option linter.deprecated false
namespace PrimeDesign.LandingProof
open PlanSweep ScreenTakes
variable (Q : Kem) (c : Cfg) (Hi : Hist) (v : View Hi) (d : Dev) (s : Seed) (j : W) (o : Note) (e0 : Nat) (R : W → Nat → W)
/-- Host code on the export alone; th (it moves the txid, so all new words), fcw's kf and the expiry ex are free. -/
def prep (th kf : W) (fee em : Nat) : Pg (Item × Item × Item × W × W × W × Str) := do
  let a := s.acct; let ok ← F a.vr 8; let G : Group := ⟨a, [], []⟩
  let m := spell [0, num (o.v - fee) ^^^ (← F ok 10 [0, num 0]), num fee ^^^ (← F ok 10 [0, num 1]), 1, ← F ok 14 [0], 0, 0, 0, 0, 0, 0, 0]
  let k : W := (← F ok 9 [0]) ||| 2 ^ 255
  let i1 : Item := ⟨.spend, o, j, th, 0, 0, 0⟩; let i2 : Item := ⟨.out, ← record a (bare m) 0, k, th, 0, 0, 0⟩; let i3 : Item := ⟨.fee, ← record a (bare m) 1, k, 0, kf, em, fee⟩
  pure (i1, i2, i3, (← G.link i1).2, (← G.link i2).2, (← G.link i3).2, m)
def news (y : Nat) (fee : Nat) (i2 i3 : Item) (w t : W) : Pg (List W × List W) := do
  let n := i2.o.at t; pure ([← n.cm, ← h .pad [n.rcm, n.pk, num n.v, w]], ← (List.range' (y - 1) 2).mapM fun e => do (← (i3.o.at t).change fee e).cm)
def lands (th kf : W) (fee em ex : Nat) (sg : W → Str) : Pg Unit := do
  let p ← prep s j o th kf fee em; let y := c.ep v.ch.len; let lt := p.2.2.2.1 < p.2.2.2.2.1
  let its := if lt then [p.1, p.2.1, p.2.2.1] else [p.2.1, p.1, p.2.2.1]
  let x : Eff := ⟨[], [], [], ex, true, 0, if lt then [p.2.2.2.1, p.2.2.2.2.1] else [p.2.2.2.2.1, p.2.2.2.1], p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩
  let n ← news y fee p.2.1 p.2.2.1 p.2.2.2.2.1 (← x.txid); let _ ← check Q c ⟨d, [], its, [], x, [], 0, none⟩
  if ∃ b ∈ v.ch.bodies, y ≤ c.ep b.1 + 1 ∧ ∃ w ∈ n.1 ++ n.2, w ∈ b.2.words then pure () else
  ready c Hi v [s] ⟨[(⟨s.acct, its, []⟩, [(0, sg (← approval s.acct x (← h .c0 []) (x.links.tail ++ x.links.take 1)))])], x, fee, [], R, fun _ => e0⟩
def Lands (hist : Cfg → Hist) : Prop := ∀ Q c E bs v d s j o e0 R th kf fee em ex sg, (validate c (hist c) all bs).run E = some v → (load d).run E = some (s, s.acct) →
  (∀ m, E.vf s.alg s.key.1 m (sg m)) → 1 ≤ fee ∧ fee ≤ o.v ∧ c.ep v.ch.len ≤ em ∧ em < c.emax ∧ 6 ≤ c.room ∧ ex < 2 ^ 32 ∧ (ex = 0 ∨ v.ch.len ≤ ex) → (owned c _ v s j o e0 R).run E = some () →
  (lands Q c _ v d s j o e0 R th kf fee em ex sg).run E = some () ∨ Pair E ((owned c _ v s j o e0 R).log E ++ (lands Q c _ v d s j o e0 R th kf fee em ex sg).log E)
variable {Q c Hi v d s j o e0 R}
attribute [local irreducible] Acct.addr Group.link Quiet in
theorem q_prep {E th kf fee em} : Quiet E (prep s j o th kf fee em) := by
  unfold prep record F; dsimp only
  repeat' (first | exact q_link _ | exact q_addr _ _ | exact Quiet.pure | exact Quiet.h | apply Quiet.bind | intro _)
theorem lands_of {hist : Cfg → Hist} : Lands hist := fun Q c E bs v d s j o e0 R th kf fee em ex sg hv hd hs ⟨f1, f3, f4, f5, f6, f7, f8⟩ hp => by
  have h0 := ok_true.mpr hp
  simp only [owned, ok_bind, ok_need] at h0
  obtain ⟨q, hq, k, hk, a1, a2, a3, ⟨b, hb, a4, a5⟩, a6, a7, a8⟩ := h0
  have lg : (Held.look (c.ep v.ch.len + 2) ⟨o, q.1, q.2.1, e0⟩).log E <:+: (owned c _ v s j o e0 R).log E := by
    unfold owned; dsimp only; rw [log_ok hq.1, log_ok hk.1]; exact List.infix_append' ..
  have := emax_32 c
  obtain ⟨_, Ac⟩ := node_ok c _ E A _ _ _ (ok_true.mpr hv)
  have hk' := hk
  have hq' := hq
  simp only [Held.look, master, Acct.addr, ok_bind, ok_need, ok_pure, ok_h, hs_all] at hk' hq'
  obtain ⟨_, vm, _, _, _, ⟨_, p1, _, p2, _⟩, _, _, ke⟩ := hk'
  obtain ⟨avk, ha, _, _, _, _, _, _, _, p3, qe⟩ := hq'
  have pk : q.2.2 = o.pk := by rw [p2, ← p1, ← qe]; exact p3.symm
  replace ke : k.e0 = e0 := ke ▸ rfl
  have hh : ∀ {u l}, Ok E A (h u l) (E.H (u, l)) := ok_h.mpr (hs_all.mpr rfl)
  obtain ⟨K, hK⟩ : ∃ K : Nat → List W → W, K = fun i t => E.H (.wf, E.H (.wf, [s.acct.vr, num 8]) :: num i :: t) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = spell [0, num (o.v - fee) ^^^ K 10 [0, num 0], num fee ^^^ K 10 [0, num 1], 1, K 14 [0], 0, 0, 0, 0, 0, 0, 0] := ⟨_, rfl⟩
  have p : pack m = num m.length :: 0 :: (num (o.v - fee) ^^^ K 10 [0, num 0]) :: (num fee ^^^ K 10 [0, num 1]) :: 1 :: K 14 [0] :: List.flatten [[0, 0, 0, 0, 0, 0, 0]] := hm ▸ pack_spell _
  have ml : m.length = 384 := hm ▸ (spell_ok _).1
  have z : (pack m).getD 1 0 = 0 := by rw [p]; rfl
  obtain ⟨q0, r0, a0, b0⟩ := rec_run (x := bare m) (t := 0) (v := o.v - fee) ha (by omega) z (by show (pack m).getD _ _ = _; rw [p, hK]; rfl)
  obtain ⟨q1, r1, c1, b1⟩ := rec_run (x := bare m) (t := 1) (v := fee) ha (by omega) z (by show (pack m).getD _ _ = _; rw [p, hK]; rfl)
  obtain ⟨jc, hj⟩ : ∃ j, j = E.H (.wf, [E.H (.wf, [s.acct.vr, num 8]), num 9, 0]) ||| 2 ^ 255 := ⟨_, rfl⟩
  rw [← hj] at a0 c1
  have hi : (some jc).all (2 ^ 128 ≤ ·.toNat) := decide_eq_true (hj ▸ high _)
  obtain ⟨⟨u1, w1⟩, l1⟩ := link_run (G := ⟨s.acct, [], []⟩) (y := ⟨.spend, o, j, th, 0, 0, 0⟩) ha ⟨vm, fun _ => nofun, nofun, fun _ e => by cases e; exact ⟨q, hq, pk⟩⟩
  obtain ⟨⟨u2, w2⟩, l2⟩ := link_run (G := ⟨s.acct, [], []⟩) (y := ⟨.out, ⟨q0.2.2, o.v - fee, 0, r0⟩, jc, th, 0, 0, 0⟩) ha
    ⟨(by omega : o.v - fee ≤ MAX), fun _ => nofun, nofun, fun _ e => by cases e; exact ⟨q0, a0, rfl⟩⟩
  obtain ⟨⟨u3, w3⟩, l3⟩ := link_run (G := ⟨s.acct, [], []⟩) (y := ⟨.fee, ⟨q1.2.2, fee, 0, r1⟩, jc, 0, kf, em, fee⟩) ha
    ⟨(by omega : fee ≤ MAX), fun _ => nofun, fun _ => ⟨(by omega : em < 2 ^ 64), Nat.le_refl _⟩, fun _ e => by cases e; exact ⟨q1, c1, rfl⟩⟩
  obtain rfl : u1 = false := (link_kind l1).1
  obtain rfl : u2 = false := (link_kind l2).1
  obtain rfl : u3 = true := (link_kind l3).1
  have run : Ok E A (prep s j o th kf fee em) (⟨.spend, o, j, th, 0, 0, 0⟩, ⟨.out, ⟨q0.2.2, o.v - fee, 0, r0⟩, jc, th, 0, 0, 0⟩, ⟨.fee, ⟨q1.2.2, fee, 0, r1⟩, jc, 0, kf, em, fee⟩, w1, w2, w3, m) := by
    simp only [prep, F, ok_bind, ok_pure, ok_h, hs_all]
    subst hj hm hK
    exact ⟨_, rfl, _, rfl, _, rfl, _, rfl, _, rfl, _, b0, _, b1, _, l1, _, l2, _, l3, rfl⟩
  refine Classical.or_iff_not_imp_right.mpr fun np => ok_true.mp ?_
  have g := good_cl np
  have r := ok_of run.1 q_prep (X := (owned c _ v s j o e0 R).log E ++ (lands Q c _ v d s j o e0 R th kf fee em ex sg).log E) fun _ e =>
    List.mem_append_right _ (by unfold lands; rw [log_ok run.1]; exact List.mem_append_left _ e)
  have kk := ok_of hk.1 (by unfold Held.look master; quiet) (X := (owned c _ v s j o e0 R).log E ++ (lands Q c _ v d s j o e0 R th kf fee em ex sg).log E)
    fun _ e => List.mem_append_left _ (lg.subset e)
  simp only [prep, ok_bind, ok_pure, Prod.mk.injEq, Item.mk.injEq, true_and, and_true] at r
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, d0, _, _, x1, d1, x2, d2, _, _, ⟨rfl, e1⟩, _, rfl, rfl, _, _⟩ := r
  have ne : x1.2 ≠ x2.2 := fun e => by
    obtain ⟨_, _, _, _, _, ⟨h, _⟩ | ⟨_, _, y1⟩⟩ := AuthorityProofs.link_open d1; · cases h
    obtain ⟨_, _, _, _, _, ⟨h, _⟩ | ⟨_, _, y2⟩⟩ := AuthorityProofs.link_open d2; · cases h
    cases (AuthorityProofs.act_inj g y1 (e ▸ y2)).1
  have wf : ∃ l, Hs E (CL ((owned c _ v s j o e0 R).log E ++ (lands Q c _ v d s j o e0 R th kf fee em ex sg).log E)) .wf l r0 := by
    simp only [record, F, ok_bind, ok_pure, ok_h, Note.mk.injEq] at d0
    obtain ⟨_, _, _, _, _, _, _, _, _, y, _, _, _, rfl⟩ := d0; exact ⟨_, y⟩
  clear d0 d1 d2 e1
  generalize x1.2 = w1 at *
  generalize x2.2 = w2 at *
  have fin : ∀ (its : List Item) (rks : List W), its = (if w1 < w2 then [⟨.spend, o, j, th, 0, 0, 0⟩, ⟨.out, ⟨q0.2.2, o.v - fee, 0, r0⟩, jc, th, 0, 0, 0⟩, ⟨.fee, ⟨q1.2.2, fee, 0, r1⟩, jc, 0, kf, em, fee⟩]
      else [⟨.out, ⟨q0.2.2, o.v - fee, 0, r0⟩, jc, th, 0, 0, 0⟩, ⟨.spend, o, j, th, 0, 0, 0⟩, ⟨.fee, ⟨q1.2.2, fee, 0, r1⟩, jc, 0, kf, em, fee⟩]) →
      rks = (if w1 < w2 then [w1, w2] else [w2, w1]) → Ok E A (lands Q c _ v d s j o e0 R th kf fee em ex sg) () := fun its rks e1 e2 => by
    let x : Eff := ⟨[], [], [], ex, true, 0, rks, w3, m⟩
    obtain ⟨mm, hmm⟩ := m_run (E := E) (x := x) ⟨Nat.zero_le _, fun _ => rfl, nofun, nofun, nofun, f7⟩
    obtain ⟨t, ht, _⟩ := ok_bind.mp hmm
    have hn := map_run (E := E) (l := List.range' (c.ep v.ch.len - 1) 2) (f := fun e => do (← (Note.at ⟨q1.2.2, fee, 0, r1⟩ t).change fee e).cm) fun e _ =>
      ok_bind.mpr ⟨_, ok_bind.mpr ⟨_, hh, ok_pure.mpr rfl⟩, hh⟩
    generalize List.map _ (List.range' _ 2) = n at hn
    have hN : Ok E A (news (c.ep v.ch.len) fee ⟨.out, ⟨q0.2.2, o.v - fee, 0, r0⟩, jc, th, 0, 0, 0⟩ ⟨.fee, ⟨q1.2.2, fee, 0, r1⟩, jc, 0, kf, em, fee⟩ w2 t) (_, n) :=
      ok_bind.mpr ⟨_, hh, ok_bind.mpr ⟨_, hh, ok_bind.mpr ⟨n, hn, ok_pure.mpr rfl⟩⟩⟩
    have N := ok_of hN.1 (by unfold news Note.change; quiet) (X := (owned c _ v s j o e0 R).log E ++ (lands Q c _ v d s j o e0 R th kf fee em ex sg).log E) fun _ e =>
      List.mem_append_right _ (by
        unfold lands; rw [log_ok run.1]; refine List.mem_append_right _ ?_; dsimp only; rw [← e2]; erw [log_ok ht.1, log_ok hN.1]; simp only [List.mem_append, e, true_or, or_true])
    simp only [news, ok_bind, ok_pure, Prod.mk.injEq, List.cons.injEq, and_true] at N
    obtain ⟨cm, n1, pd, n2, n', n3, ⟨e3, e4⟩, e5⟩ := N
    rw [e5] at n3
    rw [← e3, ← e4] at hN
    have nd0 := words_apart g (by omega) kk n3
    have t1 : ∀ w ∈ k.nfs, ∃ l, Hs E _ .nf l w := fun w hw => by
      simp only [Held.look, nf, ok_bind, ok_pure, ok_h, ok_mapM] at kk
      obtain ⟨_, _, _, _, _, _, _, a, rfl⟩ := kk
      obtain ⟨_, _, y, _⟩ := a.right w hw; exact ⟨_, y⟩
    have t2 : ∀ w ∈ n, w ≠ cm ∧ w ≠ pd := fun w hw => by
      obtain ⟨_, _, y, _⟩ := (ok_mapM.mp n3).right w hw
      simp only [Note.change, Note.cm, ok_bind, ok_pure, ok_h] at y
      obtain ⟨_, ⟨_, y1, rfl⟩, y2⟩ := y
      obtain ⟨_, y3⟩ := wf
      refine ⟨fun e => ?_, fun e => by cases (g.hs y2 (e ▸ ok_h.mp n2)).1⟩
      cases (List.cons.inj (g.hs y2 (e ▸ ok_h.mp n1)).2).1
      cases (g.hs y1 y3).1
    have nd : (k.nfs ++ (cm :: pd :: n)).Nodup := by
      obtain ⟨y1, y2, y3⟩ := List.nodup_append.mp nd0
      refine List.nodup_append.mpr ⟨y1, List.nodup_cons.mpr ⟨fun u => (List.mem_cons.mp u).elim (fun e => by cases (g.hs (ok_h.mp n1) (e ▸ ok_h.mp n2)).1) fun u => (t2 _ u).1 rfl,
        List.nodup_cons.mpr ⟨fun u => (t2 _ u).2 rfl, y2⟩⟩, fun w hw w' hw' e => ?_⟩
      obtain ⟨_, y⟩ := t1 w hw
      rcases List.mem_cons.mp hw' with rfl | hw'; · cases (g.hs y (e ▸ ok_h.mp n1)).1
      rcases List.mem_cons.mp hw' with rfl | hw'; · cases (g.hs y (e ▸ ok_h.mp n2)).1
      exact y3 w hw w' hw' e
    have n1' : Ok E A _ cm := ok_true.mpr n1.1
    have n2' : Ok E A _ pd := ok_true.mpr n2.1
    have lk : Ok E A (its.mapM (Group.link ⟨s.acct, its, []⟩)) (x.links.tail ++ x.links.take 1) := by
      show Ok E A (its.mapM (Group.link ⟨s.acct, [], []⟩)) (rks.map (false, ·) ++ [(true, w3)])
      rw [e1, e2]; split
      · exact ok_mapM.mpr (.cons l1 (.cons l2 (.cons l3 .nil)))
      · exact ok_mapM.mpr (.cons l2 (.cons l1 (.cons l3 .nil)))
    have lt : rks.Pairwise (· < ·) := by
      rw [e2]; split
      · exact List.pairwise_pair.mpr ‹_›
      · exact List.pairwise_pair.mpr (BitVec.lt_of_le_ne (BitVec.not_lt.mp ‹_›) ne.symm)
    have rl : rks.length = 2 := by rw [e2]; split <;> rfl
    have en : entries x = [[0, 0, 0, 0, 0, 0, 0]] := ent_eq p (by simp) (by simp [x, rl])
    have mem : ∀ {P : Item → Prop}, P ⟨.spend, o, j, th, 0, 0, 0⟩ → P ⟨.out, ⟨q0.2.2, o.v - fee, 0, r0⟩, jc, th, 0, 0, 0⟩ → P ⟨.fee, ⟨q1.2.2, fee, 0, r1⟩, jc, 0, kf, em, fee⟩ →
        ∀ y ∈ its, P y := fun a b c y hy => by
      rw [e1] at hy; split at hy <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hy <;> rcases hy with rfl | rfl | rfl <;> assumption
    obtain ⟨zz, hz⟩ := check_run (Q := Q) (c := c) (a := ⟨d, [], its, [], x, [], 0, none⟩) (es := []) (us := []) (ok_true.mpr hd) (ok_mapM.mpr .nil) ha hmm lk ⟨rfl, List.mem_cons_self⟩ rfl nofun lt
      ⟨em, f5, by dsimp only; rw [e1]; split <;> rfl⟩ (by dsimp only; rw [e1]; split <;> exact Nat.zero_lt_one) (ok_mapM.mpr .nil) (fun _ => by
        simp only [built, mark, F, ok_bind, ok_need, ok_pure, ok_h, hs_all, en]
        exact ⟨[], ok_mapM.mpr .nil, _, b0, _, b1, _, ⟨_, rfl, _, rfl, rfl⟩, decide_eq_true ⟨nofun, by show (pack m).getD 5 0 = E.H (_, _ :: _ :: [(pack m).getD 1 0]); rw [p, hK]; rfl⟩,
          List.nil_subset _, nofun, mem ⟨nofun, nofun⟩ ⟨nofun, fun _ => .inr (.inl rfl)⟩ ⟨fun _ => rfl, nofun⟩⟩)
      (ok_mapM.mpr .nil) (mem ⟨nofun, .inl rfl⟩ ⟨nofun, .inr hi⟩ ⟨fun _ => nofun, .inr hi⟩) (by dsimp only; rw [e1]; split <;> exact .nil)
    obtain ⟨cl, hcl⟩ := links_run (E := E) (x.links.tail ++ x.links.take 1) (E.H (.c0, []))
    have hM : Ok E A (approval s.acct x _ _) _ := ok_bind.mpr ⟨mm, hmm, ok_bind.mpr ⟨cl, hcl, ok_bind.mpr ⟨avk, ha, hh⟩⟩⟩
    have pm : (x.links.tail ++ x.links.take 1).Perm x.links := by simp [x, Eff.links]
    have hpr : Ok E A (press s false ⟨s.acct, its, []⟩ x []) _ := ok_bind.mpr ⟨(), ok_need.mpr ⟨rfl, List.mem_cons_self, nofun, List.nil_subset _, nofun, fun h => absurd rfl h⟩, ok_bind.mpr ⟨_, lk,
      ok_bind.mpr ⟨_, ok_mapM.mpr .nil, ok_bind.mpr ⟨_, ok_mapM.mpr .nil, ok_bind.mpr ⟨(), ok_need.mpr ⟨by
        simpa using pm.nodup_iff.mpr (List.nodup_cons.mpr ⟨by simp, List.pairwise_map.mpr ((lt_nodup lt).imp fun n e => n (Prod.mk.inj e).2)⟩),
        by simpa only [List.map_nil, List.append_nil] using pm.subset, nofun, .inl rfl⟩,
      ok_bind.mpr ⟨mm, hmm, ok_bind.mpr ⟨_, hh, ok_bind.mpr ⟨_, hM, ok_bind.mpr ⟨_, ok_mapM.mpr .nil, ok_pure.mpr rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩
    unfold lands
    refine ok_bind.mpr ⟨_, run, ?_⟩
    dsimp only; rw [← e1, ← e2]
    refine ok_bind.mpr ⟨t, ht, ok_bind.mpr ⟨_, hN, ok_bind.mpr ⟨zz, hz, ok_ite.mpr ((Classical.em _).imp (⟨·, ok_pure.mpr rfl⟩) fun nw => ⟨nw, ok_bind.mpr ⟨_, hh, ok_bind.mpr ⟨_, hM, ?_⟩⟩⟩)⟩⟩⟩
    refine ok_bind.mpr ⟨_, ok_mapM.mpr (.cons (ok_bind.mpr ⟨_, hpr, ok_bind.mpr ⟨(), ok_need.mpr ⟨List.pairwise_singleton .., rfl, by simp [x, Eff.links]⟩, ok_bind.mpr ⟨_, ok_mapM.mpr (.cons
        (ok_bind.mpr ⟨s.key, ok_get.mpr rfl, ok_bind.mpr ⟨_, hh, ok_bind.mpr ⟨_, hM, ok_sig.mpr ⟨hs _, trivial, ok_pure.mpr rfl⟩⟩⟩⟩) .nil), ok_pure.mpr rfl⟩⟩⟩) .nil),
      ok_bind.mpr ⟨t, ok_bind.mpr ⟨(), ok_need.mpr ⟨List.length_map .., (by omega : fee ≤ MAX), lt, nofun, by simp [Body.words], rfl,
        (by omega : (0 : Int) ≤ 0 + 0 + fee), fun _ _ => (by omega : (0 : Int) < 0 + fee)⟩, ok_bind.mpr ⟨mm, hmm, ok_bind.mpr ⟨_, ok_mapM.mpr .nil, ht⟩⟩⟩,
      ok_bind.mpr ⟨[[k]], ok_mapM.mpr (.cons ?_ .nil), ok_bind.mpr ⟨[[cm, pd], n], ?_,
      ok_bind.mpr ⟨(), ok_need.mpr ⟨rfl, rfl, List.pairwise_singleton .., by simpa using pm, ?_, by simpa using nd⟩,
      ok_bind.mpr ⟨(), ok_need.mpr ⟨List.forall_mem_singleton.mpr ⟨List.mem_flatMap.mpr ⟨b, List.mem_filter.mpr ⟨hb, decide_eq_true (ke ▸ a4)⟩, a5⟩, a6⟩, fun w m u => ?_⟩,
      ok_bind.mpr ⟨(), ok_need.mpr ⟨by rw [List.append_nil, List.map_flatMap]; exact Ac.ids, a2, by dsimp only; omega⟩, ok_bind.mpr ⟨(), ok_need.mpr (by simp [ml, rl]),
      ok_need.mpr ⟨f8, by simpa using a7, fun i hi => mem (P := fun i => i.role = .fee → c.ep v.ch.len ≤ i.em ∧ fee ≤ i.fm) nofun nofun (fun _ => ⟨f4, Nat.le_refl _⟩) i (by simpa [Order.items] using hi),
        a8.imp_right fun u => ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) u, List.forall_mem_singleton.mpr (ke ▸ u)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · dsimp only; rw [e1]; split <;> exact ok_mapM.mpr (.cons (ok_bind.mpr ⟨q, hq, hk⟩) .nil)
    · have fl : ((x.links.tail ++ x.links.take 1).zip its).filter (·.2.role ≠ .spend) =
          [((false, w2), ⟨.out, ⟨q0.2.2, o.v - fee, 0, r0⟩, jc, th, 0, 0, 0⟩), ((true, w3), ⟨.fee, ⟨q1.2.2, fee, 0, r1⟩, jc, 0, kf, em, fee⟩)] := by
        show ((rks.map (false, ·) ++ [(true, w3)]).zip its).filter _ = _
        rw [e1, e2]; split <;> rfl
      simp only [Order.items, List.flatten_cons, List.flatten_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      erw [fl]
      refine ok_mapM.mpr (.cons ?_ (.cons ?_ .nil))
      · exact ok_ite.mpr (.inr ⟨nofun, ok_bind.mpr ⟨_, n1', ok_bind.mpr ⟨_, n2', ok_pure.mpr rfl⟩⟩⟩)
      · exact ok_ite.mpr (.inl ⟨rfl, hn⟩)
    · simp only [Order.items]; rw [e1]; split <;> simp <;> omega
    · rcases List.mem_append.mp u with u | u <;> obtain ⟨g, p, q⟩ := List.mem_flatMap.mp u <;> obtain ⟨p, p'⟩ := List.mem_filter.mp p <;>
        exact nw ⟨g, p, by have := of_decide_eq_true p'; omega, w, by simpa using m, q⟩
  exact fin _ _ rfl rfl
theorem le_eq : ∀ k n, Wire.le k n = (List.range k).map (.ofNat <| n / 256 ^ ·)
  | 0, _ => rfl
  | k + 1, n => by
    rw [Wire.le, le_eq k, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · apply UInt8.toNat_inj.mp; simp
    · exact List.map_congr_left fun i _ => by simp only [Function.comp, Nat.succ_eq_add_one, Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]
theorem shape_eq {th kf fee em} : layout s j o th kf fee em = prep s j o th kf fee em := by
  unfold layout prep spell bare; simp only [le_eq]
theorem lands_eq {th kf fee em ex sg} : PrimeDesign.lands Q c d Hi v s j o e0 R th kf fee em ex sg = lands Q c Hi v d s j o e0 R th kf fee em ex sg := by
  unfold PrimeDesign.lands lands; rw [shape_eq]; rfl
theorem landsAll : PrimeDesign.Lands := fun Q c Hi E bs v d s j o e0 R th kf fee em ex sg => by
  intro p q; simp only [p, q, lands_eq]; exact lands_of (hist := fun _ => Hi) Q c E bs v d s j o e0 R th kf fee em ex sg
theorem made : Drawn := ⟨fun Q E b j k h => by
  have h := ok_true.mpr h
  simp only [page, keys, F, ok_bind, ok_pure, ok_h, hs_all] at h
  obtain ⟨_, rfl, _, ⟨_, rfl, _, rfl, rfl⟩, _, _, _, _, _, _, rfl⟩ := h
  rfl, fun E d => ⟨fun a j k h => by
  have h := ok_true.mpr h
  simp only [tkey, F, ok_bind, ok_pure, ok_h, hs_all] at h
  obtain ⟨w, ha, _, rfl, _, rfl, rfl⟩ := h
  exact ⟨w, ha.1, rfl⟩, fun y h => by
  have h := ok_true.mpr h
  simp only [load, F, ok_bind, ok_h, hs_all] at h
  obtain ⟨_, rfl, _, rfl, h⟩ := h
  split at h <;> simp only [ok_bind, ok_pure] at h
  · obtain ⟨_, _, rfl⟩ := h; rfl
  · obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h; rfl⟩⟩
end PrimeDesign.LandingProof
