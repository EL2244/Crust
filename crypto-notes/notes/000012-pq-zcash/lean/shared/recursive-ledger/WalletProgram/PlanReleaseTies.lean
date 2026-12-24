import WalletProgram.PlanTies
import HostLayer.ShellParts
import LedgerRules.LiveMake
/-! Ties for plans: what leaves, one plan a key, spent ids on the lane. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore LedgerRules.Safe List
variable {cf : Conf}
/-- the bytes that leave: one body with the plan's signed part, or the section with its digest -/
theorem form_wire {hy o k ch p sg fee an f w} (h : prove cf hy o k ch p sg fee an = some f) (i : isF w f = true) :
    (∀ s ∈ f.sec, ∃ x ∈ p.sec, dig s = dig x ∧ ids s = ids x ∧ s.outs = x.outs) ∧ f.sec.isSome = p.sec.isSome ∧
    ((∃ y ∈ p.plan, ∃ b v, w = .inl v ∧ (f.pack.map (·.1) = some [(b, an, f.anc)] ∧ ancOfW cf.d v = (an, f.anc) ∧ v.sec.head?.bind (dec ·.2) = f.sec) ∧ bodyOf cf.d v = some b ∧ b.toHd = y.q.hd ∧ b.m cf.d.o cf.d.P = p.txid cf ∧ b.fee = .ofNat fee) ∨
      p.plan = none ∧ ∃ x s, w = .inr x ∧ f.sec = some s ∧ (s == x) = true ∧ dig x = p.txid cf) := by
  obtain ⟨a, -, s, x⟩ := prove_inv h
  have t : (∀ s ∈ f.sec, ∃ x ∈ p.sec, dig s = dig x ∧ ids s = ids x ∧ s.outs = x.outs) ∧ f.sec.isSome = p.sec.isSome := by
    cases e : p.sec <;> simp only [e, Option.mapM_none, Option.mapM_some, Option.map_eq_map, Option.map_eq_some_iff, Option.pure_def, Option.some.injEq] at s
    · rw [← s]; exact ⟨nofun, rfl⟩
    · obtain ⟨z, u, s⟩ := s; rw [← s]; have := signed_spec u; exact ⟨fun _ m => by cases m; exact ⟨_, rfl, this.1, this.2.1, this.2.2.1⟩, rfl⟩
  refine ⟨t.1, t.2, ?_⟩; rcases x with ⟨z, k⟩ | ⟨y, u, A, _, _, z, k, n, c, g⟩ <;> cases w <;> simp only [isF, k, Bool.false_eq_true, Bool.and_eq_true] at i
  · obtain ⟨s, m, e⟩ := (Option.any_eq_true _ _).1 i; obtain ⟨x, v, d, -⟩ := t.1 s m
    have e := Bool.and_eq_true_iff.1 e; exact .inr ⟨z, _, s, rfl, m, e.1, by simp only [Pl.txid, z, Option.mem_def.1 v, ← beq_iff_eq.1 e.2, d]; rfl⟩
  · rw [proveWith_eq] at g; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 g
    subst n; exact .inl ⟨y, z, y.body _ _ (cf.of y).hs _ fee ‹_›, _, rfl, ⟨by rw [k, c]; rfl, c ▸ (cons.inj (beq_iff_eq.1 i.1.2.1)).1, beq_iff_eq.1 i.1.2.2⟩, Option.mem_toList.1 (by rw [beq_iff_eq.1 i.2]; exact mem_cons_self), rfl, by simp only [Pl.txid, z]; rfl, rfl⟩
/-- the two calls under a plan's key: coin key, then the order -/
def tmpC (d : Dial) (a : AK) (b : Bq) (s : Bool) : Option (W × W) := do
  let r ← DefaultFormat.ask d.o d.P b.V a.au a.vr b.e (if s then b.r.quo d.o b.os.length a.t d.sp (tight d.sp (sfn (b.quo.getD []))) else b.r) b.os; let g ← b.V.req d.o d.P a.au a.vr b.e r; let q := if s then { g.2.2.2 with outs := g.2.2.2.outs ++ Vs.more d.o d.P g.1 r.ins.length r.to.length ((a.t + d.sp - 1) / d.sp) } else g.2.2.2
  let w := wired q ((← draft d.o d.P (fun _ => true) (a.pk d ·.2) b.e q r.z [] none r.lane).shuffle d.o); let k := bCk d.o d.P (a.pk d ·.2) b.e w.1 r.z [] r.lane
  pure (k, d.o.H DomainTagNumber.dig (k :: w.2.map fun i : Nat => d.o.num i))
theorem tmp_of {o : Ops W} {P Au low ks x q z ln p} (h : ChainCircuits.build o P Au low (fun _ => true) ks x q z [] ln = some p) : ∃ d ∈ draft o P (fun _ => true) ks x q z [] none ln,
    let w := wired q (d.shuffle o); let k := bCk o P ks x w.1 z [] ln; p.tmp = coin2 o k (o.H DomainTagNumber.dig (k :: w.2.map fun i : Nat => o.num i)) 2 := by
  obtain ⟨d, a, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨e, b, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨u, c, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [draft_eq] at b; obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 b).2
  obtain ⟨_, -, c⟩ := Option.bind_eq_some_iff.1 c; obtain ⟨_, -, c⟩ := Option.bind_eq_some_iff.1 c; cases c; exact ⟨d, a, rfl⟩
theorem tmp_eq {cc o k l x i pl co p y} (h : buildPlan cf cc o k l x i pl co = some p) (u : p.plan = some y) : ∃ a ∈ k[x.acct]?, ∃ b ∈ ask cf a l x i pl co, b.r.z = reqW l x i pl co ∧
    ∃ s, ∃ t ∈ tmpC (cf.at l) a b s, y.tmp = coin2 cf.d.o t.1 t.2 2 := by
  obtain ⟨-, -, -, -, a, v, ⟨-, z, -⟩ | ⟨-, b, g, ys, e, -, -, -, -, s, w, -, z, -⟩⟩ := build_act h <;> cases u.symm.trans z
  refine ⟨a, v, b, e, ?_, ?_⟩
  · simp only [ask, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e; obtain ⟨_, -, _, -, rfl⟩ := e; rfl
  · rcases s with s | ⟨-, s⟩ <;> [exists false; exists true] <;> obtain ⟨r, s1, s⟩ := Option.bind_eq_some_iff.1 s <;> obtain ⟨q, s2, s⟩ := Option.bind_eq_some_iff.1 s <;> obtain ⟨p0, s3, s⟩ := Option.bind_eq_some_iff.1 s <;>
      obtain ⟨_, -, s⟩ := Option.bind_eq_some_iff.1 s <;> obtain ⟨_, -, s⟩ := Option.bind_eq_some_iff.1 s <;> cases s <;> obtain ⟨d, s4, s5⟩ := tmp_of s3 <;>
      exact ⟨_, Option.bind_eq_some_iff.2 ⟨r, s1, Option.bind_eq_some_iff.2 ⟨q, s2, Option.bind_eq_some_iff.2 ⟨d, s4, rfl⟩⟩⟩, s5⟩
/-- One plan a key: two plans built under one key with one tmp are one plan, if the calls under them and the request words do not collide -/
theorem one_tmp {cc o o' k l l' x x' i i' pl pl' co co' p p' y y'} (h : buildPlan cf cc o k l x i pl co = some p) (h' : buildPlan cf cc o' k l' x' i' pl' co' = some p')
    (u : p.plan = some y) (u' : p'.plan = some y') (e : y.tmp = y'.tmp) (c : ∀ d, cc d o = cc d o')
    (nc : ∀ a ∈ k[x.acct]?, ∀ a' ∈ k[x'.acct]?, ∀ b ∈ ask cf a l x i pl co, ∀ b' ∈ ask cf a' l' x' i' pl' co', ∀ s s', ∀ t ∈ tmpC (cf.at l) a b s, ∀ t' ∈ tmpC (cf.at l') a' b' s',
      (coin2 cf.d.o t.1 t.2 2 = coin2 cf.d.o t'.1 t'.2 2 → t.1 = t'.1) ∧ (t.1 = t'.1 → b.r.z = b'.r.z))
    (rq : reqW l x i pl co = reqW l' x' i' pl' co' → (co, l, x, i, pl) = (co', l', x', i', pl')) : p = p' := by
  obtain ⟨a, v, b, g, z, _, t, m, w⟩ := tmp_eq h u; obtain ⟨a', v', b', g', z', _, t', m', w'⟩ := tmp_eq h' u'; have n := nc a v a' v' b g b' g' _ _ t m t' m'
  cases rq (z.symm.trans ((n.2 (n.1 (w.symm.trans (e.trans w')))).trans z')); simp only [buildPlan, c] at h h'; exact Option.some.inj (h.symm.trans h')
section
open TransparentLane _root_.Lane
theorem secs_any {c c' : Cf W Bytes} {w hs hs' x} (l : w.tied.length = hs.length) (m : x ∈ secsOf c' w hs') : ∃ y ∈ secsOf c w hs, y.1 = x.1 := by
  simp only [secsOf, mem_append, mem_filterMap, mem_map, mem_singleton, Option.map_eq_some_iff] at m ⊢
  rcases m with ⟨⟨_, _⟩, a, z, rfl, rfl⟩ | ⟨z, a, rfl⟩ | rfl
  · obtain ⟨i, u, e⟩ := getElem_of_mem (of_mem_zip a).2
    exact ⟨_, .inl ⟨(hs[i]'(l ▸ u), some z), mem_iff_getElem.2 ⟨i, by rw [length_zip]; omega, by rw [getElem_zip, e]⟩, z, rfl, rfl⟩, rfl⟩
  · exact ⟨_, .inr (.inl ⟨z, a, rfl⟩), rfl⟩
  · exact ⟨_, .inr (.inr rfl), rfl⟩
/-- on an accepted lane block, the ids that the program reads as spent are spent, and its free sections land -/
theorem spent_true {o} {c : Cf W Bytes} (on : c.off = 0) (dc : c.dec = FixedLane.decM) {s n t h b l} {lb : ByteArray} {y : LBlk W} (e : y.1 = (cutG lb.toList).1) (a : block o c s n y.1 y.2.1 y.2.2 = .ok t) :
    (keep cf h b lb l).spent ⊆ (TransparentLane.reads c).ins y ∧ ∀ w ∈ FixedLane.wire lb, ∀ x ∈ w.free, Lands c y x := by
  obtain ⟨w, A⟩ := block_ok on a; have d : FixedLane.wire lb = some w := by rw [← A.dec, dc, e]; rfl
  have tl : w.tied.length = y.2.1.length := by have := A.tie; simp only [ChainCircuits.Reads.tie, Bool.and_eq_true, beq_iff_eq, TransparentLane.reads, readB, A.dec] at this; simpa using this.1.1
  refine ⟨fun i m0 => ?_, fun w' u x m => ?_⟩
  · have q := secs_eq (c := FixedLane.cz) (y := ((cutG lb.toList).1, (netK cf.d).heads b, [])) d
    · obtain ⟨x, u, m⟩ := mem_flatMap.1 m0; obtain ⟨g, u, f⟩ := secs_any (c := c) tl (q ▸ u)
      exact mem_flatMap.2 ⟨g, secs_eq A.dec ▸ u, by rw [f]; exact m⟩
  · cases d.symm.trans u; unfold Lands; rw [secs_eq A.dec]; exact ⟨_, mem_append_right _ (mem_append_left _ (mem_map_of_mem m)), rfl, rfl⟩
end
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.spent_true
#print axioms WalletNet.PlanLaws.form_wire
#print axioms WalletNet.PlanLaws.one_tmp
