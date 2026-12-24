import LedgerRules.LaneEntryBirth
import LedgerRules.BuiltLaneNode
/-! The lane: a section that passes on its own coins passes on the node's state. -/
namespace Lane
open List
variable {W E : Type} [DecidableEq W] {P : Par W E}
theorem file_more {mu cb j l s s'} (h : file P mu cb j l s = some s') : s'.seen = s.seen ∧ ∀ o ∈ l, o.v ≠ 0 := by
  induction l generalizing j s with
  | nil => cases h; simp
  | cons o r ih =>
    unfold file at h; split at h; · cases h
    split at h
    · obtain ⟨id, h1, h2⟩ := Option.bind_eq_some_iff.1 h; split at h2; · cases h2
      exact ⟨(ih h2).1, forall_mem_cons.2 ⟨‹_›, (ih h2).2⟩⟩
    · exact ⟨(ih h).1, forall_mem_cons.2 ⟨‹_›, (ih h).2⟩⟩
def Keep (P : Par W E) (l : List (Item W E)) (s s' : St W) : Prop :=
  (∀ i, (i ∈ s.U.map (·.id) ∨ ∃ t ∈ l, ∃ m ∈ itemIds P s.ht t, m.2.kind = 0 ∧ m.1 = i) → i ∈ s'.U.map (·.id) ∨ ∃ x, .tx x ∈ l ∧ i ∈ x.eff.ids) ∧ ∀ z ∈ s'.seen, z ∈ s.seen ∨ ∃ x, .tx x ∈ l ∧ x.outs ≠ [] ∧ hMu P x.eff = some z.1
theorem step_keep {s s' t} (h : step P s t = some s') : Keep P [t] s s' := by
  have nw {mu cb l s s'} (f : file P mu cb 0 l s = some s') {m} (a : m ∈ idsOf P mu 0 l) (k : m.2.kind = 0) := ((file_has f).2 m a).resolve_right fun u => (mem_mints u).elim fun _ v => v.2.1 k
  cases t with
  | tx x =>
    simp only [step, apply, Option.bind_eq_some_iff] at h; obtain ⟨mu, hm, a, ha, _, _, f⟩ := h; split at f; rotate_left; · cases f
    refine ⟨fun i m => ?_, fun z m => ?_⟩
    · rcases m with m | ⟨_, t, m, q, k, rfl⟩; rotate_left; cases mem_singleton.1 t; exact .inl (nw f (by simpa [itemIds, Item.eff, Item.outs, hm] using q) k)
      obtain ⟨e, m0, rfl⟩ := mem_map.1 m; obtain ⟨p1, m1, -⟩ := spend_spec ha
      rcases mem_append.1 (p1.symm.subset m0) with m | m; exact .inr ⟨x, .head _, show _ ∈ map _ _ from m1 ▸ mem_map_of_mem m⟩
      exact .inl (mem_map_of_mem ((file_has f).1 m))
    · rw [(file_more f).1] at m; dsimp only at m; split at m; rotate_left; exact .inl m
      refine (mem_cons.1 m).symm.imp_right fun e : z = _ => ⟨x, .head _, ?_, e ▸ hm⟩; simp_all [Eff.bare, Tx.eff]
  | cb o c =>
    simp only [step, close, Option.bind_eq_some_iff] at h; obtain ⟨mu, hm, f⟩ := h; split at f; rotate_left; · cases f
    obtain ⟨s1, f1, e⟩ := Option.bind_eq_some_iff.mp f; cases e
    refine ⟨fun i m => .inl ?_, fun z m => .inl ((file_more f1).1 ▸ (mem_filter.1 m).1 :)⟩
    rcases m with m | ⟨_, t, m, q, k, rfl⟩; exact map_subset _ (file_has f1).1 m; cases mem_singleton.1 t; exact nw f1 (by simpa [itemIds, Item.eff, Item.outs, hm] using q) k
theorem block_keep {s s' l o c} (h : run P s (blockItems l o c) = some s') : Keep P (blockItems l o c) s s' := by
  induction l generalizing s with
  | nil => obtain ⟨s1, a, b⟩ := Option.bind_eq_some_iff.mp h; cases b; exact step_keep a
  | cons x r ih =>
    obtain ⟨s1, a, b⟩ := Option.bind_eq_some_iff.mp h; have ht := (apply_total P a).2; obtain ⟨a2, a3⟩ := step_keep a; obtain ⟨b2, b3⟩ := ih b
    have u {i} (m : i ∈ s1.U.map (·.id) ∨ ∃ y, .tx y ∈ [Item.tx x] ∧ i ∈ y.eff.ids) : i ∈ s'.U.map (·.id) ∨ ∃ y, .tx y ∈ blockItems (x :: r) o c ∧ i ∈ y.eff.ids :=
      m.elim (fun m => (b2 i (.inl m)).imp_right fun ⟨y, p, q⟩ => ⟨y, .tail _ p, q⟩) fun ⟨y, p, q⟩ => .inr ⟨y, mem_singleton.1 p ▸ .head _, q⟩
    refine ⟨fun i m => ?_, fun z m => (b3 z m).elim (fun m => (a3 z m).imp_right fun ⟨y, p, q⟩ => ⟨y, mem_singleton.1 p ▸ .head _, q⟩) fun ⟨y, p, q⟩ => .inr ⟨y, .tail _ p, q⟩⟩
    rcases m with m | ⟨t, p, q⟩; exact u (a2 i (.inl m))
    rcases mem_cons.1 p with rfl | p; exact u (a2 i (.inr ⟨_, .head _, q⟩)); exact (b2 i (.inr ⟨t, p, ht ▸ q⟩)).imp_right fun ⟨y, p, q⟩ => ⟨y, .tail _ p, q⟩
end Lane
namespace LedgerRules.ChainCircuits.TransparentLane
open _root_.Lane List
variable {o : Ops W4} {c : Cf W4 Bytes}
theorem tx_of {b : Wire Bytes} {hs t} (m : t ∈ txs c b hs) : t.ins = [] ∧ t.outs = [] ∨ ∃ x ∈ secsOf c b hs, x.1.2.1 = false ∧ t.eff = (x.1.2.2.tx c x.1.1 x.2.1 x.2.2 0).eff := by
  rcases mem_append.1 m with m | m
  · obtain ⟨⟨h, _ | x⟩, u, rfl⟩ := mem_map.1 m; exact .inl ⟨rfl, rfl⟩; exact .inr ⟨_, mem_append_left _ (mem_filterMap.2 ⟨_, u, rfl⟩), rfl, rfl⟩
  · obtain ⟨x, u, rfl⟩ := mem_map.1 m; exact .inr ⟨_, mem_append_right _ (mem_append_left _ (mem_map_of_mem u)), rfl, rfl⟩
theorem run_keep (on : c.off = 0) {ch s} (h : (laneBuilt o c).Run ch s) :
    (∀ i, (∃ x ∈ ch.flatMap (reads c).secs, ∃ m ∈ idsX c x, m.2.kind = 0 ∧ m.1 = i) → i ∈ s.U.map (·.id) ∨ ∃ x ∈ ch.flatMap (reads c).secs, i ∈ x.1.2.2.ins.map (·.id)) ∧
    (∀ z ∈ s.seen, ∃ x ∈ ch.flatMap (reads c).secs, hMu c.P (x.1.2.2.tx c x.1.1 x.2.1 x.2.2 0).eff = some z.1) ∧
    ∀ y r, y :: r <:+ ch → ∀ x ∈ (reads c).secs y, x.1.1 = 1 + r.length ∧ (x.1.2.1 = false → vO x.1.2.2.outs ≤ x.1.2.2.vin + x.2.2.toNat ∧ ∀ q ∈ x.1.2.2.outs, q.v ≠ 0) := by
  induction h with
  | nil => exact ⟨by simp, nofun, by simp⟩
  | @cons ch s y s' _ a ih =>
    obtain ⟨b, A⟩ := block_ok on a; obtain ⟨ord, pm, rn⟩ := A.run; obtain ⟨k2, k3⟩ := block_keep rn; obtain ⟨i2, i3, i4⟩ := ih; rw [flatMap_cons]; have se := secs_eq A.dec
    have tx {x} (m : Item.tx x ∈ blockItems ord b.cb b.extra) := tx_of (pm.subset (a := x) (by simpa [blockItems] using m))
    have u {i} (m) : i ∈ s'.U.map (·.id) ∨ ∃ x ∈ (reads c).secs y ++ ch.flatMap (reads c).secs, i ∈ x.1.2.2.ins.map (·.id) := (k2 i m).imp_right fun ⟨x, p, q⟩ => by
      rcases tx p with e | ⟨z, u, -, e⟩; simp [Tx.eff, e] at q; exact ⟨z, mem_append_left _ (se ▸ u), by simpa [e, Tx.eff, Sec.tx] using (e ▸ q :)⟩
    have lo {i} (m) := (i2 i m).elim (fun m => u (.inl m)) fun ⟨x, p, q⟩ => Or.inr ⟨x, mem_append_right _ p, q⟩
    refine ⟨fun i m => ?_, fun z m => ?_, fun z r e x m => ?_⟩
    · obtain ⟨x, p, q⟩ := m; rcases mem_append.1 p with p | p; rotate_left; exact lo ⟨x, p, q⟩
      refine u (.inr ?_); rw [se] at p; have y0 := (sec_tx p).1.trans A.ht.1; unfold idsX item at q; rw [y0] at q
      rcases (sec_tx p).2 with ⟨t, -⟩ | ⟨t, g, w⟩ <;> simp only [t, if_true, Bool.false_eq_true, if_false] at q
      · refine ⟨_, mem_append_right _ (.head _), ?_⟩
        rcases mem_append.1 p with p | p; (obtain ⟨_, -, p⟩ := mem_filterMap.1 p; obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 p; cases t)
        rcases mem_append.1 p with p | p; (obtain ⟨_, -, rfl⟩ := mem_map.1 p; cases t); cases mem_singleton.1 p; exact q
      · exact ⟨_, mem_append_left _ (mem_map_of_mem (pm.symm.subset w)), A.ht.1 ▸ q⟩
    · refine (k3 z m).elim (fun m => (i3 z m).imp fun _ ⟨p, q⟩ => ⟨mem_append_right _ p, q⟩) fun ⟨x, p, n, q⟩ => ?_
      obtain ⟨t, u, -, e⟩ := (tx p).resolve_left (n ·.2); exact ⟨t, mem_append_left _ (se ▸ u), e ▸ q⟩
    · rcases suffix_cons_iff.1 e with e | e; rotate_left; exact i4 z r e x m
      cases e; rw [secs_eq A.dec] at m; refine ⟨(sec_tx m).1.trans A.ht.2, fun f => ?_⟩; obtain ⟨-, g, w⟩ := (sec_tx m).2.resolve_left (by simp [f])
      obtain ⟨_, _, -, f⟩ := (block_new (Q := fun _ => True) rn (fun _ _ => trivial) fun _ _ => trivial).2 _ (pm.symm.subset w); have := (funded f).1
      simp only [Lane.apply, Option.bind_eq_some_iff] at f; obtain ⟨_, -, _, -, _, -, f⟩ := f; split at f; rotate_left; cases f
      exact ⟨by simp only [Sec.tx] at this; omega, (file_more f).2⟩
/-- an id names one entry on all chains; a coinbase's names its height -/
theorem born_one (on : c.off = 0) (N : NoCol c.P) {ch s ch' s' e e'} (h : (laneBuilt o c).Run ch s) (h' : (laneBuilt o c).Run ch' s')
    (a : Born c ch e) (b : Born c ch' e') (i : e.id = e'.id) : e.v = e'.v ∧ e.w = e'.w ∧ (e'.cb = true → e.cb = true ∧ e.ht = e'.ht) := by
  have inv {x : (Nat × Bool × Sec Bytes) × W4 × Int} {m} (u : m ∈ idsX c x) : ∃ mu j, hMu c.P ((item c x.1 x.2.1 x.2.2).eff x.1.1) = some mu ∧ c.P.h tId [mu, c.P.num j] = some m.1 ∧ x.1.2.2.outs[j]? = some m.2 := by
    obtain ⟨mu, p, u⟩ := mem_flatMap.1 u; obtain ⟨j, u, v⟩ := mem_ids.1 u; refine ⟨mu, j, Option.mem_toList.1 p, by simpa using v, ?_⟩; unfold item at u; split at u <;> simpa [Item.outs, Sec.tx] using u
  obtain ⟨y, r, a1, a2, x, a4, a5, a6⟩ := a; obtain ⟨y', r', b1, b2, x', b4, b5, b6⟩ := b
  obtain ⟨_, j, p1, p2, p3⟩ := inv a6; obtain ⟨_, _, q1, q2, q3⟩ := inv b6; have := (N.h p2 (i ▸ q2)).2; simp only [cons.injEq, and_true] at this; obtain ⟨rfl, n⟩ := this; cases N.num n
  have ef := mu_inj N p1 q1; have u := (run_keep on h).2.2 _ _ a1 _ a4; have u' := ((run_keep on h').2.2 _ _ b1 _ b4).1
  have oe : x.1.2.2.outs = x'.1.2.2.outs := by have := congrArg Eff.outs ef; unfold item at this; split at this <;> split at this <;> exact this
  rw [oe, q3] at p3; simp only [Option.some.injEq, Out.mk.injEq] at p3; refine ⟨p3.2.1.symm, p3.2.2.2.symm, fun t => ?_⟩
  rw [a5, a2, b2, ← u.1, ← u']; unfold item at ef; rw [if_pos (b5.symm.trans t)] at ef; split at ef; exact ⟨‹_›, congrArg Eff.exp ef⟩
  obtain ⟨u1, u2⟩ := u.2 (by simp_all); rw [show x.1.2.2.vin = 0 from congrArg Eff.vin ef, show x.2.2.toNat = 0 from congrArg Eff.up ef, oe] at u1; rw [oe] at u2
  obtain ⟨l, t, z⟩ := append_of_mem (mem_of_getElem? q3); have := u2 _ (mem_of_getElem? q3); rw [z] at u1; simp [vO] at u1 this; omega
end LedgerRules.ChainCircuits.TransparentLane
