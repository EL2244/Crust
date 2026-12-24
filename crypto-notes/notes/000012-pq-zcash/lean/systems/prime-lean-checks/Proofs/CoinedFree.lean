import Proofs.Coins
import Proofs.PruneFrontier
/-! Coined, Free, Fixes. -/
namespace PrimeDesign.CoinSets
open PrunedValidator
variable {E : Env} {C : Ev → Prop} {c : Cfg} {Hi : Hist} {acc : W → W → Str → Bool} {iss : Nat → Nat}
def blks (bs : List Str) : List (List Body × Nat) := (bs.map fun s => ((parse s).getD []).map (·.body)).zipIdx
theorem blocks_len : ∀ {bs : List Str} {v v' : View Hi}, Ok E C (bs.foldlM (block c Hi acc) v) v' → v'.ch.len = v.ch.len + bs.length
  | [], _, _, h1 => ok_foldlM_nil.mp h1 ▸ rfl
  | _ :: _, _, _, h1 => by
    obtain ⟨u, h2, h3⟩ := ok_foldlM_cons.mp h1
    simp only [block, ok_bind, ok_pure] at h2
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := h2
    rw [blocks_len h3, List.length_cons]; exact Nat.add_right_comm ..
theorem world_inv {bs D N r Bk P o s} (X : Ctx c E C N r Bk P) (hw : Ok E C (world c Hi acc bs D N) r) (I : Inv E C iss [] o)
    (h1 : Ok E C ((blks bs).foldlM (take iss) o) s) : Inv E C iss (blks bs) s ∧ r.ch.len = bs.length ∧ (blks bs).flatMap (·.1) = r.ch.all.map (·.2) ∧
      ∀ x ∈ r.ch.all, ∃ b ∈ blks bs, b.2 = x.1 ∧ ∀ i ∈ x.2.eff.ins, i ∈ b.1.flatMap (·.eff.ins) := by
  have e0 := (world_mined hw).1
  have e : r.ch.all = (blks bs).flatMap fun b => b.1.map (b.2, ·) := by
    simp only [e0, mined, blks, List.zipIdx_map, List.map_flatMap, List.flatMap_map, Prod.map, List.map_map]; rfl
  have e1 : (blks bs).flatMap (·.1) = r.ch.all.map (·.2) := by simp only [e, List.map_flatMap, List.map_map, Function.comp_def, List.map_id']
  refine ⟨fold_inv X.good I h1 ?_, ?_, e1, fun x hx => ?_⟩
  · show Fresh E ((blks bs).flatMap (·.1))
    rw [e1]
    refine ⟨List.pairwise_map.mpr (X.fresh.imp fun h k => (h k).2.2), fun u m => ?_⟩
    rw [e0, List.map_map] at m; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp m; exact mined_outs t ht
  · simp only [world, validate, ok_bind, ok_pure] at hw
    obtain ⟨v, ⟨_, _, hv⟩, _, _, _, _, _, _, _, _, rfl⟩ := hw
    exact (blocks_len hv).trans (Nat.zero_add _)
  · obtain ⟨b, hb, m⟩ := List.mem_flatMap.mp (e ▸ hx)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp m
    exact ⟨b, hb, rfl, fun i hi => List.mem_flatMap.mpr ⟨u, hu, hi⟩⟩
theorem pool_sum : ∀ {l : List (Nat × Body)}, (∀ b ∈ l, b.2.eff.on = false → b.2.eff.vb = 0 ∧ b.2.fee = 0) →
    ((l.filter (·.2.eff.on)).map fun b => b.2.eff.vb + (b.2.fee : Int)).sum = ((l.map (·.2)).map net).sum
  | [], _ => rfl
  | b :: l, h => by
    have := pool_sum (l := l) fun x hx => h x (List.mem_cons_of_mem _ hx)
    have := h b List.mem_cons_self
    cases e : b.2.eff.on <;> simp only [List.filter_cons, e, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.sum_cons, true_imp_iff] at * <;> rw [net] <;> omega
theorem coined_of {hist : Cfg → Hist} (h1 : ∀ c, c.Ok → HistOK c (hist c)) : Coined hist := fun c E acc bs D N r iss s ws hc hw hx h2 => by
  refine Classical.or_iff_not_imp_left.mpr fun n1 => Classical.or_iff_not_imp_left.mpr fun n2 => ?_
  replace hw := (ok_self hw).mono fun _ => List.mem_append_left ((coins iss bs N.safe).log E)
  obtain ⟨Bk, P, X⟩ := ctx_of (h1 c hc) (step_ok c _ hc) (good_of n1 n2) hw hx
  replace h2 := (ok_self h2).mono fun _ => List.mem_append_right ((world c (hist c) acc bs D N).log E)
  generalize (world c (hist c) acc bs D N).log E ++ _ = L at *
  have G := X.good
  simp only [coins, ok_bind, ok_pure, ok_mapM, Prod.mk.injEq] at h2
  obtain ⟨_, a3, _, a4, rfl, rfl⟩ := h2
  obtain ⟨I, l, e, m⟩ := world_inv X hw start a3
  have off : ∀ b ∈ r.ch.all, b.2.eff.on = false → b.2.eff.vb = 0 ∧ b.2.fee = 0 := fun b hb e => by
    obtain ⟨t, _, k, ho⟩ := X.txok b hb
    obtain ⟨f0, _, _, _, f1, _⟩ := tx_facts ho
    rw [k] at f0 f1; exact ⟨(txid_wf f0).2.1 ((txid_wf f0).2.2.2.2 e).1, f1 e⟩
  refine ⟨I.nd, fun k hk b hb => List.filter_eq_nil_iff.mpr fun i hi e => let ⟨x, hx, _, q⟩ := m b hb
    (I.ins x hx i (q i hi)).1 (List.mem_map.mpr ⟨k, hk, by simpa [eq_comm] using e⟩), ?_,
    Classical.or_iff_not_imp_left.mpr fun n3 k hk hw' => (I.left k hk).imp_right fun ⟨i, hi, q, p⟩ => ?_⟩
  · have := I.val fun u hu => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (e ▸ hu)
      have := (funds_ok c _ _ _ _ _ _ X).clear.1 b hb; have := off b hb
      rw [Body.surplus]; cases e : b.2.eff.on <;> simp only [e, Bool.false_eq_true, ite_true, ite_false, true_imp_iff] at * <;> omega
    rw [e, ← pool_sum off, show (blks bs).map (iss ·.2) = (List.range r.ch.len).map iss by
      rw [l, List.range_eq_range', ← List.length_map, ← List.zipIdx_map_snd 0, List.map_map]; rfl] at this
    simp only [sv, Chain.pool, Chain.bodies] at *; omega
  · obtain ⟨y, hy, q', _⟩ := a4.right _ hw'
    rw [e, List.flatMap_map] at hi
    obtain ⟨b, hb, hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨u, hu, e1, e2⟩ := AuthorityProofs.inputs X n3 hb hi (owner_inj G q' p ▸ hy)
    exact ⟨u, hu, b, hb, e1, i, List.mem_filter.mpr ⟨e1 ▸ hi, decide_eq_true e2⟩, q⟩
/-- One induction on blocks: validate took the prefix, so no txid with an output recurred, so held ids are unused, so the next block's ids are new. -/
theorem free_run (h1 : HistOK c Hi) (hc : c.Ok) (G : Good E C) {D got o} (hD : Ok E C (stamps c Hi D) got) (I : Inv E C iss [] o) : ∀ (l : List Str) {v s},
    Ok E C (forget c Hi acc l.reverse) v → (∀ s ∈ v.owed, ∀ t ∈ mined l.reverse, ∀ z ∈ t.2.stamp, acc s.1 s.2 z.proof → s ∈ got) →
    Ok E C ((blks l.reverse).foldlM (take iss) o) s → ∃ w, Ok E C (validate c Hi acc l.reverse) w ∧ bare w = bare v
  | [], v, _, h, _, _ => ⟨v, h, rfl⟩
  | b :: l, v, s, h, hx, hs => by
    rw [List.reverse_cons] at h hx hs ⊢
    have ih := @free_run h1 hc G _ _ _ hD I l
    generalize l.reverse = bs at *
    rw [blks, List.map_append, List.zipIdx_append] at hs
    obtain ⟨s0, k1, k2⟩ := ok_foldlM_append.mp hs
    obtain ⟨_, k2, _⟩ := ok_foldlM_cons.mp k2
    obtain ⟨i0, j0, h⟩ := ok_bind.mp h
    obtain ⟨u, j1, j2⟩ := ok_foldlM_append.mp h
    obtain ⟨_, j2, j3⟩ := ok_foldlM_cons.mp j2
    cases ok_foldlM_nil.mp j3
    have hu : ∀ s ∈ (bare u).owed, ∀ t ∈ mined bs, ∀ z ∈ t.2.stamp, acc s.1 s.2 z.proof → s ∈ got := fun s a t m => by
      simp only [onto, block, ok_bind, ok_pure] at j2
      obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := j2
      exact hx s (List.mem_append_left _ a) t (by rw [mined, List.zipIdx_append, List.flatMap_append]; exact List.mem_append_left _ m)
    obtain ⟨w, q1, q2⟩ := ih (ok_bind.mpr ⟨i0, j0, j1⟩) hu k1
    replace j2 : Ok E C (block c Hi acc (bare w) b) v := q2 ▸ j2
    rw [← q2] at hu
    obtain ⟨obs, d1, d2⟩ := ok_bind.mp hD
    cases ok_pure.mp d2
    have hw : Ok E C (world c Hi acc bs D ⟨[], [], [], []⟩) _ := ok_bind.mpr ⟨w, q1, ok_bind.mpr ⟨obs, d1, ok_bind.mpr ⟨_, ok_mapM.mpr .nil,
      ok_bind.mpr ⟨_, ok_mapM.mpr .nil, ok_bind.mpr ⟨_, ok_mapM.mpr .nil, ok_pure.mpr rfl⟩⟩⟩⟩⟩
    obtain ⟨Bk, P, X⟩ := ctx_of h1 (step_ok c _ hc) G hw hu
    obtain ⟨J, ln, _, m⟩ := world_inv X hw I k1
    have nw := (take_inv G J k2).1
    obtain ⟨i1, q0, q1⟩ := ok_bind.mp q1
    suffices ∃ w', Ok E C (block c Hi acc w b) w' ∧ bare w' = bare v from this.imp fun _ k =>
      ⟨ok_bind.mpr ⟨i1, q0, ok_foldlM_append.mpr ⟨w, q1, ok_foldlM_cons.mpr ⟨_, k.1, ok_foldlM_nil.mpr rfl⟩⟩⟩, k.2⟩
    simp only [block, ok_bind, ok_get, ok_need, ok_pure] at j2 ⊢
    obtain ⟨txs, a0, ids, a1, _, ⟨a2, a3, a4, a5, a6, a7, a8, a9⟩, r, b1, st, b2, rfl⟩ := j2
    rw [bare_bod, List.forall_mem_map] at a7
    refine ⟨_, ⟨txs, a0, ids, a1, (), ⟨a2, a3, a4, a5, a6, a7, ?_, a9⟩, r, b1, st, b2, rfl⟩,
      by simp only [bare, List.map_append, List.map_map, Function.comp_def]⟩
    rw [List.flatMap_append] at a8 ⊢
    refine List.nodup_append.mpr ⟨X.ids, (List.nodup_append.mp a8).2.1, fun _ m1 _ m2 e => ?_⟩
    simp only [List.mem_flatMap, List.mem_map] at m1 m2
    obtain ⟨x, hx, i, hi, rfl⟩ := m1
    obtain ⟨_, ⟨t, ht, rfl⟩, j, hj, rfl⟩ := m2
    obtain ⟨y, hy, e1, e2⟩ := m x hx
    have := nw y hy i (e2 i hi) j (List.mem_flatMap.mpr ⟨_, by simp only [a0]; exact List.mem_map_of_mem ht, hj⟩) e
    simp only [e1, List.length_map] at this
    have l1 : x.1 < w.ch.len := X.ht.2 x hx
    have l2 : w.ch.len = bs.length := ln
    have l3 : w.ch.len < 2 ^ 32 := a3
    have := num_inj (by omega) (by omega) this; omega
theorem free_of {hist : Cfg → Hist} (h1 : ∀ c, c.Ok → HistOK c (hist c)) : Free hist := fun c E acc bs D v got iss hc hv hD hx hs => by
  refine Classical.or_iff_not_imp_left.mpr fun n1 => Classical.or_iff_not_imp_left.mpr fun n2 => ?_
  have G := good_of n1 n2
  obtain ⟨_, hs⟩ := Option.isSome_iff_exists.mp hs
  replace hs := (ok_self hs).mono fun _ => List.mem_append_right ((forget c (hist c) acc bs).log E ++ (stamps c (hist c) D).log E)
  replace hv := (ok_self hv).mono fun _ m => List.mem_append_left ((coins iss bs []).log E) (List.mem_append_left ((stamps c (hist c) D).log E) m)
  replace hD := (ok_self hD).mono fun _ m => List.mem_append_left ((coins iss bs []).log E) (List.mem_append_right ((forget c (hist c) acc bs).log E) m)
  generalize (forget c (hist c) acc bs).log E ++ _ ++ _ = L at *
  simp only [coins, ok_bind, ok_pure, ok_mapM] at hs
  obtain ⟨_, a3, _⟩ := hs
  rw [← List.reverse_reverse bs] at hv hx a3 ⊢
  obtain ⟨w, k, _⟩ := free_run (h1 c hc) hc G hD start _ hv hx a3
  exact Option.isSome_iff_exists.mpr ⟨w, k.1⟩
end CoinSets
theorem fixes : Fixes := fun _ x y _ a b => Classical.or_iff_not_imp_left.mpr fun n =>
  m_inj (good_of n fun ⟨l, r, m, _⟩ => (List.mem_append.mp m).elim (q_m x l r) (q_m y l r))
    ((ok_self a).mono fun _ => List.mem_append_left _) ((ok_self b).mono fun _ => List.mem_append_right _)
end PrimeDesign
#print axioms PrimeDesign.CoinSets.free_of
