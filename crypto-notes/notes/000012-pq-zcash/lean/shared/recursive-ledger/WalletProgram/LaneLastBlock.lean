import WalletProgram.NetMessages
import LedgerRules.LaneMintRows
/-! The lane, last block: who signed a spend; a free section with inputs is mined once. -/
namespace LedgerRules.HushGames.OnceLinks
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe _root_.Lane
variable {o : Ops W4} {c : Cf W4 Bytes} {net : Prim} {B : List (Cl Nat)}
theorem ids_fil {P : Lane.Par Nat Bytes} {y} {i : Lane.Item Nat Bytes} {e : Ent Nat} (f : i.outs = (i.eff y).outs) (m : (e.id, (⟨0, e.v, e.d, e.w⟩ : Lane.Out Nat)) ∈ itemIds P y i) : Fil P e := by
  obtain ⟨mu, a, m⟩ := mem_flatMap.1 m; obtain ⟨k, u, v⟩ := mem_ids.1 m; exact ⟨mu, k, _, by simpa using v, Option.mem_toList.1 a, f ▸ u⟩
theorem item_outs (x m v y) : (TransparentLane.item c x m v).outs = ((TransparentLane.item c x m v).eff y).outs := by unfold TransparentLane.item; split <;> simp [Item.outs, Item.eff, Sec.tx, Tx.eff]
theorem spend_last (on : c.off = 0) (N : NoCol c.P)
    {ch s n s' b} {y : LBlk W4} (r : (laneBuilt o c).Run ch s) (a : block o c s n y.1 y.2.1 y.2.2 = .ok s') (d : c.dec y.1 = some b) {t} (mt : t ∈ txs c b y.2.1) {q} (mq : q ∈ t.ins)
    {e0} (f0 : Fil c.P e0) (i0 : e0.id = q.id) : ∃ mu e h, hMu c.P t.eff = some mu ∧ keyOk c.P h mu e q = true ∧ e.w = e0.w := by
  obtain ⟨b', A⟩ := block_ok on a; cases A.dec.symm.trans d; obtain ⟨ord, pm, rn⟩ := A.run; have V := (laneBuilt_paid on N r (suffix_refl _)).2.1.2
  obtain ⟨u, _, ⟨v, -⟩, f⟩ := (block_new (Q := Fil c.P) rn (fun e ⟨_, i, _, _, e4⟩ => ids_fil (by cases i <;> rfl) e4) V).2 t (pm.symm.subset mt)
  simp only [Lane.apply, Option.bind_eq_some_iff] at f; obtain ⟨mu, hm, z, hz, -⟩ := f; obtain ⟨e, me, ie, ok⟩ := spend_each hz q mq
  have ve := v e ((spend_spec hz).1.subset (mem_append_left _ me))
  exact ⟨mu, e, _, hm, ok, fil_one N ve f0 (ie.trans i0.symm)⟩
theorem own_key (hh : c.P.h = hB net.H fun _ => true) (nm : c.P.num = id) (N : NoCol (c.lim B).P) {z : Text} {vr j t mu e q} (k : viewC net o z vr j ⊆ B) (z0 : z.th' = 0) (n : z.keys ≠ [])
    (nd : z.keys.Nodup) (r : ∀ a ∈ z.less ++ z.keys, a < 2 ^ 256) (w : e.w = ((view net o z vr).addr net j 0).w) (h : opens (c.lim B).P t mu e q = true) :
    ∃ lam ∈ (view net o z vr).leaves.map (lw net), ∃ g, (c.lim B).P.h tLf (leafWords (c.lim B).P q.leaf) = some lam ∧ (c.lim B).P.h tMsg [mu, lam] = some g ∧ q.tris.length = z.th ∧
      (q.tris.map fun u => (u.alg, u.key)).Nodup ∧ ∀ u ∈ q.tris, (u.alg = 1 ∧ u.key ∈ z.keys ∨ u.alg = 255) ∧ c.P.vf t u.alg u.key g u.ev = true := by
  simp only [viewC, cons_subset] at k
  simp only [Text.less, cons_append, nil_append, forall_mem_cons] at r
  have ne : memQuad net o z vr ≠ [] := by simp [memQuad, n]
  have mm : ∀ u ∈ memQuad net o z vr, u.1 = 1 ∧ u.2 ∈ z.keys ∨ u.1 = 255 ∧ u.2 < 2 ^ 256 := fun u m => (mem_append.1 m).imp
    (fun m => let ⟨_, p, s⟩ := mem_map.1 m; s ▸ ⟨rfl, p⟩) fun m => by split at m; cases m; cases mem_singleton.1 m; exact ⟨rfl, hN_lt⟩
  have kr := key_root hh nm k.2.2.2.2 fun p u s => (mm u (tb_get ne s).1).elim (fun v => ⟨by omega, r.2.2.2.2.2 _ v.2⟩) fun v => ⟨by omega, v.2⟩
  have ev : troot net 5 7 (view net o z vr).ws = tval net (tb 7 (memQuad net o z vr)) := by
    rw [tb_val ne]; simp only [view, memQuad, map_append, map_map]; split <;> rfl
  have rho : (view net o z vr).rho = hN net 2 [z.th, tval net (tb 7 (memQuad net o z vr)), 0] := by simp only [view, z0, ite_true] at ev ⊢; rw [ev]; rfl
  have l1 : leafHash (c.lim B).P ⟨z.th, tb 7 (memQuad net o z vr), 0⟩ = some (view net o z vr).rho := by
    rw [leafHash, kr, rho]; show (c.lim B).P.h 2 [c.P.num _, _, c.P.num _] = _; rw [nm]; exact lim_hN hh k.2.1 (forall_mem_cons.2 ⟨r.2.1, lt2 tval_lt (Nat.two_pow_pos _)⟩)
  have hw := (lim_hN hh k.1 (lt2 (rho ▸ hN_lt) hN_lt)).trans (congrArg some w.symm)
  obtain ⟨-, lf, g, ⟨lam, u1, u2⟩, V⟩ := opens_via N (pol := .leaf _) l1 hw h
  have m := V.mem; have p0 : q.path = [] := by cases e : q.path; rfl; rw [e] at m; cases m
  rw [p0] at m; cases m; cases u1.symm.trans l1
  have K := fun u m => tb_get ne (V.keys u m).1
  refine ⟨_, by simp [view, z0, troot], g, ?_, u2, V.len, pairwise_map.2 ((pairwise_map.1 V.nd).imp_of_mem fun p s d i => d ((K _ s).2 ?_ _ (i ▸ (V.keys _ p).1))), fun u m => ⟨(mm _ (K u m).1).imp_right (·.1), (V.keys u m).2⟩⟩
  · unfold opens at h; split at h; cases h; rename_i h1; split at h; cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; obtain ⟨x, hx, hc⟩ := Option.bind_eq_some_iff.1 h1; rw [p0] at hc; cases hc
    rw [hx, (cons.inj (N.h h.1.1.1.1.1 hw).2).1]
  · refine nodup_append.2 ⟨pairwise_map.2 (nd.imp fun d i => d (congrArg Prod.snd i)), by split <;> simp, fun _ p _ s i => ?_⟩
    obtain ⟨_, _, rfl⟩ := mem_map.1 p; split at s; cases s; cases i ▸ mem_singleton.1 s
theorem lim_le {t l v} (h : (c.lim B).P.h t l = some v) : c.P.h t l = some v := (Option.ite_none_right_eq_some.1 h).2
/-- the calls of an accepted block's sections are listed -/
theorem sec_sub {ch s y x} (h : (laneBuilt o c).Run ch s) (k : TransparentLane.laneC o c ch ⊆ B) (m : y ∈ ch) (u : x ∈ (reads c).secs y) : cSec c x ⊆ B := by
  induction h with
  | nil => cases m
  | @cons ch s z s' r a ih =>
    obtain ⟨k1, k2⟩ := append_subset.1 k; rcases mem_cons.1 m with rfl | m; swap; exact ih k2 m
    obtain ⟨b, h1, a⟩ := bind_ok a; obtain ⟨g, h2, -⟩ := bind_ok a; rw [(run_lim r k2).2] at k1; rw [secs_eq h1] at u
    simp only [cBlock, th, h1, h2, Option.toList_some, flatMap_singleton, append_subset] at k1; exact fun _ v => k1.1 (mem_flatMap.2 ⟨x, u, v⟩)
theorem sec_tx {b hs x} (m : x ∈ secsOf c b hs) (i : x.1.2.2.ins ≠ []) (k : cSec c x ⊆ B) : x.1.2.1 = false ∧ x.1.1 = b.y ∧ ∃ f, let t := x.1.2.2.tx c b.y x.2.1 x.2.2 f; t ∈ txs c b hs ∧ t ∈ txs (c.lim B) b hs := by
  have l := sec_lim k
  simp only [secsOf, mem_append, mem_filterMap, mem_map, Option.map_eq_some_iff, mem_singleton] at m
  rcases m with ⟨⟨h, _⟩, u, s, rfl, rfl⟩ | ⟨s, u, rfl⟩ | rfl
  · exact ⟨rfl, rfl, h.fee, mem_append_left _ (mem_map.2 ⟨_, u, rfl⟩), mem_append_left _ (mem_map.2 ⟨_, u, by simp only [Sec.tx, Option.getD_some]; rw [l.2.1]⟩)⟩
  · refine ⟨rfl, rfl, 0, mem_append_right _ (mem_map.2 ⟨_, u, rfl⟩), mem_append_right _ (mem_map.2 ⟨_, u, ?_⟩)⟩
    have e : s.dig (c.lim B) = s.dig c := l.1; simp only [Sec.tx, e]; exact congrArg (fun v : Option Nat => (⟨_, _, _, _, _, _, _, v.getD 0⟩ : Lane.Tx Nat Bytes)) l.2.1
  · exact absurd rfl i
theorem once_le {α β γ} [DecidableEq β] {l : List α} {f : α → List γ} {g : α → β} {v i} (n : (l.flatMap f).Nodup) (h : ∀ a ∈ l, g a = v → i ∈ f a) : (l.map g).count v ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have n := nodup_append.1 (flatMap_cons ▸ n); rw [map_cons, count_cons]; split; swap; exact ih n.2.1 fun x m => h x (.tail _ m)
    rename_i e; rw [count_eq_zero.2 fun m => let ⟨x, u, w⟩ := mem_map.1 m; n.2.2 _ (h a (.head _) (eq_of_beq e)) _ (mem_flatMap.2 ⟨x, u, h x (.tail _ u) w⟩) rfl]; exact Nat.le_refl _
end LedgerRules.HushGames.OnceLinks
