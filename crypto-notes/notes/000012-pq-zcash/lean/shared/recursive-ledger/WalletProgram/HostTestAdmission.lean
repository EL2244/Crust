import WalletProgram.LaneSectionState
import WalletProgram.LaneLastBlock
/-! From the host's test to the node's admission. -/
namespace Lane
open List
variable {P : Par Nat LedgerRules.Bytes}
structure Up (P : Par Nat LedgerRules.Bytes) : Prop where
  vf : ∀ {y y' a k m e}, y ≤ y' → P.vf y a k m e = true → P.vf y' a k m e = true
  id : ∀ {e mu k}, hMu P e = some mu → k < 2 ^ 256 → ∃ i, P.h tId [mu, P.num k] = some i
theorem key_up (u : Up P) {y y' mu e e' i} (h : keyOk P y mu e i = true) (l : y ≤ y') (a : e.w = e'.w ∧ (e'.cb = true → e.cb = true ∧ e.ht = e'.ht)) : keyOk P y' mu e' i = true := by
  unfold keyOk opens triOk at *; rw [← a.1]
  split at h; cases h; split at h; cases h; simp only [Bool.and_eq_true, decide_eq_true_eq, all_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨⟨⟨⟨⟨⟨h1, by omega⟩, fun t => by have := a.2 t; have := h3 this.1; omega⟩, h4⟩, h5⟩, fun q m => (h6 q m).imp_right (u.vf l)⟩, h7⟩
end Lane
namespace LedgerRules.ChainCircuits.TransparentLane
open _root_.Lane List
variable {o : Ops W4} {c : Cf W4 Bytes} {B : List (Cl Nat)}
theorem move (on : c.off = 0) (N : NoCol (c.lim B).P) (u : Up c.P)
    {ch s ch0 t es} (h : (laneBuilt o (c.lim B)).Run ch s) (h0 : (laneBuilt o (c.lim B)).Run ch0 t) (bo : ∀ e ∈ es, Born (c.lim B) ch0 e) {x : Sec Bytes} {y m v z} {f : Nat} (k : cSec c ((y, false, x), m, v) ⊆ B)
    (a : Lane.apply c.P ⟨es, v.toNat, 0, [], y, []⟩ (x.tx c y m v 0) = some z) (n : (x.ins.map (·.id)).Nodup) (i : x.ins.map (·.id) ⊆ s.U.map (·.id)) (l : y ≤ s.ht ∧ s.ht ≤ x.exp ∧ c.branch y = c.branch s.ht)
    (ln : x.outs.length < 2 ^ 256) (tn : v + f ≤ pooled ch) (nz : ∀ l, (c.lim B).P.h 16 l ≠ some 0) (cx : x.ins = [] → ∀ w ∈ ch.flatMap (reads (c.lim B)).secs, c.up w.2.1 ≠ c.up m) :
    (Lane.apply c.P s (x.tx c s.ht m v f)).isSome ∧ ∀ e ∈ es, ∀ e' ∈ s.U, e.id = e'.id → e.w = e'.w := by
  have one {e e'} (p : e ∈ es) (q : e' ∈ s.U) := born_one (c := c.lim B) on N h0 h (bo e p) ((laneBuilt_born (c := c.lim B) on h).1 e' q)
  refine ⟨?_, fun e p e' q r => (one p q r).2.1⟩
  obtain ⟨-, ⟨pb, -⟩, G, I, -⟩ := laneBuilt_paid (c := c.lim B) on N h (suffix_refl _); obtain ⟨-, k3, -⟩ := run_keep (c := c.lim B) on h
  simp only [Lane.apply, Option.bind_eq_some_iff] at a; obtain ⟨mu, hm, r, hr, _, -, a⟩ := a; split at a; rotate_left; cases a
  rename_i g; have pos := (file_more a).2; have ef : (x.tx c s.ht m v f).eff = (x.tx c y m v 0).eff := by simp only [Tx.eff, Sec.tx, Sec.ctx, l.2.2]
  have k2 := append_subset.1 (append_subset.1 k).2; have hl : hMu (c.lim B).P (x.tx c y m v 0).eff = some mu := (mu_lim k2.1).trans hm
  have ki : cIds c.P mu 0 x.outs ⊆ B := by have := k2.2; simp only [item, Bool.false_eq_true, if_false, Item.eff, hm, Item.outs] at this; simpa [th, Sec.tx] using this
  obtain ⟨F, hF⟩ : ∃ F : Nat → Ent Nat, ∀ j ∈ s.U.map (·.id), F j ∈ s.U ∧ (F j).id = j := Classical.axiomOfChoice (r := fun j e => j ∈ s.U.map (·.id) → e ∈ s.U ∧ e.id = j) fun j =>
    if m : j ∈ s.U.map (·.id) then (mem_map.1 m).imp fun _ a _ => a else ⟨⟨0, 0, 0, 0, 0, false⟩, (absurd · m)⟩
  obtain ⟨p1, m1, -⟩ := spend_spec hr; have es' {e} (p : e ∈ r.1) := p1.subset (mem_append_left _ p)
  obtain ⟨r', hr'⟩ := spend_ok (idOf := (·.id)) (ok := keyOk c.P s.ht mu) I.nd n (F ·.id) fun q p => have w := hF _ (i (mem_map_of_mem p)); let ⟨e, e1, e2, e3⟩ := spend_each hr q p
    ⟨w.1, w.2, key_up u e3 l.1 (one (es' e1) w.1 (e2.trans w.2.symm)).2⟩
  have ve : vE (x.ins.map (F ·.id)) = x.vin := by
    refine Eq.trans ?_ g.2.2.1; unfold vE; rw [show x.ins.map (F ·.id) = (r.1.map (·.id)).map F by rw [m1, map_map]; rfl, map_map, map_map]
    exact congrArg sum (map_congr_left fun e p => have w := hF _ (i (show _ ∈ map _ _ from m1 ▸ mem_map_of_mem (f := fun e : Ent Nat => e.id) p)); (one (es' p) w.1 w.2.symm).1.symm)
  have br (b : (x.tx c y m v 0).eff.bare = true) : (mu, x.exp) ∉ s.seen := fun w => by
    have c2 := cx (by simp [Eff.bare, Tx.eff, Sec.tx] at b; exact b.1); obtain ⟨w, w1, w2⟩ := k3 _ w
    obtain ⟨y', y1, y2⟩ := mem_flatMap.1 w1; have := run_whole (c := c.lim B) on h y' y1 w y2; simp only [whole, Bool.and_eq_true] at this
    obtain ⟨_, d⟩ := Option.isSome_iff_exists.1 this.1.2; cases d' : x.ctx c y m
    · have := congrArg Eff.ctx (mu_inj N w2 hl); simp only [Tx.eff, Sec.tx, d, d', Option.getD_some, Option.getD_none] at this; exact nz _ (this ▸ d)
    exact c2 w w1 (mu_binds (c := c.lim B) N w2 hl (d.trans (by simp [Sec.tx, d])) ((sec_lim k).2.1.trans (d'.trans (by simp [Sec.tx, d']))))
  have tb : v.toNat + f ≤ s.B + (-v).toNat := by omega
  simp only [Lane.apply, ef, hm]; simp only [Sec.tx, hr', subOk, tb, if_true, Option.bind_some] at g br ⊢
  refine (congrArg Option.isSome (if_pos ⟨fun b => ⟨br b, (g.1 b).2.1, by have := (g.1 b).2.2; omega⟩, .inr l.2.1, ve, g.2.2.2⟩)).trans ?_; rw [← (ids_lim ki).1, Option.isSome_iff_exists]
  refine file_ok N pos (fun k _ p => ?_) fun k id _ h hU => Lane.fresh N I hl (fun b => ⟨br b, l.2.1⟩) (fun j p => i (by simpa [Tx.eff, Sec.tx] using p)) h
    (.inr (map_subset _ ((subset_append_right ..).trans (spend_spec hr').1.subset) hU))
  obtain ⟨j, w⟩ := u.id (k := k) hm (by omega); exact ⟨j, (lim_h (ki (by have := cIds_mem (P := c.P) (mu := mu) (j := 0) (l := x.outs) (k := k) (by omega); rwa [Nat.zero_add] at this))).trans w⟩
/-- the form, with zero memos, passes at any height below 2^32, with the same cap, if it passes at height 0 -/
theorem dec_at {H v0} {z : List (Sec Bytes)} {y} (l : y < 2 ^ 32) (m : ∀ x ∈ z, x.memo = 0) : let w (y) : Wire Bytes := ⟨[], z, y, 0, [], 0, 0⟩
    (z = [] ∨ ∃ b ∈ decB H (fun _ => 1) (wireM.enc (w 0, [])), b.free = z) → decB H (fun _ => 1) (wireM.enc (w y, [])) = some (w y) ∧ capB v0 (w y) 0 (wireM.enc (w y, [])).length = capB v0 (w 0) 0 (wireM.enc (w 0, [])).length := by
  intro w h; have nl {α k} {c : Codec α} : (Codec.list k c).ok [] := Codec.list_ok.2 ⟨Nat.pow_pos (by decide), nofun⟩
  have z0 : (z.map (·.memo)).filter (· != 0) = [] := filter_eq_nil_iff.2 (forall_mem_map.2 fun x u => by simp [m x u])
  refine ⟨?_, by simp only [w, capB, wireM, wireC, Codec.prod, Codec.dep, Codec.map, length_append, Codec.size_le]⟩
  have ok (k : (Codec.list 4 secC).ok z) : wireM.parse (wireM.enc (w y, [])) = some (w y, []) := wireM.parse_enc ⟨⟨⟨nl, k, Codec.le_ok.2 l, Codec.le_ok.2 (Nat.pow_pos (by decide)), nl, Codec.le_ok.2 (Nat.pow_pos (by decide)), Codec.le_ok.2 (Nat.pow_pos (by decide))⟩, rfl⟩, nl⟩
  rcases h with rfl | ⟨b, h, rfl⟩; rw [decB, ok nl]; rfl
  obtain ⟨⟨_, _⟩, h', rfl⟩ := Option.map_eq_some_iff.1 h; obtain ⟨p, h⟩ := Option.filter_eq_some_iff.1 h'; rw [decB, ok (wireM.enc_parse p).1.1.1.2.1]
  simp only [flatMap_append, all_append, Bool.and_eq_true] at h; simp only [w, Option.filter, filterMap_nil, nil_append, append_nil, z0, h.1.1.1.1.2, h.2.2]; rfl
theorem enc_ht (y) : wireM.enc (⟨[], [], y, 0, [], 0, 0⟩, []) = wireM.enc (⟨[], [], Codec.ofLE (Codec.toLE 4 y), 0, [], 0, 0⟩, []) := by
  have := Codec.toLE_ofLE (Codec.toLE 4 y); rw [Codec.length_toLE] at this; simp only [wireM, wireC, Codec.prod, Codec.dep, Codec.map, Codec.le, this]
theorem sec_congr {x z : Sec Bytes} (e : x.vin = z.vin ∧ x.exp = z.exp ∧ x.memo = z.memo ∧ x.ins.map (·.id) = z.ins.map (·.id) ∧ x.outs = z.outs) (y m v) :
    cSec c ((y, false, x), m, v) = cSec c ((y, false, z), m, v) ∧ (x.tx c y m v 0).eff = (z.tx c y m v 0).eff := by
  simp only [cSec, cItem, item, Item.eff, Item.outs, Sec.tx, Tx.eff, Sec.ctx, e, Bool.false_eq_true, if_false, and_self]
theorem look {α β} [BEq α] [LawfulBEq α] {k : α} {v : β} : ∀ {l : List (α × β)}, l.lookup k = some v → (k, v) ∈ l
  | (a, b) :: l, h => by rw [lookup_cons] at h; split at h; cases h; rw [eq_of_beq ‹(k == a) = true›]; exact .head _; exact .tail _ (look h)
theorem plain (on : c.off = 0) (N : NoCol (c.lim B).P) {H} (e : c.P.h = hB H fun _ => true)
    (n : c.P.num = id) {ch s m} {f : Nat} (h : (laneBuilt o (c.lim B)).Run ch s) (tn : f ≤ pooled ch) : (Lane.apply c.P s (nil.tx c s.ht m 0 f)).isSome := by
  obtain ⟨-, ⟨pb, -⟩, -⟩ := laneBuilt_paid (c := c.lim B) on N h (suffix_refl _)
  have := plain_run (c := c) (s := s) (y := s.ht) (hs := [⟨m, m, 0, 0, f⟩]) (by simp; omega) (forall_mem_singleton.2 (by
    have : ((nil (E := Bytes)).ctx c s.ht m).getD 0 < 2 ^ 256 := by rw [Sec.ctx, e, hB]; split; exact W4.toNat_lt _; decide
    simp only [hMu, muOf, Tx.eff, Sec.tx, e, n, hB, hAll, nil, map_nil, all_nil, all_cons, W4.toNat_lt, Option.bind_some, Bool.and_self, if_true, id, decide_true] at this ⊢
    simp only [this, Int.neg_zero, Int.toNat_zero, show 0 < 2 ^ 256 by decide, W4.toNat_lt, Option.bind_some, Bool.and_self, if_true, decide_true, Option.isSome_some]))
  obtain ⟨_, a, -⟩ := Option.bind_eq_some_iff.1 this; exact Option.isSome_of_eq_some a
end LedgerRules.ChainCircuits.TransparentLane
