import Proofs.DressedLots
import HostPrograms.WalletHost
/-! A block of hosts and stripped guests is taken; so is the empty block. -/
set_option linter.deprecated false
namespace PrimeDesign
variable {α β : Type} {c : Cfg} {Hi : Hist} {E : Env} {C : Ev → Prop} {K : HHost Hi} {v : View Hi} {us : List Lot}
theorem stamp_tot (hc : c.Ok) {bd Pos} (L : HLaws c K E C v.arch v.st bd Pos) {u : Lot} (k : Lf c E C v u) (h0 : u.on ≠ []) {Z x Y} (nz : (Z.map (·.1)).Nodup)
    (h1 : St c E C Z x u) (hY : Ok E C (wdn c u.e u.on) Y) {acc : W → W → Str → Bool} (ha : acc u.a Y u.pf) :
    Tot E C (stamp c Hi acc v.st v.ch.len (x.1 :: (Z.filter (·.1 ∈ x.2.guests)).map (·.2.body)) x.2) (·.2.2.length = (u.on.flatMap (·.words)).length)
      (u.l.length * (2 ^ 19 + 8) + 0) := by
  obtain ⟨b, n, guests, e, sb, pm, on, hn⟩ := h1
  obtain ⟨_, a3, a4, p6⟩ := k.a.resolve_left h0
  rw [e]; dsimp only
  rw [List.filter_congr fun _ _ => decide_eq_decide.mpr pm.mem_iff, sub_filter sb nz, on]
  rw [← (sorted_perm _).length_eq] at p6
  have st : Ok E C (stamp c Hi acc v.st v.ch.len u.on ⟨u.a, n, guests, u.pf⟩) ((u.a, Y), n, sorted (u.on.flatMap (·.words))) := by
    obtain ⟨w, k1, k2⟩ := ok_bind.mp hY
    simp only [stamp, ok_bind, ok_get, ok_need, ok_pure]
    exact ⟨_, L.uniq _ _ a3, _, hn, w, k1, Y, k2, (), ⟨a4, p6, k.b.1, k.b.2.1, rfl, ha⟩, rfl⟩
  have := hc.2.2.1; have := on_le u; have := List.length_pos_iff.mpr h0
  refine (st.tot (Cost.get.bind fun z _ => (name_cost hc).bind (m := u.on.length * (2 ^ 18 + 4) + 2 + (0 + 0)) fun _ _ => ?_)).mono
    (fun _ _ h => h ▸ (sorted_perm _).length_eq) (by omega)
  rw [← bind_assoc]; exact (c_wdn hc fun b hb => (k.pk b hb).1).bind (m := 0 + 0) fun _ _ => Cost.need.bind fun _ _ => .pure
theorem blk_tot (hc : c.Ok) {bd Pos} (L : HLaws c K E C v.arch v.st bd Pos) (hl : v.arch.length = v.ch.len) (hp : Ok E C (pile c v us) ())
    {is txs} (g : Gl c E C us is txs) {acc : W → W → Str → Bool} (ha : ∀ u ∈ us, ∃ Y, Ok E C (wdn c u.e u.on) Y ∧ acc u.a Y u.pf) :
    Tot E C (block c Hi acc v (Wire.enc txs)) (fun w => (w.ch.all.drop v.ch.all.length).map (·.2) = us.flatMap (·.l.map (·.body))) (7 * 2 ^ 30 + unit c v.arch) := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := pile_lf hp
  simp only [pile, ok_bind, ok_need] at hp
  obtain ⟨_, _, _, ⟨_, a5, a6, a7⟩, _, _, _, c1, _, c2, _, c3, s⟩ := hp
  have s4 : (txs.flatMap Wire.encTx).length ≤ 1999000 := Nat.le_trans g.sz s
  have bd : txs.map (·.body) = (us.flatMap (·.l)).map (·.body) := by rw [g.bd, List.map_flatMap]
  have all : ∀ {P : Body → Prop}, (∀ t ∈ us.flatMap (·.l), P t.body) → ∀ t ∈ txs, P t.body := fun h t ht => by
    have := List.mem_map_of_mem (f := Tx.body) ht
    rw [show List.map Tx.body _ = _ from bd] at this
    obtain ⟨x, hx, k⟩ := List.mem_map.mp this; exact k ▸ h x hx
  have l3 := congrArg List.length bd
  rw [List.length_map, List.length_map] at l3
  have e3 : (txs.filter (·.body.eff.on)).flatMap (·.body.words) = us.flatMap (·.on.flatMap (·.words)) := by
    rw [← List.flatMap_assoc, ← ons_eq, ← bd, List.filter_map, List.flatMap_map]; rfl
  have nd := nd_of g.ok (bd ▸ p5)
  have sb := List.filter_sublist (l := us) (p := (·.on ≠ []))
  have l4 := sb.length_le
  have l5 := sub_sum (sb.map fun u => u.l.length * (2 ^ 19 + 8) + 0)
  rw [lots_sum _ _ us] at l5
  have st := Tot.all2 (g.st.impm fun x _ u hu h => let ⟨_, h1, h2⟩ := ha u (sb.subset hu)
    stamp_tot hc L (p1 u (sb.subset hu)) (of_decide_eq_true (List.mem_filter.mp hu).2) (nd.sublist (bare_sub g.ok.len)) h h1 h2)
  unfold block
  refine Tot.get_ (Wire.parse_enc (by omega) fun t ht => ?_) (((ok_mapM.mpr g.ok).tot (c_oks (all (P := fun b => b.eff.rks.length + b.eff.ins.length ≤ 21000)
    fun t ht => let ⟨u, hu, ht⟩ := List.mem_flatMap.mp ht; ((p1 u hu).ok t ht).2))).then fun _ _ k => ?_)
  · obtain ⟨_, _, h, _⟩ := g.ok.left t ht
    exact fits h (all (P := fun b => b.eff.on ∨ b.chg = 0) (fun u hu => (c3 u hu).1) t ht) (by have := Wire.mem_len (f := Wire.encTx) ht; omega)
  subst k
  dsimp only
  rw [e3]
  refine Tot.need_ ⟨Nat.le_trans (Wire.list_le s4) (Nat.le_trans (by decide) (cap_ok hc).1), len_lt hc a5, nd, g.pm, a6,
    fun b hb h w hw => c1 w (List.mem_flatMap.mpr ⟨b, List.mem_filter.mpr ⟨hb, decide_eq_true h⟩, hw⟩), ?_, a5,
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_trans (Nat.le_of_eq g.st.len) l4) 2)) a7,
    all (P := fun b => b.eff.exp = 0 ∨ _ ≤ b.eff.exp) fun u hu => (c3 u hu).2⟩ (st.then fun r _ hr => ?_)
  · have := congrArg (List.flatMap fun b : Body => b.eff.ins.map (·.id)) bd
    rw [List.flatMap_map, List.flatMap_map] at this
    rw [List.flatMap_append, List.flatMap_map, this]; rwa [List.map_append, List.map_flatMap, List.map_flatMap] at c2
  have l6 := sub_sum (sb.map fun u => (u.on.flatMap (·.words)).length)
  rw [← All2.map_eq.mp hr.flip, ← List.length_flatMap (l := us)] at l6
  exact (hl ▸ L.tick _ (by rw [List.length_map, ← hr.len]; omega) (by rw [List.flatMap_map, List.length_flatMap]; omega) (hl ▸ a5)).then
    fun _ _ _ => .pure (by rw [List.drop_left, List.map_map]; exact g.bd)
theorem q_need {p : Prop} {i : Decidable p} : Quiet E (@need p i) := .need
theorem q_pile : Quiet E (pile c v us) := by
  unfold pile; dsimp only
  refine Quiet.bind (Quiet.mapM q_ok) fun _ => q_need.bind fun _ => (Quiet.mapM fun _ => q_need.bind fun _ => q_need).bind fun _ =>
    q_need.bind fun _ => q_need.bind fun _ => q_need.bind fun _ => q_need
theorem log_left {p : Pg α} {f : α → Pg β} : p.log E ⊆ (p >>= f).log E := by
  show _ ⊆ (p.bind f).log E; rw [log_bind]; exact List.subset_append_left _ _
def owe (c : Cfg) (u : Lot) : Pg (W × W × Str) := do pure (u.a, ← wdn c u.e u.on, u.pf)
theorem pack_ok (hm : Comm) (hc : c.Ok) {L : List Ev} (hl : v.arch.length = v.ch.len)
    (H : ∀ X, Fine E (CL X) → L ⊆ X → ∃ bd Pos, HLaws c K E (CL X) v.arch v.st bd Pos) :
    ∀ us, Then E L (pile c v us) (packed c (host c K ser) v us) (2 * budget c v) := fun us hp => by
  have u : budget c v = 128 * unit c v.arch ∧ 2 ^ 28 ≤ unit c v.arch := by
    rw [budget, unit, hl]
    exact ⟨by rw [← Nat.mul_assoc, Nat.mul_comm 128, show 128 = 2 ^ 7 from rfl, ← Nat.pow_add],
      Nat.le_trans (by decide : _ ≤ 2 ^ 12 * 2 ^ 16) (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)) (Nat.le_add_left _ _))⟩
  have q : packed c (host c K ser) v us = us.mapM (owe c) >>= fun ys => cap (pack0 c v us) (budget c v / 2) >>= fun s =>
      block c Hi (fun a Y q => (a, Y, q) ∈ ys) v s >>= fun w => need ((w.ch.all.drop v.ch.all.length).map (·.2) = us.flatMap (·.l.map (·.body))) := by
    unfold packed owe wdn; simp only [bind_assoc]; rfl
  obtain ⟨c1, c2, c3, c4⟩ := cap_spec (E := E) (pack0 c v us) (budget c v / 2)
  have s1 := lots_sum (2 ^ 18 + 4) 2 us
  constructor
  · obtain ⟨p1, p2, p3, _⟩ := pile_lf (ok_true.mpr hp)
    rw [q]
    refine Cost.le ((Cost.mapS (n := fun u => u.l.length * (2 ^ 18 + 4) + 2) fun u hu => ((c_wdn hc fun b hb => ((p1 u hu).pk b hb).1).bind fun _ _ => .pure).le
      (by have := on_le u; omega)).bind fun _ _ => c2.bind fun s hs => Cost.bind (n := budget c v / 2) ?_ fun _ _ => .need)
    obtain ⟨k, k0⟩ := c3 s hs
    obtain ⟨_, k1, k⟩ := run_some k
    obtain ⟨_, k2, k⟩ := run_some k
    cases k
    refine (pre_block _ _ _).1.le (Nat.le_trans ?_ k0)
    unfold pack0; rw [log_ok k1]; dsimp only; rw [log_ok k2]; simp only [List.length_append]; omega
  refine Classical.or_iff_not_imp_right.mpr fun np => ?_
  have G := fine_of hm np
  have sb := List.subset_append_right (L ++ (pile c v us).log E) ((packed c (host c K ser) v us).log E)
  obtain ⟨bd, Pos, La⟩ := H _ G fun _ h => List.mem_append_left _ (List.mem_append_left _ h)
  have hp := ok_of hp q_pile fun _ h => List.mem_append_left ((packed c (host c K ser) v us).log E) (List.mem_append_right L h)
  generalize L ++ _ ++ _ = X at *
  rw [q] at sb ⊢
  obtain ⟨p1, p2, p3, _⟩ := pile_lf hp
  obtain ⟨ys, hY, _, hy⟩ := Tot.all2 (f := owe c) (R := fun u y => ∃ Y, Ok E (CL X) (wdn c u.e u.on) Y ∧ y = (u.a, Y, u.pf)) (all2_self fun u hu =>
    (wdn_tot G.toGood hc (fun b hb => ((p1 u hu).pk b hb).1) ((p1 u hu).a.elim (fun h => h ▸ Nat.zero_le _) fun h => Nat.le_trans (words_ge _) (Nat.le_of_lt h.2.2.2))
      (p1 u hu).nd).bind (m := 0) fun Y h _ => .pure ⟨Y, h, rfl⟩) fun x hx => sb (log_left (List.mem_of_mem_take hx))
  rw [log_ok hY.1] at sb; rw [run_ok hY.1]
  have sb := (List.append_subset.mp sb).2
  have s2 := lots_sum (3 * 2 ^ 17) 2 us
  have k : Tot E (CL X) (pack0 c v us) (fun s => Tot E (CL X) (block c Hi (fun a Y q => (a, Y, q) ∈ ys) v s)
      (fun w => (w.ch.all.drop v.ch.all.length).map (·.2) = us.flatMap (·.l.map (·.body))) (7 * 2 ^ 30 + unit c v.arch)) (budget c v / 2) :=
    (Tot.all2 (all2_self fun u hu => dress_tot hc (p1 u hu))).then fun _ _ h => let ⟨_, g⟩ := Gl.all h
      (blk_tot hc La hl hp g fun u hu => let ⟨_, _, ⟨Y, h, _⟩, _⟩ := hy.left u hu; ⟨Y, h, rfl⟩).then fun _ _ _ =>
        .pure (blk_tot hc La hl hp g fun u hu => let ⟨_, m, ⟨Y, h, e⟩, _⟩ := hy.left u hu; ⟨Y, h, decide_eq_true (e ▸ m)⟩)
  obtain ⟨s, h3, h4, h5⟩ := k fun x hx => sb (log_left (c1 x hx))
  rw [log_ok (c4 h4 s h3.1)] at sb; rw [run_ok (c4 h4 s h3.1)]
  obtain ⟨u, h6, _, h7⟩ := h5 fun x hx => sb (List.mem_append_right _ (log_left (List.mem_of_mem_take hx)))
  rw [run_ok h6.1]; exact ok_true.mp (ok_need.mpr h7)
theorem empty_ok (hc : c.Ok) {B} (A : Accepted c Hi E C v B) (idle : ∀ s t, c.ep t ≤ c.emax → ((Hi.tick s t []).run E).isSome) (h1 : c.ep v.ch.len ≤ c.emax) :
    ((block c Hi (fun _ _ _ => false) v [0]).run E).isSome := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (idle v.st _ h1)
  have := three hc
  refine Option.isSome_iff_exists.mpr (Exists.imp (fun _ => ok_true.mp) ?_)
  simp only [block, ok_bind, ok_get, ok_need, ok_pure, ok_mapM]
  exact ⟨_, [], rfl, [], .nil, (), ⟨Nat.le_trans (by decide) (cap_ok hc).1, len_lt hc h1, .nil, .nil, .nil, fun _ _ _ _ _ => nofun, by simpa using A.ids, h1, by show 2 * _ ≤ _; omega, nofun⟩,
    [], .nil, s, ok_true.mpr hs, rfl⟩
end PrimeDesign
