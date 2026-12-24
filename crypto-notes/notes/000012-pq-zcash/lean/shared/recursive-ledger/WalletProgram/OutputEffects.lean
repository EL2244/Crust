import WalletProgram.MoveInduction
/-! What outputs do to requests, the vault and debts that are no payments. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {U : Univ P} {E : Env N} {w v z : World P} {i : Nat}
variable (E) in
def Rec.seen0 (r : Rec P) : Prop := ∀ s ∈ r.scr, ∃ p ∈ r.who, ∃ sd ∈ E.seeds[p]?, ∃ co pg y, P.dev sd r.q co = some (pg, y) ∧ N.read pg = some s
theorem devB_dev {p q co y} (h : devB E w p q co = some y) : ∃ sd ∈ E.seeds[p]?, ∃ pg, P.dev sd q co = some (pg, y.2) ∧ N.read pg = some y.1 := by
  simp only [devB, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h; obtain ⟨sd, a, -, x, b, s, c, rfl⟩ := h; exact ⟨sd, a, x.1, b, c⟩
def ArmR (w : World P) (a b : List (Arm N)) : Prop := ∀ y ∈ b, y.owe ≠ none → w.pay y.id = none → ∃ x ∈ a, x.id = y.id ∧ x.owe ≠ none ∧ (y.t0 = x.t0 ∨ y.t0 = w.best.length)
theorem ArmR.refl {a} : ArmR w a a := fun y m o _ => ⟨y, m, rfl, o, .inl rfl⟩
theorem ArmR.trans {a b c} (x : ArmR w a b) (y : ArmR w b c) : ArmR w a c := fun s m o p => let ⟨t, m', e, o', u⟩ := y s m o p; let ⟨r, m, e', o, u'⟩ := x t m' o' (e ▸ p); ⟨r, m, e'.trans e, o, by omega⟩
theorem ArmR.map {a f} (h : ∀ x, (f x).id = x.id ∧ ((f x).owe ≠ none → w.pay x.id = none → x.owe ≠ none ∧ ((f x).t0 = x.t0 ∨ (f x).t0 = w.best.length))) : ArmR w a (a.map f) := fun y m o p => by
  obtain ⟨x, n, rfl⟩ := mem_map.1 m; exact ⟨x, n, (h x).1.symm, (h x).2 o ((h x).1 ▸ p)⟩
variable (E) in
structure Emq (i : Nat) (w v : World P) (h : Host P) (os : List (Out N P.Get P.Req P.Job)) : Prop where
  recs : ∃ l, v.recs = w.recs ++ l ∧ (∀ r ∈ l, (r.h = i ∧ r.lie = false ∧ r.back = false ∧ r.ans = none ∧ r.who = h.who E r.m) ∧ r.seen0 E ∧ .ask r.m r.id r.q ∈ os) ∧ ∀ m id q, .ask m id q ∈ os → ∃ r ∈ l, r.m = m ∧ r.id = id ∧ r.q = q
  vault : ∀ x, x ∈ v.vault ↔ x ∈ w.vault ∨ ∃ r, .keep r ∈ os ∧ x = ((h.own, h.grp.getD 0), r)
  arms : ∀ g ∈ v.hosts[i]?, ArmR w h.armed g.armed
theorem ite_or {c : Prop} [Decidable c] {a b : Nat} : (if c then a else b) = b ∨ (if c then a else b) = a := by split <;> simp
theorem rg {g ok} : (w.ring g ok).recs = w.recs ∧ (w.ring g ok).vault = w.vault ∧ (w.ring g ok).hosts = w.hosts := by cases ok <;> exact ⟨rfl, rfl, rfl⟩
theorem ask_em {co h c m id q} (a : w.hosts[i]? = some h) : Emq E i w (onAsk E w i h c co m id q) h [.ask m id q] := by
  unfold onAsk; extract_lets who s arm x keyS ac new key w1 w2 w3 w4 w5 w6 owe w7
  have e6 : w6.recs = w.recs ∧ w6.vault = w.vault ∧ w6.hosts[i]? = some (h.arms fun r => if r.id == id then { r with ms := m :: r.ms } else r) := by
    simp only [w6, w5, w4, w3, rg]; exact ⟨rg.1, rg.2.1, at_self (by rw [show w1.hosts = w.hosts from rg.2.2]; exact a)⟩
  have r6 : ArmR w h.armed (h.arms fun r => if r.id == id then { r with ms := m :: r.ms } else r).armed := .map fun x => by split <;> exact ⟨rfl, fun o _ => ⟨o, .inl rfl⟩⟩
  have e7 : w7.recs = w.recs ∧ w7.vault = w.vault ∧ ∀ g ∈ w7.hosts[i]?, ArmR w h.armed g.armed := by
    have ea : ∀ y ∈ ac, w.acts[id]? = some y := fun y e => by
      simp only [ac, Option.mem_def, Option.ite_none_left_eq_some, Option.bind_eq_some_iff] at e; obtain ⟨-, -, -, e⟩ := e; exact e
    clear_value w6 ac owe key new; unfold w7; split; rotate_left; exact ⟨e6.1, e6.2.1, fun g u => by cases e6.2.2.symm.trans u; exact r6⟩
    have : w.pay id ≠ none := by simp [World.pay, ea _ rfl]
    rw [ring_def]; refine ⟨e6.1, e6.2.1, fun g u => ?_⟩; cases (at_self (w := { w6 with alarm := _ }) e6.2.2).symm.trans u
    exact r6.trans (.map fun x => by split; exact ⟨rfl, fun _ p => absurd (beq_iff_eq.1 ‹_› ▸ p) this⟩; exact ⟨rfl, fun o _ => ⟨o, .inl rfl⟩⟩)
  refine ⟨⟨_, by rw [← e7.1], fun r u => ?_, fun _ _ _ u => by cases mem_singleton.1 u; exact ⟨_, mem_cons_self, rfl, rfl, rfl⟩⟩, by simp [e7.2.1], e7.2.2⟩
  cases mem_singleton.1 u; refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun t u => ?_, mem_cons_self⟩
  obtain ⟨y, u1, rfl⟩ := Option.map_eq_some_iff.1 u; obtain ⟨p, b, u2⟩ := Option.bind_eq_some_iff.1 u1; obtain ⟨sd, c, pg, d⟩ := devB_dev u2; exact ⟨p, b, sd, c, _, pg, _, d⟩
theorem emit_em {co o h} (a : w.hosts[i]? = some h) : Emq E i w (emit E i co w o) h [o] := by
  have dull {v : World P} (x : v.recs = w.recs) (y : v.vault = w.vault) (z : ∀ g ∈ v.hosts[i]?, ArmR w h.armed g.armed) (n : (∀ m id q, .ask m id q ≠ o) ∧ ∀ r, .keep r ≠ o) : Emq E i w v h [o] :=
    ⟨⟨[], by simp [x], nofun, fun _ _ _ m => absurd (mem_singleton.1 m) (n.1 _ _ _)⟩, by simp [y, n.2], z⟩
  have sm : ∀ g ∈ w.hosts[i]?, ArmR w h.armed g.armed := fun g u => by cases a.symm.trans u; exact .refl
  unfold emit; rw [a]; cases o <;> dsimp only
  case ask => exact ask_em a
  case keep => unfold World.ring; split <;> exact ⟨⟨[], (append_nil _).symm, (fun _ m => nomatch m), fun _ _ _ m => nomatch mem_singleton.1 m⟩, fun x => by simp [World.ring, or_comm], sm⟩
  case send =>
    unfold onSend; simp only [ring_def]; refine dull rfl rfl (fun g u => ?_) ⟨nofun, nofun⟩; cases (at_self (by exact a)).symm.trans u
    exact .map fun x => by split; exact ⟨rfl, fun o _ => ⟨o, .inl rfl⟩⟩; exact ⟨rfl, fun o _ => ⟨o, ite_or⟩⟩
  case «show» => unfold onShow; simp only [ring_def]; exact dull rfl rfl (fun g u => by cases (at_self (by exact a)).symm.trans u; exact .refl) ⟨nofun, nofun⟩
  case get => exact dull rfl rfl (fun g u => by cases (at_self a).symm.trans u; split <;> exact .refl) ⟨nofun, nofun⟩
  all_goals (try simp only [ring_def]); exact dull rfl rfl sm ⟨nofun, nofun⟩
theorem who_eq {h g : Host P} (a : g.own = h.own) (b : g.grp = h.grp) : g.who E = h.who E := by unfold Host.who Host.g; rw [a, b]
theorem emits_emq {co} : ∀ (os : List _) {w : World P} {h}, w.hosts[i]? = some h → Emq E i w (os.foldl (emit E i co) w) h os
  | [], _, h, a => ⟨⟨[], by simp, nofun, nofun⟩, by simp, fun g u => by cases a.symm.trans u; exact .refl⟩
  | o :: os, w, h, a => by
    obtain ⟨g, x⟩ := emit_outs (E := E) (co := co) (o := o) a; obtain ⟨_, p, q⟩ := x.kp.get a; cases x.new.symm.trans p; simp only [Host.lv, Prod.mk.injEq] at q
    obtain ⟨⟨l, a1, a2, a3⟩, b, c⟩ := emit_em (E := E) (co := co) (o := o) a; obtain ⟨⟨l', c1, c2, c3⟩, d, e⟩ := emits_emq (co := co) os x.new; have s := (emit_fm (E := E) i co w o).same
    refine ⟨⟨l ++ l', by simp [c1, a1], fun r m => (mem_append.1 m).elim (fun m => (a2 r m).imp_right (.imp_right fun u => mem_cons.2 (.inl (mem_singleton.1 u)))) fun m => who_eq (E := E) q.1.1 q.1.2.1 ▸ (c2 r m).imp_right (.imp_right (mem_cons_of_mem _)),
      fun m id r u => (mem_cons.1 u).elim (fun u => let ⟨t, y, z⟩ := a3 m id r (mem_singleton.2 u); ⟨t, mem_append_left _ y, z⟩) fun u => let ⟨t, y, z⟩ := c3 m id r u; ⟨t, mem_append_right _ y, z⟩⟩,
      fun y => by simp only [foldl, d, b, q.1, mem_cons, not_mem_nil, or_false, or_and_right, exists_or, or_assoc], fun f u => (c g x.new).trans ?_⟩
    have := e f u; unfold ArmR World.pay at this ⊢; rwa [s.2.2.1, s.2.2.2] at this
theorem close_em {co h old tok os} (l : i < w.hosts.length) : Emq E i w (close E w i co h old tok os) h os := by
  unfold close; simp only [ring_def]; generalize hg : Option.elim _ _ _ = g0; generalize hw : World.mk _ _ _ (w.hosts.set i g0) _ _ _ _ _ _ _ _ _ _ = w0
  have a : w0.hosts[i]? = some g0 := by rw [← hw]; simp [l]
  have e : g0.own = h.own ∧ g0.grp = h.grp ∧ ArmR w h.armed g0.armed := by
    rw [← hg]; unfold Option.elim; repeat' split
    all_goals first | exact ⟨rfl, rfl, .refl⟩ | exact ⟨rfl, rfl, .map fun _ => ⟨rfl, fun o => absurd rfl o⟩⟩
  obtain ⟨x, y, z⟩ := emits_emq (E := E) (co := co) os a; subst hw; exact ⟨who_eq (E := E) e.1 e.2.1 ▸ x, e.1 ▸ e.2.1 ▸ y, fun g u => e.2.2.trans (z g u)⟩
theorem feed_em {co x h} (a : w.hosts[i]? = some h) : ∃ b, Emq E i w (feed E i co w x) { h with armed := b } (P.step h.st w.now co x).2 ∧
    (ArmR w h.armed b ∨ ∃ id t ag hd c, x = .act id t ag hd ∧ ArmR w h.armed c ∧ b = ⟨id, none, ag, co, debt E w (slp w h) id t ag, w.best.length, 0, []⟩ :: c) := by
  rw [feed_def a]; dsimp only
  have f : ((slp w h).own = h.own ∧ (slp w h).grp = h.grp ∧ (slp w h).st = h.st) ∧ ArmR w h.armed (slp w h).armed := by unfold slp; split; exact ⟨⟨rfl, rfl, rfl⟩, nofun⟩; exact ⟨⟨rfl, rfl, rfl⟩, .refl⟩
  generalize slp w h = g1 at f ⊢; generalize h2 : book E w co g1 x = g2
  have fl {p} : ArmR w h.armed (g1.armed.filter p) := fun y m => f.2 y (mem_filter.1 m).1
  have e : (g2.own, g2.grp, g2.st) = (g1.own, g1.grp, g1.st) := by rw [← h2]; unfold book; split <;> rfl
  simp only [Prod.mk.injEq, f.1] at e; rw [e.2.2]; refine ⟨g2.armed, ?_, ?_⟩
  · obtain ⟨p, q, r⟩ := close_em (E := E) (co := co) (h := { g2 with st := (P.step h.st w.now co x).1 }) (old := P.tip h.st) (os := (P.step h.st w.now co x).2) (List.getElem?_eq_some_iff.1 a).1
    exact ⟨who_eq (E := E) (g := { g2 with st := (P.step h.st w.now co x).1 }) (h := { h with armed := g2.armed }) e.1 e.2.1 ▸ p, by simpa only [e] using q, r⟩
  · rw [← h2]; unfold book; split
    case h_2 => exact .inr ⟨_, _, _, _, _, rfl, fl, rfl⟩
    case h_3 => exact .inl fl
    case h_5 => exact .inl (f.2.trans (.map fun _ => by split; exact ⟨rfl, fun o => absurd rfl o⟩; exact ⟨rfl, fun o _ => ⟨o, .inl rfl⟩⟩))
    all_goals exact .inl f.2
/-- the device answers request k -/
theorem answer_do {k co no} : let v := answer E w k co no; (v = w ∧ ∀ r ∈ w.recs[k]?, r.who = none ∨ r.ans ≠ none) ∨ ∃ r p, w.recs[k]? = some r ∧ r.who = some p ∧ r.ans = none ∧
    let d := devB E w p r.q co; let y := d.filter fun y => !no && approves E w p r.id y.1; let use := y.any fun | (.pay .., _) | (.addr .., _) => true | _ => false
    (∃ a b, v.recs = w.recs.set k { r with scr := d.map (·.1), ans := some (y.map (·.2)), no := a, round := b }) ∧ v.means = (if use then w.means.filter (· != (p, r.id)) else w.means) ∧
    ∀ j, v.hosts[j]? = w.hosts[j]?.map fun h => if no && !r.back && j == r.h then { h.reset with on := h.on.filter (r.pay.isSome || · != r.m) } else h.arms fun a =>
        if use && a.id == r.id && (r.pay.isSome || r.lie || p == h.own) && (r.lie || r.back || j != r.h || r.pay.isNone) then { a with owe := none } else a := by
  unfold answer; split; exact .inl ⟨rfl, by simp [*]⟩
  rename_i r a; split
  · rename_i e; refine .inl ⟨rfl, fun s u => ?_⟩; cases a.symm.trans u; cases x : r.who <;> cases y : r.ans <;> simp_all
  · rename_i p e; obtain ⟨b, c⟩ := Option.filter_eq_some_iff.1 e; refine .inr ⟨r, p, a, b, by simpa using c, ?_⟩
    simp only [ring_def]; refine ⟨⟨_, _, rfl⟩, rfl, fun j => ?_⟩; simp only [getElem?_map, getElem?_zipIdx, Option.map_map, Nat.zero_add]; rfl
end LedgerRules.HushGames
