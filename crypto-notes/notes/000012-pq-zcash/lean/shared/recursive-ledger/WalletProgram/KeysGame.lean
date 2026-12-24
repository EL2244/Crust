import WalletProgram.PlugPlay
/-! Freshness as the game reads it; what each output can ring; the game KEYS. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {E : Env N} {w : World P}
theorem ring_al {g a ok} : g ∈ (w.ring a ok).alarm ↔ g ∈ w.alarm ∨ g = a ∧ ok = false := by rw [ring_def]; cases ok <;> simp [or_comm]
@[simp] theorem at_al {i f} : (w.at i f).alarm = w.alarm := rfl
theorem mine_al {c b g} (h : g ∈ (mine E w c b).alarm) : g ∈ w.alarm ∨ g = .loss ∨ g = .once ∨ g = .show := by simp only [mine, ring_al] at h; grind
variable (E w) (h : Host P) (m id : Nat) (q : P.Req)
def scr : Option (Scr N.I) := ((h.who E m).bind (devB E w · q N.gen)).map (·.1)
def keyS : Bool := match scr E w h m q with | some (.pay ..) | some (.addr ..) => false | some _ => true | none => (h.armed.find? (·.id == id)).isNone
def actOf : Option (Act N.I) := if keyS E w h m id q then none else (h.armed.find? (·.id == id)).bind fun _ => w.acts[id]?
def askC : Bool := let arm := h.armed.find? (·.id == id); m < ((h.g E).map (·.mem.length)).getD 1 && if keyS E w h m id q then h.shown.isNone else arm.all (!·.ms.contains m) && match actOf E w h m id q, scr E w h m q with
  | some (.pay y ..), some (.pay z r) => r == 0 && z.fits y && arm.all (·.tx.all (· == P.about q)) | some (.pay ..), none => arm.all (·.tx.all (· == P.about q))
  | some (.addr y _), some (.addr z ..) => y == z | some (.addr ..), none => true | _, _ => false
variable {E w h m id q}
theorem ask_eq {i c co} : let v := onAsk E w i h c co m id q; let u : Bool := actOf E w h m id q matches some (.pay ..)
    (.consent ∈ v.alarm → .consent ∈ w.alarm ∨ askC E w h m id q = false) ∧
    (.keys ∈ v.alarm → .keys ∈ w.alarm ∨ ((!(actOf E w h m id q matches some (.addr ..)) || h.who E m == some h.own) && (scr E w h m q).all fun | .addr _ _ f _ => N.cur c.length f && h.fresh w c | _ => true) = false) ∧
    (∃ r, v.recs = w.recs ++ [r] ∧ r.who = h.who E m ∧ r.q = q ∧ r.id = id ∧ r.use = u) ∧
    ∃ f, v.hosts = w.hosts.modify i f ∧ ∀ t, (f t).e.armed = t.e.armed.map fun r => if r.1 == id then (r.1, if u then some (P.about q) else r.2.1, r.2.2.1, m :: r.2.2.2) else r := by
  unfold onAsk; extract_lets who s arm x ks a new key w1 w2 w3 w4 w0 w5 owe w6 v u
  have e5 : w5.recs = w.recs ∧ w5.hosts = w.hosts.modify i (·.arms fun r => if r.id == id then { r with ms := m :: r.ms } else r) := by simp only [w5, w0, w4, w3, w2, w1, ring_def, World.at, and_self]
  have a5 : ∀ g, g = .consent ∨ g = .keys → g ∈ v.alarm → g ∈ w3.alarm := fun g t z => by
    have : g ∈ w5.alarm := by
      simp only [v, w6] at z; generalize w5 = t at z ⊢; generalize a = b at z; rcases b with _ | _ | _ | _ <;> first | exact z | (simp only [at_al, ring_al] at z; grind)
    simp only [w5, w0, w4, ring_al] at this; grind
  have fm : h.fresh w2 c = h.fresh w c := by simp only [w2, w1, ring_def]; rfl
  refine ⟨fun z => ?_, fun z => ?_, ⟨_, congrArg (· ++ _) ?_, rfl, rfl, rfl, rfl⟩, ?_⟩
  · have := a5 _ (.inl rfl) z; simp only [w3, w2, w1, ring_al, at_al, reduceCtorEq, false_and, or_false, true_and] at this; exact this
  · have := ring_al.1 (a5 _ (.inr rfl) z); rw [fm] at this; simp only [w2, w1, ring_al, at_al, reduceCtorEq, false_and, or_false, true_and] at this; exact this
  · unfold w6; generalize w5 = t at e5 ⊢; generalize a = b; rcases b with _ | _ | _ | _ <;> simp only [World.at, ring_def, e5]
  · have ua : u = (a matches some (.pay ..)) := rfl
    rw [ua]; simp only [v, w6]; generalize w5 = t at e5 ⊢; generalize a = b; clear a5 fm ua; rcases b with _ | _ | _ | _ <;> simp only [World.at, ring_def, e5, modify_modify_eq] <;> refine ⟨_, rfl, fun t => ?_⟩ <;>
      simp only [Function.comp, Host.e, Host.arms, map_map] <;> refine map_congr_left fun r _ => ?_ <;> simp only [Function.comp, Arm.e] <;> by_cases y : (r.id == id) = true <;> simp [y, x]
theorem send_eq {i c f} : let v := onSend E w i h c f; let x := N.txid (N.tx f); let p := h.armed.find? fun r => w.asked r.id x && r.tx.all (· == x)
    (∀ g ∈ v.alarm, g ∈ w.alarm ∨ g = .quiet ∨ g = .consent ∧ (p.isSome && !(w.pressed x).isEmpty) = false) ∧ v.recs = w.recs ∧
    ∃ k, v.hosts = w.hosts.modify i k ∧ ∀ t, (k t).e.armed = t.e.armed.map fun r => if p.all (·.id != r.1) then r else (r.1, if (h.armed.countP fun r => w.asked r.id x && r.tx.all (· == x)) == 1 then some x else r.2.1, r.2.2) := by
  unfold onSend; refine ⟨fun g z => by simp only [at_al, ring_al] at z; grind, by simp only [World.at, ring_def], ?_⟩
  simp only [World.at, ring_def, World.asked]; refine ⟨_, rfl, fun t => ?_⟩; simp only [Host.e, Host.arms, map_map]; exact map_congr_left fun r _ => apply_ite Arm.e ..
/-- outputs that touch no arm and no record -/
theorem emit_rest {i co o} (a : w.hosts[i]? = some h) (n : (∀ m j q, o ≠ .ask m j q) ∧ ∀ s f, o ≠ .send s f) : (emit E i co w o).recs = w.recs ∧ ∀ t ∈ (emit E i co w o).hosts[i]?, t.e.armed = h.e.armed := by
  unfold emit; rw [a]; cases o <;> first | exact absurd rfl (n.1 _ _ _) | exact absurd rfl (n.2 _ _) | skip
  all_goals simp only [onShow, World.at, ring_def, getElem?_modify_eq, a, true_and]; intro t u; cases u; first | rfl | (dsimp only; split <;> rfl)
theorem emit_ids {i co o} (a : w.hosts[i]? = some h) : ∀ t ∈ (emit E i co w o).hosts[i]?, t.e.armed.map (·.1) = h.e.armed.map (·.1) := fun t u => by
  have z {v : World P} {k : _ → _} (x : ∃ f, v.hosts = w.hosts.modify i f ∧ ∀ t, (f t).e.armed = t.e.armed.map k) (y : ∀ r, (k r).1 = r.1) (u : t ∈ v.hosts[i]?) : t.e.armed.map (·.1) = h.e.armed.map (·.1) := by
    obtain ⟨f, x, p⟩ := x; rw [x, getElem?_modify_eq, a] at u; cases u; rw [p, map_map]; exact map_congr_left fun r _ => y r
  cases o
  case ask => unfold emit at u; rw [a] at u; exact z ask_eq.2.2.2 (fun _ => by split <;> rfl) u
  case send => unfold emit at u; rw [a] at u; exact z send_eq.2.2 (fun _ => by split <;> rfl) u
  all_goals rw [(emit_rest a (by exact ⟨nofun, nofun⟩)).2 t u]
theorem Book.cold {x b} (k : Book E w h x b) (p : Pre E w h x) (r : h.shown = none → h.e.armed = []) (n : b.shown = none) : b.e.armed = [] := by
  have n : h.shown = none := ((congrArg HE.shown k.e :)).symm.trans n; rw [k.armed, r n, ite_self]; dsimp only; split <;> first | rfl | (have := p.2.2.1; simp [n] at this)
theorem emit_cold {i co o} (a : w.hosts[i]? = some h) (r : h.shown = none → h.e.armed = []) : ∀ t ∈ (emit E i co w o).hosts[i]?, t.shown = none → t.e.armed = [] := fun t u n => by
  obtain ⟨_, x, -, -, y⟩ := ((emit_ef (E := E) (co := co) a o).1.get a).1; cases u.symm.trans x
  exact map_eq_nil_iff.1 ((emit_ids a t u).trans (by rw [r (by rw [n] at y; cases o <;> first | exact y.symm | cases y)]; rfl))
theorem actOf_mem {a} (x : actOf E w h m id q = some a) : w.acts[id]? = some a ∧ h.e.armed ≠ [] := by
  simp only [actOf, Option.ite_none_left_eq_some, Option.bind_eq_some_iff] at x; obtain ⟨-, r, x, y⟩ := x; exact ⟨y, fun z => by simp [map_eq_nil_iff.1 z] at x⟩
theorem keys_ok {c : Chain N} (a : (∀ y j, actOf E w h m id q ≠ some (.addr y j)) ∨ h.who E m = some h.own) (b : ∀ x f s l, scr E w h m q = some (.addr x f s l) → N.cur c.length s = true ∧ h.fresh w c = true) :
    ¬((!(actOf E w h m id q matches some (.addr ..)) || h.who E m == some h.own) && (scr E w h m q).all fun | .addr _ _ f _ => N.cur c.length f && h.fresh w c | _ => true) = false := by
  generalize actOf .. = u at a; generalize scr .. = s at b; rw [Bool.not_eq_false, Bool.and_eq_true]; refine ⟨a.elim (fun a => ?_) (by simp [·]), ?_⟩
  · split; exact absurd rfl (a _ _); rfl
  · rcases s with _ | s; rfl; cases s <;> first | rfl | simpa using b _ _ _ _ rfl
theorem askC_key (z : h.e.armed = []) (n : h.shown = none) (lt : m < ((h.g E).map (·.mem.length)).getD 1) (k : ∀ s ∈ scr E w h m q, (∀ x r, s ≠ .pay x r) ∧ ∀ a b c d, s ≠ .addr a b c d) : askC E w h m id q = true ∧ actOf E w h m id q = none := by
  have ks : keyS E w h m id q = true := by unfold keyS; split; exact absurd rfl ((k _ ‹_›).1 _ _); exact absurd rfl ((k _ ‹_›).2 _ _ _ _); rfl; simp [map_eq_nil_iff.1 z]
  simp [askC, actOf, ks, n, lt]
theorem askC_use {t a} (t1 : h.armed.find? (·.id == id) = some t) (lt : m < ((h.g E).map (·.mem.length)).getD 1) (ms : m ∉ t.ms) (wa : w.acts[id]? = some a)
    (k : (∃ y b c d, a = .pay y b c d ∧ (∀ x ∈ t.tx, x = P.about q) ∧ ∀ s ∈ scr E w h m q, ∃ z, s = .pay z 0 ∧ z.fits y = true) ∨ ∃ y j, a = .addr y j ∧ ∀ s ∈ scr E w h m q, ∃ b c d, s = .addr y b c d) :
    askC E w h m id q = true ∧ actOf E w h m id q = some a := by
  cases o : scr E w h m q <;> rcases k with ⟨_, _, _, _, rfl, x, k⟩ | ⟨_, _, rfl, k⟩ <;> (try first | obtain ⟨_, rfl, ft⟩ := k _ o | obtain ⟨_, _, _, rfl⟩ := k _ o) <;>
    simp [askC, actOf, keyS, Option.all_eq_true, *] <;> exact x
end LedgerRules.HushGames
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Chain Cfg Net mined Ap WInv Le HE Drew CI LawL sigOk weight Book Eqv Prim Pre Play emit close scr keyS actOf)
variable {N : Net} {E : Env} {L : Link N E} {S : Read (N := N) (E := E)} {U : Univ L.prog} {G : HushGames.Env N} (Λ : Laws L S U G) {w v z : World L.prog} {V : List E.I} {h : HushGames.Host L.prog} {i : Nat}
theorem chOf_time {g} : ∀ c, (chOf L S g c).map (·.1.time) = c.map N.time | [] => rfl | _ :: c => congrArg (_ :: ·) (chOf_time c)
theorem kept_time {g k c x} (p : x ∈ (keptOf L S g k c).take 11) : x.1.time ∈ (c.take 11).map N.time := by
  have e : (keptOf L S g k c).map (·.1.time) = c.map N.time := by have := congrArg (map Hd.time) (kept_len (E := L.env g) k (chOf L S g c)); rw [map_map, map_map] at this; exact this.trans (chOf_time c)
  rw [map_take, ← e, ← map_take]; exact mem_map_of_mem p
include Λ
theorem accs_le {e : HE L.prog} (x : Le w v) (a : WInv U G w) (b : WInv U G v) : e.accs G w ⊆ e.accs G v := by
  unfold HE.accs; cases y : e.g G; exact fun _ => id
  intro k u; obtain ⟨t, u', rfl⟩ := mem_map.1 u; exact mem_map_of_mem (Option.mem_toList.2 (HushGames.key_mono Λ.A a b x.ap (e.mem y) (Option.mem_toList.1 u')))
theorem born_ok {e : HE L.prog} {g} {t : Host L g} (wi : WInv U G w) (ci : CI w) (l : Le w z) (fin : HushGames.Fin U G z) (sn : ∃ s ∈ z.snaps, s.own = e.own ∧ s.grp = e.grp ∧ s.born = e.born) (o : Own G w e g) (m : M S U G w e t V)
    {k} (u : k ∈ t.s.sig.kv) : ∀ c ∈ w.chains, Born S g k.1 c := by
  obtain ⟨s, s1, s2, s3, s4⟩ := sn; have b := fin.born s s1; have gb : g.born = s.born := by rw [o.cfg, s4]; rfl
  have ac : ∀ y ∈ S.ks k.1, ∃ a ∈ s.accs G z, a.1 = y := fun y p => by
    obtain ⟨a, p, q⟩ := mem_map.1 ((m.keys Λ wi o u).1 ▸ p); have := accs_le Λ l wi (fin.play.winv wi.wf) p; unfold HE.accs HE.g at this; rw [← s2, ← s3] at this; exact ⟨a, this, q⟩
  simp only [HushGames.bornOk, all_eq_true] at b; intro c p
  induction c with
  | nil => trivial
  | cons x c ih =>
    refine ⟨ih (ci.sfx _ p _ (suffix_cons ..)), fun lt y q => ?_⟩; obtain ⟨a, r, rfl⟩ := ac y q
    have := b a r _ (l.chains.subset p); simp only [Bool.or_eq_true, decide_eq_true_eq, all_eq_true, isEmpty_iff] at this; exact this.resolve_left (by omega)
theorem Hot.fresh (a : Hot S U G z w i h V) {k} (l : Lit w h.st.2.s k) : ∃ c ∈ w.chains, w.chain (L.prog.tip h.st) = some c ∧ HushGames.tipOf c = L.up k.2.1.tip ∧ L.prog.tip h.st = L.up k.2.1.tip ∧ h.fresh w c = true ∧ Born S h.st.1 k.1 c := by
  have m := a.j.m; obtain ⟨c, c1, c2, -⟩ := (m.key k l.1).2.1; have ce := @HushGames.chain_eq _ _ _ _ Λ.uq a.wi.ch; obtain ⟨v1, v2, -⟩ := m.view Λ a.wi l.1 c1 c2
  refine ⟨c, c1, (c2.trans (tip_kv l.1).symm) ▸ ce c1, c2, tip_kv l.1, ?_, born_ok Λ a.wi a.ci a.le a.fin a.snap a.j.own m l.1 c c1⟩
  have mx := v2.symm.trans ((m.top k l.1).2.2 l.2.1 l.2.2.2.1); obtain ⟨g1, y, g2, g3⟩ := a.got k l.1 l.2.2.2.1; obtain ⟨d, d1, d2, -, d3⟩ := g1 _ g3
  cases Λ.uq _ _ (a.wi.ch _ d1) (a.wi.ch _ c1) (d2.trans c2.symm); have d3 : k.2.2.2 ≤ y := d3 mx
  simp only [HushGames.Host.fresh, Option.mem_def.1 g2, Option.isSome_some, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true, Option.any_some, decide_eq_true_eq, Option.any_eq_true]; refine ⟨?_, ?_⟩
  · cases s : h.shown; rfl; obtain ⟨_, -, -, -, d, d1, d2, d3⟩ := m.shown _ s; rw [Option.bind_some, ← d2, ce d1]; exact decide_eq_true (Λ.X.work (a.wi.ch _ d1) (a.wi.ch _ c1) (mx ▸ d3))
  · obtain ⟨-, -, -, -, f1, f2⟩ := l; rcases clock_spec w.now h.st.2.s.ok with t | t
    · rw [t] at f1 f2; refine .inr ⟨?_, by omega⟩; obtain ⟨x, p, q⟩ := young_spec (v1 ▸ f2); have p := kept_time p
      obtain ⟨b, p, r⟩ := mem_map.1 p; exact any_eq_true.2 ⟨b, p, decide_eq_true (r ▸ q)⟩
    · obtain ⟨o, p, q⟩ := m.ok t.1; exact .inl ⟨o, p, Nat.le_trans t.2.2 (Nat.add_le_add_right q _)⟩
omit Λ in
/-- the pages of a request -/
theorem Hot.drew (a : Hot S U G z w i h V) {co m id q s} (l : Le (emit G i co w (.ask m id q)) z) (x : scr G w h m q = some s) : ∃ p y, h.e.who G m = some p ∧ Drew U G p q s y := by
  obtain ⟨y, x', rfl⟩ := Option.map_eq_some_iff.1 x; obtain ⟨p, t, x⟩ := Option.bind_eq_some_iff.1 x'; have n := a.fin.ins.le l; unfold emit at n; rw [a.at'] at n
  obtain ⟨-, -, ⟨r, e, r1, rfl, -⟩, -⟩ := HushGames.ask_eq (E := G) (w := w) (h := h) (m := m) (id := id) (q := q) (i := i) (co := co)
  exact ⟨p, _, t, (a.wi.drew (n.rq r (e ▸ mem_append_right _ mem_cons_self) p (r1.trans t)) n.gen x).1⟩
omit Λ in
/-- a card of the host belongs to its keys -/
theorem M.tie {e : HE L.prog} {g} {t : Host L g} (wi : WInv U G w) (m : M S U G w e t V) {k n d p} (u : k ∈ t.s.sig.kv) (c : (n, d) ∈ t.s.cards) (o : e.who G n = some p) : (∃ q s y, Drew U G p q s (.card d, y)) ∧ n < (L.env g).n ∧
    ((∃ R, (L.fn g).fit R d = true ∧ k.1 = (L.fn g).keysR R) ∨ ∃ l, (L.fn g).keys1 l = some k.1 ∧ d ∈ l ∧ ∀ e ∈ l, (L.fn g).cdAcct e = (L.fn g).cdAcct d → e = d) := by
  have en := m.inv.sig.en; obtain ⟨lt, x⟩ := en.crd _ c; obtain ⟨q, s, y, x⟩ := x p o; refine ⟨⟨q, s, y, (wi.ap x).1⟩, lt, ?_⟩; by_cases n1 : (L.env g).n = 1
  · obtain ⟨l, a, b, f⟩ := (m.cd.one n1).2 k u; have b := b (mem_map_of_mem c); exact .inr ⟨l, a, b, fun e r => HushGames.nodup_inj f e r d b⟩
  · obtain ⟨r, a, b, -⟩ := en.keys n1 _ (Option.mem_map_of_mem _ u); obtain ⟨_, a', f⟩ := en.fit n1 _ c; cases a'.symm.trans (en.ros r a); exact .inl ⟨r, f, b⟩
omit Λ in
theorem Own.me {e : HE L.prog} {g} (o : Own G w e g) : e.who G g.me = some e.own ∧ (L.env g).n = ((e.g G).map (·.mem.length)).getD 1 := by
  rw [o.cfg]; unfold HE.cfg HE.who; cases x : e.g G; exact ⟨rfl, rfl⟩; refine ⟨?_, rfl⟩
  obtain ⟨y, a, b⟩ := o.own.2 (by obtain ⟨_, y, -⟩ := Option.bind_eq_some_iff.1 x; simp [y])
  have b : some e.own ∈ y.mem := by simpa [HushGames.Grp.hon] using b
  cases x.symm.trans a
  simp [getElem?_eq_getElem (idxOf_lt_length_of_mem b)]
theorem Hot.blt (a : Hot S U G z w i h V) {k p} (u : k ∈ h.st.2.s.sig.kv) (m : p ∈ h.st.2.s.sig.pl) : Blt S U w k.1 p ∧ ∃ y b c d, w.acts[L.unaid p.2.1]? = some (.pay y b c d) := by
  obtain ⟨q, t, rfl⟩ := mem_map.1 m; have b := ((a.j.m.inv.pend q t).2 k u).1; refine ⟨b, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, x, -, -, y, -⟩ := b; rw [y, Λ.C.aid ((a.fin.ins.le a.le).act _ _ x)]; exact ⟨_, _, _, _, x⟩
theorem Hot.shw (a : Hot S U G z w i h V) {co co' id k s j y d x t} (l : Le (emit G i co w (.ask h.st.1.me id (h.st.1.grp, .shw d x))) z) (u : k ∈ h.st.2.s.sig.kv) (p : L.choice k.1 s j = some y)
    (q : E.addr k.1 k.2.1.chain.length k.2.1.tip y co' = some ((L.fn h.st.1).cdAcct d, x)) (r : (h.st.1.me, d) ∈ h.st.2.s.cards) (o : scr G w h h.st.1.me (h.st.1.grp, .shw d x) = some t) : ∃ e f n, t = .addr s e f n ∧ N.cur k.2.1.chain.length f = true := by
  obtain ⟨_, _, b, c⟩ := a.drew l o; obtain ⟨t1, -, t2⟩ := a.j.m.tie a.wi u r b; exact Λ.K.shw (a.j.m.key k u).1 p q rfl t1 (t2.imp_right fun ⟨l, a, _, b⟩ => ⟨l, a, b⟩) c
def keysP : Plug S U G where
  Gl w := .keys ∉ w.alarm
  F _ _ := True
  R _ e _ := e.shown = none → e.armed = []
  K _ e _ _ := e.shown = none → e.armed = []
  nil := nofun
  fle _ := id
  rle _ _ _ := id
  eqv q := ⟨fun a b => (q.alarm _ b).elim a nofun, id⟩
  soft q _ _ a b := (q.alarm _ b).elim a nofun
  answer c wi l fin a b := (answer_mute Λ.A Λ.K wi (fin.ins.le (HushGames.answer_le.trans l)).rq' c fin.ins.gen _ b).elim a nofun
  mine _ _ _ _ _ _ _ _ _ a b := (HushGames.mine_al b).elim a nofun
  disk _ _ _ _ := trivial
  boot _ _ _ _ _ _ a _ _ _ _ _ _ _ := a
  step _ _ _ _ _ r pre bk := fun cx m => let ⟨V, a, b, _⟩ := pstep Λ (Q := fun _ _ => True) cx m (fun _ _ _ _ => trivial) fun _ _ _ _ _ _ _ => trivial; ⟨V, a, b, fun _ _ => bk.cold pre r⟩
  done := id
  emit := fun {z w i co h V x y l} a le f ac gl k => ⟨fun b => gl <| by
    have le' := le; unfold emit at b; rw [a.at'] at b
    have ask {m j q} (le : Le (emit G i co w (.ask m j (h.st.1.grp, q))) z) (n : ∀ d x, q ≠ .shw d x) {p : _ → Prop} (x f s l) (o : scr G w h m (h.st.1.grp, q) = some (.addr x f s l)) : p s := by
      obtain ⟨_, _, -, d⟩ := a.drew le o; have := Λ.K.kind d; cases q <;> first | exact this.elim | exact absurd rfl (n _ _)
    cases f with
    | dull d => cases y <;> first | exact b | exact d.elim
    | keep d => obtain ⟨_, d, q⟩ := d; exact (HushGames.ring_al.1 b).resolve_right fun t => by rw [show h.g G = _ from d] at t; simp [q] at t
    | send => exact (HushGames.send_eq.1 _ b).resolve_right nofun
    | job => simpa [HushGames.ring_al] using b
    | «show» => simpa [HushGames.onShow, HushGames.ring_al] using b
    | key p _ r => exact (HushGames.ask_eq.2.1 b).resolve_right (HushGames.keys_ok (.inl fun _ _ t => (HushGames.actOf_mem t).2 (k r)) (ask le (by rintro _ _ rfl; exact p)))
    | press p q => exact (HushGames.ask_eq.2.1 b).resolve_right (HushGames.keys_ok (.inl fun _ _ t => by obtain ⟨-, _, _, _, _, u⟩ := a.blt Λ p.1 q; cases u.symm.trans (HushGames.actOf_mem t).1) (ask le nofun))
    | shw _ p q r s => exact (HushGames.ask_eq.2.1 b).resolve_right (HushGames.keys_ok (.inr a.j.own.me.1) fun _ _ _ _ t => by
        obtain ⟨c, c1, c2, c3, -, c4, -⟩ := a.fresh Λ p; obtain ⟨_, _, _, ⟨⟩, u⟩ := a.shw Λ le p.1 q r s t; rw [c2]; exact ⟨(a.j.m.view Λ a.wi p.1 c1 c3).2.2 ▸ u, c4⟩), HushGames.emit_cold a.at' k⟩
/-- KEYS -/
theorem keys_game (f : G.wf = true) (a : Play U G w) : .keys ∉ w.alarm := (keysP Λ).play Λ f a
end LedgerRules.ConsentProgram
#print axioms LedgerRules.ConsentProgram.keys_game
