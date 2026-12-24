import WalletProgram.RunUniverse
/-! QUIET, shape clause, for any program: each unmixed line of a play, with what the game notes of its requests and releases. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N}
abbrev Nt3 (N : Net) := List (Nat × N.I) × List (N.I × N.I) × List (List (Nat × N.I) × List N.I × N.Form)      -- know, sh, releases
def tips (sh : List (N.I × N.I)) (x : N.I) : List N.I := (sh.filter (·.1 == x)).map (·.2)
inductive Em (t : N.I) : List (Out N P.Get P.Req P.Job) → Nt3 N → Nt3 N → Prop
  | nil {a} : Em t [] a a
  | skip {o l a b} : (∀ s f, o ≠ .send s f) → Em t l a b → Em t (o :: l) a b
  | ask {m i q l a b} : (i, P.about q) ∉ a.1 → Em t l ((i, P.about q) :: a.1, (P.about q, t) :: a.2.1, a.2.2) b → Em t (.ask m i q :: l) a b
  | send {s f l a b} : Em t l (a.1, (N.txid (N.tx f), t) :: a.2.1, (a.1, t :: tips a.2.1 (N.txid (N.tx f)), f) :: a.2.2) b → Em t (.send s f :: l) a b
inductive Ln (S : P.St → List (Nat × N.I) → Prop) (A : Nat → Act N.I → Prop) (D : Prop) (n : Nat) : P.St → Nt3 N → Nat → Prop
  | new {g v r y t b u} : g.born = n → y = P.boot g [] v r → Em t y.2 ([], [], []) b → S y.1 b.1 → Ln S A D n y.1 b u
  | load {s a g v r y t b u} : Ln S A D n s a u → g.born = n → y = P.boot g (P.disk s).1 v r → Em t y.2 a b → S y.1 b.1 → Ln S A D n y.1 b u
  | step {s a u co x y t b} : Ln S A D n s a u → y = P.step s u co x → (∀ i z g h, x = .act i z g h → A i z) → t = P.tip y.1 ∨ D → Em t y.2 a b → S y.1 b.1 → Ln S A D n y.1 b u
  | wait {s a u v} : Ln S A D n s a u → u ≤ v → Ln S A D n s a v
theorem Ln.mono {S S' : P.St → _ → Prop} {A A' : _ → _ → Prop} {D D' : Prop} (m : ∀ s k, S s k → S' s k) (p : ∀ i z, A i z → A' i z) (d : D → D') {n s a u} (h : Ln S A D n s a u) : Ln S' A' D' n s a u := by
  induction h with
  | new a b c e => exact .new a b c (m _ _ e) | load _ a b c e i => exact .load i a b c (m _ _ e) | wait _ a i => exact .wait i a
  | step _ a b c e f i => exact .step i a (fun _ _ _ _ z => p _ _ (b _ _ _ _ z)) (c.imp_right d) e (m _ _ f)
def Host.k2 (h : Host P) := (h.st, h.ln.mix, h.born, h.ln.know, h.ln.sh)
def World.rk (w : World P) := w.recs.map fun r => (r.use, r.id, P.about r.q)
def Snap (w : World P) (s : P.St) (k : List (Nat × N.I)) : Prop := ∃ h ∈ w.snaps, h.ln.mix = false ∧ h.st = s ∧ h.ln.know = k
abbrev LnW (w : World P) := Ln (Snap w) (w.acts[·]? = some ·) (.show ∈ w.alarm)
def nums (y : Pay N.I) (ln lg : Bool) (f : N.Form) : List Int := N.pub (N.tx f) :: ([ln.toNat, if lg then y.till else 0, min y.cap (N.top f)] ++ N.count f).map Int.ofNat
def Keyed (w : World P) (c : List (Nat × N.I) × List N.I × N.Form) (k : List (Bool × N.I) × List Int) : Prop := ∃ i y ln lg v, let x := N.txid (N.tx c.2.2)
  w.acts[i]? = some (.pay y ln lg v) ∧ (true, i, x) ∈ w.rk ∧ (ln && N.pub (N.tx c.2.2) == 0) = false ∧ k = (c.2.1.map (true, ·), nums y ln lg c.2.2)
def Lnd (w : World P) (k : P.St × Bool × Nat × List (Nat × N.I) × List (N.I × N.I)) : Prop := k.2.1 = false → ∃ c, LnW w k.2.2.1 k.1 (k.2.2.2.1, k.2.2.2.2, c) w.now
def Fmd (w : World P) (g : Option (List (Bool × N.I) × List Int) × N.Form) : Prop := ∀ k ∈ g.1, ∃ n s a u, LnW w n s a u ∧ ∃ c ∈ a.2.2, c.2.2 = g.2 ∧ Keyed w c k
structure LW (w : World P) : Prop where (hs : ∀ k ∈ w.hosts.map (·.k2), Lnd w k) (sn : ∀ h ∈ w.snaps, Lnd w h.k2) (fm : ∀ g ∈ w.forms, Fmd w g)
structure Up (w v : World P) : Prop where (sn : w.snaps ⊆ v.snaps) (now : w.now ≤ v.now) (al : w.alarm ⊆ v.alarm) (ac : w.acts <+: v.acts) (rk : w.rk ⊆ v.rk)
variable {E : Env N} {u v w : World P}
theorem Up.act (x : Up w v) {i : Nat} {a} (h : w.acts[i]? = some a) : v.acts[i]? = some a := by obtain ⟨l, e⟩ := x.ac; rw [← e, getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
theorem Up.ln (x : Up w v) {n s a t} (h : LnW w n s a t) : LnW v n s a t := h.mono (fun _ _ ⟨y, m, z⟩ => ⟨y, x.sn m, z⟩) (fun _ _ => x.act) (x.al ·)
theorem Up.key (x : Up w v) {c k} : Keyed w c k → Keyed v c k := fun ⟨i, y, a, b, d, e, f, g⟩ => ⟨i, y, a, b, d, x.act e, x.rk f, g⟩
theorem Up.lnd (x : Up w v) {k} (h : Lnd w k) : Lnd v k := fun c => (h c).imp fun _ z => .wait (x.ln z) x.now
theorem Up.fmd (x : Up w v) {g} (h : Fmd w g) : Fmd v g := fun k m => let ⟨n, s, a, t, p, c, q, r, z⟩ := h k m; ⟨n, s, a, t, x.ln p, c, q, r, x.key z⟩
theorem Up.trans (a : Up u v) (b : Up v w) : Up u w := ⟨a.sn.trans b.sn, Nat.le_trans a.now b.now, a.al.trans b.al, a.ac.trans b.ac, a.rk.trans b.rk⟩
/-- a change that no line notes -/
structure Fw (w v : World P) : Prop where (up : Up w v) (hs : v.hosts.map (·.k2) = w.hosts.map (·.k2)) (sn : v.snaps = w.snaps) (fm : v.forms = w.forms) (ch : v.chains = w.chains ∧ v.now = w.now)
theorem Fw.refl : Fw w w := ⟨⟨fun _ => id, Nat.le_refl _, fun _ => id, prefix_rfl, fun _ => id⟩, rfl, rfl, rfl, rfl, rfl⟩
theorem Fw.trans (a : Fw u v) (b : Fw v w) : Fw u w := ⟨a.up.trans b.up, b.hs.trans a.hs, b.sn.trans a.sn, b.fm.trans a.fm, b.ch.1.trans a.ch.1, b.ch.2.trans a.ch.2⟩
theorem Fw.of (a : Fw u v) (w : World P) (r : v.rk ⊆ w.rk := by exact fun _ => id) (h : w.hosts.map (·.k2) = v.hosts.map (·.k2) := by rfl) (c : v.acts <+: w.acts := by exact prefix_rfl)
    (e : (w.snaps, w.forms, w.chains, w.now, w.alarm) = (v.snaps, v.forms, v.chains, v.now, v.alarm) := by rfl) : Fw u w := by
  simp only [Prod.mk.injEq] at e; exact a.trans ⟨⟨e.1 ▸ fun _ => id, Nat.le_of_eq e.2.2.2.1.symm, e.2.2.2.2 ▸ fun _ => id, c, r⟩, h, e.1, e.2.1, e.2.2.1, e.2.2.2.1⟩
theorem Fw.ring {g b} (a : Fw u v) : Fw u (v.ring g b) := by unfold World.ring; split; exact a; exact a.trans ⟨⟨fun _ => id, Nat.le_refl _, subset_cons_self .., prefix_rfl, fun _ => id⟩, rfl, rfl, rfl, rfl, rfl⟩
theorem map_mod {α β} {g : α → β} {f F} (h : ∀ a, g (f a) = F (g a)) (l : List α) (i) : (l.modify i f).map g = (l.map g).modify i F := ext_getElem? fun j => by
  simp only [getElem?_map, getElem?_modify]; cases l[j]? <;> simp; split <;> simp [h]
theorem Fw.at {i f} (a : Fw u v) (h : ∀ x, (f x).k2 = x.k2 := by exact fun _ => rfl) : Fw u (v.at i f) := a.of _ (h := (map_mod (F := id) h ..).trans (by simp))
theorem LW.of (h : LW w) (a : Fw w v) : LW v := ⟨fun k m => a.up.lnd (h.hs k (a.hs ▸ m)), fun k m => a.up.lnd (h.sn k (a.sn ▸ m)), fun g m => a.up.fmd (h.fm g (a.fm ▸ m))⟩
macro "fws" : tactic => `(tactic| repeat first | exact Fw.refl | refine Fw.ring ?_ | refine Fw.at ?_)
theorem Em.sub {t} {l : List (Out N P.Get P.Req P.Job)} {a b} (h : Em t l a b) : a.2.2 ⊆ b.2.2 ∧ a.1 ⊆ b.1 := by
  induction h with | nil => exact ⟨fun _ => id, fun _ => id⟩ | skip _ _ i => exact i | ask _ _ i => exact ⟨i.1, (subset_cons_self ..).trans i.2⟩ | send _ i => exact ⟨(subset_cons_self ..).trans i.1, i.2⟩
theorem mod_set {α} {l : List α} {i a f} (h : l[i]? = some a) : l.modify i f = l.set i (f a) := ext_getElem? fun j => by
  rw [getElem?_modify, getElem?_set]; split; subst j; rw [h, if_pos (List.getElem?_eq_some_iff.1 h).1]; rfl; cases l[j]? <;> rfl
theorem ask_fw (i h c co m j q) : Fw w (onAsk E w i h c co m j q) ∨ (j, P.about q) ∉ h.ln.know ∧ ∃ u F, Fw w u ∧ (∀ x : Host P, (F x).k2 = (x.st, x.ln.mix, x.born, (j, P.about q) :: x.ln.know, (P.about q, tipOf c) :: x.ln.sh)) ∧ Fw (u.at i F) (onAsk E w i h c co m j q) := by
  unfold onAsk; extract_lets who s arm x keyS a new key; rename_i w5 owe w6
  have f5 : Fw w w5 := by fws
  have f7 {u r} (z : Fw u w6) : Fw u { w6 with recs := w6.recs ++ [r] } := z.of _ (by simp [World.rk])
  suffices Fw w w6 ∨ (j, x) ∉ h.ln.know ∧ ∃ u F, Fw w u ∧ (∀ y : Host P, (F y).k2 = (y.st, y.ln.mix, y.born, (j, x) :: y.ln.know, (x, tipOf c) :: y.ln.sh)) ∧ w6 = u.at i F from
    this.imp f7 fun ⟨a, u, F, b, c, d⟩ => ⟨a, u, F, b, c, f7 (d ▸ .refl)⟩
  clear f7; clear_value w5 owe key a; unfold w6; split; rotate_left; exact .inl f5
  have e : new = !h.ln.know.contains (j, x) := rfl
  clear_value new; cases new; exact .inl f5.ring.at; exact .inr ⟨by simpa using e, _, _, f5.ring, fun _ => rfl, rfl⟩
theorem emits_em {i co s mx n} : ∀ os {w : World P} {a : Nt3 N}, (w.hosts.map (·.k2))[i]? = some (s, mx, n, a.1, a.2.1) → let v := foldl (emit E i co) w os
    ∃ b, Em (tipOf ((w.chain (P.tip s)).getD [])) os a b ∧ Up w v ∧ v.snaps = w.snaps ∧ v.now = w.now ∧ v.hosts.map (·.k2) = (w.hosts.map (·.k2)).set i (s, mx, n, b.1, b.2.1) ∧
      ∀ g ∈ v.forms, g ∈ w.forms ∨ ∀ k ∈ g.1, mx = false ∧ ∃ c ∈ b.2.2, c.2.2 = g.2 ∧ Keyed v c k
  | [], w, a, e => ⟨a, .nil, Fw.refl.up, rfl, rfl, (mod_set (f := id) e).symm.trans (by simp) |>.symm, fun _ => .inl⟩
  | o :: os, w, a, e => by
    have e0 := e; rw [getElem?_map] at e0; obtain ⟨h, hh, rfl, rfl, rfl, k1, k2⟩ : ∃ h, w.hosts[i]? = some h ∧ h.st = s ∧ h.ln.mix = mx ∧ h.born = n ∧ h.ln.know = a.1 ∧ h.ln.sh = a.2.1 := by simpa [Host.k2] using e0
    have nx (a' : Nt3 N) (u : World P) (fu : Fw w u) (F) (hF : ∀ x : Host P, x.k2 = h.k2 → (F x).k2 = (h.st, h.ln.mix, h.born, a'.1, a'.2.1)) (fs) (x : Fw (World.at { u with forms := fs ++ u.forms } i F) (emit E i co w o))
        (em : ∀ b, Em (tipOf ((w.chain (P.tip h.st)).getD [])) os a' b → Em (tipOf ((w.chain (P.tip h.st)).getD [])) (o :: os) a b) (nf : ∀ g ∈ fs, ∀ k ∈ g.1, h.ln.mix = false ∧ ∃ c ∈ a'.2.2, c.2.2 = g.2 ∧ Keyed w c k) : let v := foldl (emit E i co) w (o :: os)
        ∃ b, Em (tipOf ((w.chain (P.tip h.st)).getD [])) (o :: os) a b ∧ Up w v ∧ v.snaps = w.snaps ∧ v.now = w.now ∧ v.hosts.map (·.k2) = (w.hosts.map (·.k2)).set i (h.st, h.ln.mix, h.born, b.1, b.2.1) ∧
        ∀ g ∈ v.forms, g ∈ w.forms ∨ ∀ k ∈ g.1, h.ln.mix = false ∧ ∃ c ∈ b.2.2, c.2.2 = g.2 ∧ Keyed v c k := by
      have e1 := fu.hs ▸ e; rw [getElem?_map] at e1; obtain ⟨y, y1, y2⟩ := Option.map_eq_some_iff.1 e1
      have z : (emit E i co w o).hosts.map (·.k2) = (w.hosts.map (·.k2)).set i (h.st, h.ln.mix, h.born, a'.1, a'.2.1) := by rw [x.hs, World.at, mod_set y1, map_set, fu.hs, hF y (by rw [y2, ← k1, ← k2]; rfl)]
      obtain ⟨b, b1, b2, b3, b4, b5, b6⟩ := emits_em os (w := emit E i co w o) (a := a') (by rw [z, getElem?_set_self (List.getElem?_eq_some_iff.1 e).1])
      have up : Up w (emit E i co w o) := fu.up.trans ⟨x.up.sn, x.up.now, x.up.al, x.up.ac, x.up.rk⟩
      rw [World.chain, x.ch.1.trans fu.ch.1] at b1
      refine ⟨b, em b b1, up.trans b2, b3.trans (x.sn.trans fu.sn), b4.trans (x.ch.2.trans fu.ch.2), by rw [foldl_cons, b5, z, set_set], fun g m => (b6 g m).elim (fun m => ?_) .inr⟩
      exact (mem_append.1 (x.fm ▸ m :)).symm.imp (fu.fm ▸ ·) fun m k t => let ⟨p, c, q, r, j⟩ := nf g m k t; ⟨p, c, b1.sub.1 q, r, (up.trans b2).key j⟩
    have sk (x : Fw w (emit E i co w o)) (n : ∀ s f, o ≠ .send s f) := nx a w .refl id (fun _ z => by rw [id, z, ← k1, ← k2]; rfl) [] ((Fw.refl.of w (h := by simp [World.at])).trans x) (fun _ => .skip n) nofun
    cases o
    case ask m j q =>
      obtain x | ⟨nw, u, F, fu, hF, x⟩ := ask_fw (E := E) (w := w) i h ((w.chain (P.tip h.st)).getD []) co m j q; exact sk (by simp only [emit, hh]; exact x) nofun
      exact nx ((j, P.about q) :: a.1, (P.about q, _) :: a.2.1, a.2.2) u fu F (fun y z => by simp only [Host.k2, Prod.mk.injEq] at z; rw [hF]; simp only [z, k1, k2]) [] (by simp only [emit, hh]; exact x) (fun _ => .ask (k1 ▸ nw)) nofun
    case send j f =>
      refine nx _ _ ?_ _ ?_ [_] (by simp only [emit, hh]; exact .refl) (fun _ => .send) fun g m k t => ?_
      · fws
      · intro x z; simp only [Host.k2, Prod.mk.injEq] at z; simp [Host.k2, Host.arms, k1, k2, z]
      cases mem_singleton.1 m; obtain ⟨y, p, t⟩ := Option.bind_eq_some_iff.1 t; obtain ⟨p, mx⟩ := Option.filter_eq_some_iff.1 p; split at t <;> try cases t
      split at t <;> cases t; rename_i ac ln; have := find?_some p; simp only [Bool.and_eq_true, World.asked, any_eq_true, beq_iff_eq] at this; obtain ⟨⟨r, r1, ⟨r2, r3⟩, r4⟩, -⟩ := this
      exact ⟨by simpa using mx, _, mem_cons_self, rfl, _, _, _, _, _, ac, mem_map.2 ⟨r, r1, by rw [r2, r3, r4]⟩, Bool.eq_false_iff.2 ln, by rw [← k2]; rfl⟩
    all_goals refine sk ?_ nofun; simp only [emit, hh]
    case get => exact Fw.refl.at fun _ => by split <;> rfl
    case «show» => unfold onShow; refine Fw.at (Fw.of (v := World.ring ..) ?_ _); fws
    case keep => refine Fw.of (v := World.ring ..) ?_ _; fws
    all_goals fws
theorem close_lw {i co h old tok os} (t : (∀ g, ∀ k ∈ (w.hosts.map (·.k2)).set i g, k = g ∨ Lnd w k) ∧ (∀ h ∈ w.snaps, Lnd w h.k2) ∧ ∀ g ∈ w.forms, Fmd w g) (l : i < w.hosts.length)
    (b : ∃ c, ∀ v, Up w v → h.ln.mix = false → ∀ t b, t = P.tip h.st ∨ .show ∈ v.alarm → Em t os (h.ln.know, h.ln.sh, c) b → Snap v h.st b.1 → LnW v h.born h.st b w.now) : LW (close E w i co h old tok os) := by
  obtain ⟨g, a, ce, r, kg⟩ : ∃ (g : Host P) (a : World P), close E w i co h old tok os = (let u := os.foldl (emit E i co) { a.ring .show (a.chain (P.tip h.st)).isSome with hosts := a.hosts.set i g }; { u with snaps := u.snaps ++ u.hosts[i]?.toList, files := u.files ++ (P.disk h.st).1 }) ∧ Fw w a ∧ g.k2 = h.k2 := by
    refine ⟨_, _, rfl, by fws, ?_⟩
    have z (k : Option (Tok P)) {x} {y : Tok P → Host P} (a : x.k2 = h.k2) (b : ∀ t, (y t).k2 = x.k2) : (k.elim x y).k2 = h.k2 := by cases k; exact a; exact (b _).trans a
    refine z _ ?_ fun _ => rfl; generalize (P.tip h.st == old || _) = y; cases y <;> rfl
  rw [ce]; clear ce; generalize hx : a.ring .. = x; have rx : Fw w x := hx ▸ r.ring; obtain ⟨c, b⟩ := b
  obtain ⟨y, y1, y2, y3, y4, y5, y6⟩ := emits_em (E := E) (i := i) (co := co) os (w := { x with hosts := a.hosts.set i g }) (a := (h.ln.know, h.ln.sh, c)) (by rw [map_set, r.hs, kg, getElem?_set_self (by simpa using l)]; rfl)
  extract_lets _ u; rw [map_set, r.hs, set_set] at y5; obtain ⟨z, hz, ez⟩ := Option.map_eq_some_iff.1 (getElem?_map.symm.trans (y5 ▸ getElem?_set_self (by simpa using l))); generalize hv : World.mk .. = v
  have u2 : Up u v := hv ▸ ⟨subset_append_left .., Nat.le_refl _, fun _ => id, prefix_rfl, fun _ => id⟩
  have u1 : Up x v := Up.trans ⟨y2.sn, y2.now, y2.al, y2.ac, y2.rk⟩ u2; have up := rx.up.trans u1
  have ln (m : h.ln.mix = false) : LnW v h.born h.st y w.now := by
    simp only [Host.k2, Prod.mk.injEq] at ez; refine b v up m _ y ?_ y1 ⟨z, by rw [← hv]; exact mem_append_right _ (Option.mem_toList.2 hz), ez.2.1.trans m, ez.1, ez.2.2.2.1⟩
    have e : x.chains = a.chains := rx.ch.1.trans r.ch.1.symm
    show tipOf ((find? _ x.chains).getD []) = _ ∨ _; rw [e]; cases f : find? _ a.chains; exact .inr (u1.al (by rw [← hx, World.chain, f]; exact mem_cons_self)); exact .inl (by simpa using find?_some f)
  have lz : Lnd v z.k2 := ez ▸ fun m => ⟨_, .wait (ln m) up.now⟩
  subst hv; refine ⟨fun k m => (t.1 _ k (y5 ▸ m)).elim (fun e => e ▸ ez ▸ lz) up.lnd, fun k m => (mem_append.1 m).elim (fun m => up.lnd (t.2.1 k (rx.sn ▸ y3 ▸ m))) fun m => ?_, fun k m => (y6 k m).elim (fun m => up.fmd (t.2.2 k (rx.fm ▸ m))) fun f j n => ?_⟩
  · cases hz.symm.trans (Option.mem_toList.1 m); exact lz
  · obtain ⟨m, c, p, q, s⟩ := f j n; exact ⟨_, _, _, _, ln m, c, p, q, u2.key s⟩
theorem feed_lw {i co x} (t : LW w) (a : ∀ j z g h, x = .act j z g h → w.acts[j]? = some z := by nofun) : LW (feed E i co w x) := by
  unfold feed; split; exact t
  rename_i h0 hh; extract_lets _ _ h1; rename_i h _
  have e1 : h1.k2 = h0.k2 := by simp only [h1]; split <;> rfl
  have e : h.k2 = h0.k2 := by simp only [h]; split <;> exact e1
  have z := t.hs _ (mem_map.2 ⟨_, mem_of_getElem? hh, e.symm⟩)
  refine close_lw ⟨fun _ k m => (mem_or_eq_of_mem_set m).symm.imp_right (t.hs k), t.sn, t.fm⟩ (List.getElem?_eq_some_iff.1 hh).1 ?_
  cases m : h.ln.mix; rotate_left; exact ⟨[], fun _ _ => nofun⟩
  exact (z m).imp fun c y v u _ _ _ p q s => .step (u.ln y) rfl (fun _ _ _ _ f => u.act (a _ _ _ _ f)) p q s
theorem fold_lw {α} {f : World P → α → World P} : ∀ {l w}, (∀ w, ∀ a ∈ l, LW w → LW (f w a)) → LW w → LW (foldl f w l)
  | [], _, _, t => t | a :: l, w, h, t => fold_lw (l := l) (fun v b m => h v b (mem_cons_of_mem _ m)) (h w a mem_cons_self t)
theorem map_k2 {l : List (Host P)} {f : Host P → Host P} (h : ∀ x, (f x).k2 = x.k2) : (l.map f).map (·.k2) = l.map (·.k2) := by rw [map_map]; exact map_congr_left fun x _ => h x
theorem ring_recs {g b} : (w.ring g b).recs = w.recs := by unfold World.ring; split <;> rfl
theorem answer_fw {k co no} : Fw w (answer E w k co no) := by
  unfold answer; split; exact .refl; split; exact .refl
  rename_i r e _ _ _; extract_lets; rename_i v hs; have rv : v.recs = w.recs := by repeat first | exact ring_recs | refine ring_recs.trans ?_
  refine Fw.of (v := v) (by fws) _ ?_ ?_
  · simp only [World.rk, rv, map_set]; rw [← show _ = set _ k (r.use, r.id, P.about r.q) from mod_set (f := id) (by rw [getElem?_map, e]; rfl)]; simp
  · simp only [hs, map_map]; conv => rhs; rw [← zipIdx_map_fst 0 v.hosts, map_map]
    exact map_congr_left fun x _ => by simp only [Function.comp]; split <;> rfl
theorem put_up {i h} : Up w (put w i h) := ⟨fun _ => id, Nat.le_refl _, fun _ => id, prefix_rfl, fun x m => by
  obtain ⟨r, u, rfl⟩ := mem_map.1 m; exact mem_map.2 ⟨_, mem_map_of_mem u, by split <;> rfl⟩⟩
theorem Fw.back (a : Fw u v) (k) : Fw u { v with recs := v.recs.modify k ({ · with back := true }) } :=
  a.of _ (by simp only [World.rk]; rw [map_mod (g := fun r : Rec P => (r.use, r.id, P.about r.q)) (F := id) (f := ({ · with back := true })) fun _ => rfl]; simp)
theorem LW.up (t : LW w) (u : Up w v) (a : ∀ k ∈ v.hosts.map (·.k2), Lnd w k) (b : v.snaps = w.snaps ∧ v.forms = w.forms := by exact ⟨rfl, rfl⟩) : LW v := ⟨fun k m => u.lnd (a k m), fun k m => u.lnd (t.sn k (b.1 ▸ m)), fun k m => u.fmd (t.fm k (b.2 ▸ m))⟩
theorem pass_lw {i h sl co} (t : LW w) : LW (pass E w i h sl co) := by
  unfold pass; extract_lets w1 nw net w2 w3 w5 w4
  have hn (w y) (t : LW w) : LW (net w y) := by simp only [net]; split; exact feed_lw t; exact t
  have h2 : LW w2 := fold_lw (fun w a _ => hn w a) (hn _ _ ((t.of (v := w1) (by simp only [w1]; split <;> fws)).of (by fws)))
  have h3 : LW w3 := fold_lw (fun w a _ t => by
    dsimp only; split; exact t; split; exact t.of (by fws); exact feed_lw (t.of (answer_fw.back _))) h2
  have h4 : LW w4 := by simp only [w4]; split; exact feed_lw h3; exact feed_lw (feed_lw h3)
  exact (fold_lw (fun _ a m t => feed_lw t fun _ _ _ _ e => by simp [e] at m) h4).of (Fw.refl.at fun _ => by split <;> rfl)
theorem move_lw {m} (t : LW w) (e : move E w m = some v) : LW v := by
  cases m <;> simp only [move, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff, Option.ite_none_right_eq_some] at e
  case boot i own grp born upto src adv ro on co =>
    obtain ⟨_, gd, rfl⟩ := e
    have li : i ≤ w.hosts.length := by simp [guard] at gd; exact gd.1
    refine close_lw ⟨fun g k m => ?_, fun k m => put_up.lnd (t.sn k m), fun k m => put_up.fmd (t.fm k m)⟩ (by simp only [put]; split <;> simp <;> omega) ?_
    · refine Or.imp_right put_up.lnd ?_; simp only [put] at m; split at m
      · rw [map_set, set_set] at m; exact (mem_or_eq_of_mem_set m).symm.imp_right (t.hs k)
      · rw [map_append, set_append_right _ _ (by simp; omega)] at m; exact (mem_append.1 m).symm.imp (fun m => by simpa [show i - w.hosts.length = 0 by omega] using m) (t.hs k)
    suffices ∃ c, ∀ v, Up w v → _ from this.imp fun c z v u => z v (put_up.trans u)
    generalize hs : src.getLeft?.bind _ = sn; cases f : Option.filter _ sn
    · refine ⟨[], fun v u m _ _ _ p q => ?_⟩; simp only [Option.map_none, Option.getD_none, Bool.not_eq_false', isEmpty_iff] at m p; rw [m] at p q ⊢; exact .new rfl rfl p q
    · rename_i x; obtain ⟨rfl, q⟩ := Option.filter_eq_some_iff.1 f; obtain ⟨_, -, u⟩ := Option.bind_eq_some_iff.1 hs; simp only [Bool.and_eq_true, beq_iff_eq] at q; obtain ⟨-, rfl⟩ := q
      cases m : x.ln.mix; rotate_left; exact ⟨[], fun _ _ z => nomatch m.symm.trans z⟩
      exact (t.sn x (mem_of_getElem? u) m).imp fun c y v u _ _ _ _ p q => .load (u.ln y) rfl rfl p q
  case image =>
    obtain ⟨s, a, rfl⟩ := e; have l := t.sn s (mem_of_getElem? (Option.filter_eq_some_iff.1 a).1); refine t.up put_up fun k m => ?_; simp only [put] at m; split at m
    · rw [map_set] at m; exact (mem_or_eq_of_mem_set m).elim (t.hs k) (· ▸ l)
    · rw [map_append] at m; exact (mem_append.1 m).elim (t.hs k) fun m => mem_singleton.1 m ▸ l
  case lose => obtain ⟨-, rfl⟩ := e; exact t.of (Fw.refl.of _ (h := map_k2 fun _ => by split <;> rfl))
  case wait => exact e ▸ t.up ⟨fun _ => id, Nat.le_add_right .., fun _ => id, prefix_rfl, fun _ => id⟩ t.hs
  case act a _ _ =>
    obtain ⟨_, -, _, x, _, -, _, -, rfl⟩ := e; refine feed_lw (t.of (by split; exact .refl; exact Fw.refl.of _ (c := prefix_append ..))) fun _ _ _ _ z => ?_
    cases z; cases a <;> split <;> simp_all [tell]
  case drop => obtain ⟨_, -, rfl⟩ := e; exact feed_lw (t.of (Fw.refl.of _ (h := map_k2 fun _ => rfl)))
  case new => exact e.2 ▸ t.of (Fw.refl.of _ (c := prefix_append ..))
  case mean => obtain ⟨_, -, rfl⟩ := e; exact t.of (Fw.refl.of _)
  case lie => exact e ▸ t.of (Fw.refl.of _ (by simp [World.rk]))
  case press => exact e ▸ t.of answer_fw
  case reply => obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := e; exact feed_lw t
  case forge => obtain ⟨_, -, _, -, rfl⟩ := e; exact feed_lw t
  case net => exact e.2 ▸ feed_lw t
  case mine =>
    obtain ⟨_, -, _, -, _, -, rfl⟩ := e; unfold mine; extract_lets d up v hs; have r : LW v := t.of (by fws)
    exact r.up ⟨fun _ => id, Nat.le_refl _, fun _ => id, prefix_rfl, fun _ => id⟩ fun k m => r.hs k ((show hs.map (·.k2) = _ from map_k2 fun _ => by (repeat' split) <;> rfl) ▸ m)
  case pass => obtain ⟨_, -, rfl⟩ := e; exact pass_lw t
  all_goals exact e ▸ feed_lw t
theorem play_lw {U} (p : Play U E w) : LW w := by
  induction p with | nil => exact ⟨nofun, nofun, nofun⟩ | cons _ e _ i => obtain ⟨_, a, rfl⟩ := Option.map_eq_some_iff.1 e; exact (move_lw i (Option.filter_eq_some_iff.1 a).1).of Fw.refl.ring
end LedgerRules.HushGames
#print axioms LedgerRules.HushGames.play_lw
