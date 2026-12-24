import WalletProgram.ServerViewRestore
import WalletProgram.QuietHistory
import WalletProgram.ShellAdapter
/-! QUIET, servers' clause, for the wallet program. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
section
variable {E : Env} {c : Ctx E} {s : State E}
abbrev Cp (E : Env) := Array E.I × List E.B × Nat
def tk (rd : E.Hx → E.Raw → List E.B → Option E.B) (v : Array E.I × List E.B) (x : E.Hx × E.Raw) : Option (Array E.I × List E.B) :=
  if (E.hd x.1).2.1 = v.1.back?.getD E.gen then (rd x.1 x.2 v.2).map fun b => (v.1.push (E.hd x.1).1, b :: v.2) else none
def locOf (p : Cp E) : Array E.I := if p.2.2 = 0 ∧ !E.stream then p.1.extract 0 ((p.1.size / 64 - 1) * 64) else p.1
def cutP (p : Cp E) (f : Nat) : Array E.I × List E.B := (p.1.extract 0 f, p.2.1.drop (p.2.1.length - f))
def blocksP (rd : E.Hx → E.Raw → List E.B → Option E.B) (wk : E.Hx → Bool) (p : Cp E) (f : Nat) (bs : List (E.Hx × E.Raw)) : Option (Cp E) :=
  if !E.stream && f ≤ p.1.size && !bs.isEmpty && p.1.size < f + bs.length + (decide (p.2.2 = 0)).toNat && bs.all (wk ·.1) then
    (bs.foldlM (tk rd) (cutP p f)).map fun v => (v.1, v.2, (bs.getLast?.map fun x => (E.hd x.1).2.2.2).getD 0) else none
theorem takes_tk {k} : ∀ {bs : List (E.Hx × E.Raw)} {v : View E.sys}, ((bs.map fun x => (hdOf x.1, E.read x.1 x.2)).foldlM (View.take k) v).map (fun w => (w.ids, w.chain)) = bs.foldlM (tk E.read) (v.ids, v.chain)
  | [], _ => rfl
  | x :: bs, v => by
    simp only [map_cons, foldlM_cons, View.take, View.tip, tk, hdOf]; by_cases h : (E.hd x.1).2.1 = v.ids.back?.getD E.gen <;> simp only [h, ite_true, ite_false]; rotate_left; rfl
    cases E.read x.1 x.2 v.chain; rfl; exact takes_tk
theorem sa (x y : List (Out E)) : syncs (x ++ y) = syncs x ++ syncs y := filterMap_append
theorem act_blocks {f bs top} : let r := act c s (.blocks f bs top); let y := s.pub.2.bind (blocksP E.read (E.work c.a) · f bs)
    (r.1.pub, r.1.seen) = ((s.srv, y <|> s.pub.2), s.seen) ∧ syncs r.2 = (y.filter (·.1.size < top)).toList.map fun p => (s.srv, locOf p) := by
  simp only [act, show s.pub.2 = s.core.map _ from rfl]; cases o : s.core; exact ⟨by simp [State.fr, State.pub, o], rfl⟩
  rename_i k; simp only [Option.filter_some, Option.map_some, Option.bind_some, blocksP]; generalize (_ && bs.all _) = p; cases p; exact ⟨by simp [State.fr, State.pub, o], rfl⟩
  have z := takes_tk (k := k.k) (bs := bs) (v := k.v.cut f); simp only [ite_true, Option.bind_some]; erw [← z]; cases x : k.adopt f _ _
  · rw [show foldlM _ _ _ = none by simpa [St.adopt] using x]; exact ⟨by simp [State.fr, State.pub, o], rfl⟩
  · have t := (adopt_eq x).2.2.1; rw [getLast?_map, Option.map_map] at t; rw [(adopt_eq x).2.1]; erw [← t]; simp only [R.then, sa, tend_mute.pub, tend_mute.seen, tend_mute.2, Option.map_some, Option.filter_some]
    refine ⟨rfl, ?_⟩; split <;> simp [*, syncs, State.sync, locOf]
/-- what two streaming hosts share: ids, length, time -/
def thinP (p : Cp E) := (p.1, p.2.1.length, if E.stream then [] else p.2.1, p.2.2)
def feedP (rd : E.Hx → E.Raw → List E.B → Option E.B) (wk : E.Hx → Bool) (f : Nat) (h : E.Hx) (b : E.Raw) (p : Cp E) :=
  if E.stream && wk h && (rd h b (cutP p f).2).isSome && (E.hd h).2.1 = (cutP p f).1.back?.getD E.gen then ((cutP p f).1.push (E.hd h).1, (cutP p f).2.length + 1, [], (E.hd h).2.2.2) else thinP p
theorem act_feed {f h b l} : let r := act c s (.feed f h b l); syncs r.2 = [] ∧ r.1.srv = s.srv ∧ r.1.seen = s.seen ∧ r.1.pub.2.map thinP = s.pub.2.map (feedP E.read (E.work c.a) f h b) := by
  simp only [act, State.pub]; cases o : s.core; exact ⟨rfl, rfl, rfl, rfl⟩
  rename_i k; simp only [Option.filter_some, Option.map_some, feedP, tk, cutP]; cases st : E.stream; exact ⟨rfl, rfl, rfl, rfl⟩
  cases E.work c.a h; exact ⟨rfl, rfl, rfl, rfl⟩
  simp only [Bool.and_self, ite_true, Option.bind_some, Bool.true_and, show (k.v.cut f).chain = k.v.chain.drop (k.v.chain.length - f) from rfl]
  cases E.read h b _; exact ⟨rfl, rfl, rfl, rfl⟩
  simp only [Option.bind_some, Option.isSome_some, Bool.true_and, decide_eq_true_eq]; split <;> rename_i x
  · refine ⟨rfl, rfl, rfl, congrArg some (if_neg fun hp => ?_).symm⟩; simp only [St.feed, St.adopt, Option.map_eq_none_iff, foldlM_cons, View.take] at x; rw [if_pos (by exact of_decide_eq_true hp)] at x; cases x
  · obtain ⟨-, y, t, -⟩ := adopt_eq x; simp only [foldlM_cons, View.take] at y; split at y; rotate_left; cases y
    rename_i k' hp; have y := Option.some.inj y; have m := fun a b => tend_mute (c := c) (s := { s with synced := a, top := b }) (k := k')
    have z := fun a b => (m a b).1; simp only [State.fr, State.pub, Prod.mk.injEq] at z; simp only [R.then, sa, ← o]
    refine ⟨by rw [(m _ _).2]; rfl, (z _ _).1.1, (z _ _).2.1, ?_⟩; rw [(z _ _).1.2, if_pos (by exact decide_eq_true hp)]; simp only [Option.map_some, thinP, st, ← y, t]; rfl
/-- no keys yet: only a card starts the host -/
theorem act_cold {i} (o : s.core = none) (l : ∀ v, i ≠ .user (.server v)) (l' : i ≠ .user .rescan) : let r := act c s i; r.1.srv = s.srv ∧ r.1.seen = s.seen ∧
    (r.1.core = none ∧ r.1.load = s.load ∧ syncs r.2 = [] ∨ (∃ m d, i = .card m d) ∧ ∃ k, let b := boot (S := E.sys) k ((s.load k).map (·.1)); r.1.core = some b ∧ syncs r.2 = [(s.srv, locOf (b.v.ids, b.v.chain, b.time))]) := by
  have on (c) : s.on c = none := by simp [State.on, o]
  have ky (t : State E) (e : t.core = none) (k) : let b := boot (S := E.sys) k ((t.load k).map (·.1)); let r := keys t k; r.1.srv = t.srv ∧ r.1.seen = t.seen ∧ r.1.core = some b ∧ r.2 = [t.sync b] := by simp only [keys, e]; exact ⟨rfl, rfl, rfl, rfl⟩
  cases i
  case card m d =>
    simp only [act]; repeat' (first | split | dsimp only)
    all_goals first | exact ⟨rfl, rfl, .inl ⟨o, rfl, rfl⟩⟩ | skip
    · cases Option.filter _ _; exact ⟨rfl, rfl, .inl ⟨o, rfl, rfl⟩⟩; simp only [Option.elim]; exact ⟨(ky _ (by exact o) _).1, (ky _ (by exact o) _).2.1, .inr ⟨⟨_, _, rfl⟩, _, (ky _ (by exact o) _).2.2.1, by rw [(ky _ (by exact o) _).2.2.2]; rfl⟩⟩
    rename_i y _; cases y; exact ⟨rfl, rfl, .inl ⟨o, rfl, rfl⟩⟩; simp only [R.then, Option.elim]; exact ⟨(ky _ (by exact o) _).1, (ky _ (by exact o) _).2.1, .inr ⟨⟨_, _, rfl⟩, _, (ky _ (by exact o) _).2.2.1, by rw [(ky _ (by exact o) _).2.2.2]; rfl⟩⟩
  case wake =>
    have : ∀ l : List _, l.foldl (fun (r : R E) a => r.then (fire c a)) (s, []) = (s, []) := fun l => by induction l with | nil => rfl | cons a l i => rw [foldl_cons, show R.then (s, []) (fire c a) = (s, []) by simp only [R.then, fire, on]; rfl, i]
    simp only [act, each, this]; exact ⟨trivial, trivial, .inl ⟨o, trivial, rfl⟩⟩
  case made j w kp => simp only [act]; split; rotate_left; exact ⟨rfl, rfl, .inl ⟨o, rfl, rfl⟩⟩
                      rename_i h _; cases s.file h.q.rid <;> cases Option.filter _ w <;> exact ⟨rfl, rfl, .inl ⟨o, rfl, rfl⟩⟩
  case user u =>
    cases u <;> simp only [act, user, on, o, side, Option.filter_none] <;> repeat' split
    all_goals first | exact absurd rfl l' | exact absurd rfl (l _) | skip
    case drop i => cases s.file i <;> exact ⟨rfl, rfl, .inl ⟨o, rfl, rfl⟩⟩
    all_goals simp [bal, syncs, toAll, o]
  all_goals (simp only [act, o, side, Option.filter_none, Option.bind_none]; repeat' split) <;> simp [R.then, bal, syncs, toAll, o]
theorem step_fr (i) : let r := act c (wakeUp c s) i; (step c s i).1.seen = r.1.seen ∧ (step c s i).1.load = r.1.load ∧ (wakeUp c s).seen = c.now ∧ (wakeUp c s).load = s.load ∧ (step c s i).1.core = r.1.core := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | (unfold step wakeUp; generalize act c _ i = r; simp only [R.then]; split <;> rfl) | (unfold wakeUp; split <;> rfl)
theorem pub_none {t : State E} (e : t.pub = s.pub) : t.core = none ↔ s.core = none := by have := congrArg (·.2.isNone) e; simp only [State.pub, Option.isNone_map] at this; rw [← Option.isNone_iff_eq_none, this, Option.isNone_iff_eq_none]
end
variable {N : HushGames.Net} {E : Env} (L : Link N E)
/-- the engine has a keyless part; readers' verdicts need no key; no service -/
structure LawB where
  (Ep : Type) (ε : L.Eg → Ep) (start : Ep → Nat → Array E.I → Ep) (lane : Ep → Nat → Option (List N.Hdr × L.Em) → Ep × List L.Get × List (Nat × E.Hx × E.Raw × Bool)) (boot : Nat → Ep → Ep)
  (hint : ∀ e b, ε (L.hint e b) = ε e) (st : ∀ e t i, ε (L.start e t i) = start (ε e) t i) (ln : ∀ e t m, (ε (L.lane e t m).1, (L.lane e t m).2) = lane (ε e) t m)
  (bt : ∀ b e, ε (L.boot b (L.disk e)) = boot b (ε e)) (asks : E.stream = true → ∀ e t i, (lane (start e t i) t none).2.1 ≠ []) (serv : ∀ b, L.serv b = none) (gen : L.up E.gen = N.gen)
  work : ∀ e hs sg pf h, E.work (L.ora e hs sg pf) h = hs.contains (L.hx h)
  full : E.stream = false → ∀ g g' b, (L.fn0 g b).read = (L.fn0 g' b).read
  thin : E.stream = true → ∀ g g' b h x ch ch', ch.length = ch'.length → ((L.fn0 g b).read h x ch).isSome = ((L.fn0 g' b).read h x ch').isSome
variable {L} (B : LawB L) {g g' : HushGames.Cfg N} {h : Host L g} {h' : Host L g'} {now : Nat} {co : E.I} {a a' : L.Eg → E.A}
def sy (now : Nat) (x : B.Ep × HushGames.Vis L.prog) (y : String × Array E.I) : B.Ep × HushGames.Vis L.prog :=
  if E.stream then let z := B.lane (B.start x.1 now y.2) now none; (z.1, x.2 ++ z.2.1.map fun q => (y.1.length - 1, .inl q)) else (x.1, x.2 ++ [(y.1.length - 1, .inl (L.loc y.2))])
def Host.ev (h : Host L g) := (B.ε h.e, HushGames.vis (P := L.prog) h.out)
def Host.fx (h : Host L g) := (h.s.fr, h.fs, h.hs, if h.s.core.isNone then h.s.load else fun _ => none)
theorem va (x y : List (GOut L)) : HushGames.vis (P := L.prog) (x ++ y) = HushGames.vis (P := L.prog) x ++ HushGames.vis (P := L.prog) y := filterMap_append
theorem vg (n) (l : List L.Get) : HushGames.vis (P := L.prog) (l.map (.get n)) = l.map fun q => (n, .inl q) := by induction l with | nil => rfl | cons a l i => exact congrArg _ i
theorem put_ev {l : List (GOut L)} (e : HushGames.vis (P := L.prog) l = []) : (h.put l).ev B = h.ev B := by simp only [Host.ev, Host.put, va, e, append_nil]
theorem emit_ev (t : h.s.seen = now) (o) : (h.emit now co a o).fx = h.fx ∧ (h.emit now co a o).ev B = (syncs [o]).foldl (sy B now) (h.ev B) := by
  cases o
  case sync => simp only [Host.emit, syncs, filterMap_cons, filterMap_nil, foldl_cons, foldl_nil, sy, Host.ev]; split <;> refine ⟨rfl, ?_⟩ <;> simp only [Host.put, va, ← B.st, ← B.ln]; erw [vg]; rfl
  case aux => simp only [Host.emit, B.serv]; split <;> refine ⟨rfl, ?_⟩; exact Prod.ext (B.hint ..) rfl; exact put_ev B rfl
  case make j q _ f b rd =>
    simp only [Host.emit]; split; rotate_left; exact ⟨rfl, rfl⟩
    rename_i k o; generalize L.make .. = y; refine ⟨?_, rfl⟩; let c : Ctx (L.env g) := ⟨now, now, co, a h.e⟩; have w := wake_pub (c := c) (s := h.s) (Nat.le_of_eq t)
    have m := act_mute (c := c) (s := wakeUp c h.s) (i := .made j y.1 y.2) (by rw [Option.isSome_iff_ne_none, Ne, pub_none w, o]; nofun) rfl
    have p := (step_eq _).1.trans (m.pub.trans w); have n := mt (pub_none p).1 (by rw [o]; nofun); simp only [Host.fx, State.fr, Option.isNone_iff_eq_none, o, reduceCtorEq, ite_false]
    have ky : (act c (wakeUp c h.s) (.made j y.1 y.2)).1.core.map (·.k) = some k.k := (congrArg (·.2.2) m.1).trans (by simp only [State.fr, wakeUp, o]; (repeat' split) <;> rfl)
    rw [if_neg n, p, (step_fr _).1, m.seen, (step_fr (.wake)).2.2.1, t, (step_fr _).2.2.2.2, ky]; rfl
  case bal v _ => cases v; exact ⟨rfl, rfl⟩; refine ⟨rfl, put_ev B ?_⟩; cases h.s.core <;> rfl
  all_goals first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, put_ev B rfl⟩ | refine ⟨rfl, put_ev B (filterMap_eq_nil_iff.2 fun x m => ?_)⟩
  · obtain ⟨_, -, rfl⟩ := mem_map.1 m; rfl
  · obtain ⟨_, -, rfl⟩ := mem_map.1 m; rfl
  · obtain ⟨_, -, m⟩ := Option.bind_eq_some_iff.1 (Option.mem_toList.1 m); obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 m; rfl
theorem emits_ev : ∀ os {h : Host L g}, h.s.seen = now → let y := foldl (Host.emit · now co a) h os; y.fx = h.fx ∧ y.ev B = (syncs os).foldl (sy B now) (h.ev B)
  | [], _, _ => ⟨rfl, rfl⟩
  | o :: os, h, t => by
    have x := emit_ev B (co := co) (a := a) t o; have y := emits_ev os ((congrArg (·.1.2.1) x.1).trans t)
    exact ⟨y.1.trans x.1, by rw [show syncs (o :: os) = syncs [o] ++ syncs os from sa [o] os, foldl_append, ← x.2]; exact y.2⟩
def Host.Ok (h : Host L g) (now : Nat) : Prop := h.s.seen ≤ now ∧ h.s.srv = "s" ∧ (h.s.core = none → h.s.load = L.load g h.fs)
/-- one run of the program, from what act does -/
theorem run_of (k : h.Ok now) (i : In (L.env g)) : ∃ u : State (L.env g), u.pub = h.s.pub ∧ u.load = h.s.load ∧ let r := act (E := L.env g) ⟨now, now, co, a h.e⟩ u i; let y := h.run now co a i
    r.1.seen = u.seen → r.1.srv = u.srv → (r.1.core = none → u.core = none ∧ r.1.load = u.load) → y.Ok now ∧ y.s.pub = r.1.pub ∧ y.fs = h.fs ∧ y.hs = h.hs ∧ y.ev B = (syncs r.2).foldl (sy B now) (h.ev B) ∧ y.s.core.map (·.k) = r.1.core.map (·.k) := by
  let c : Ctx (L.env g) := ⟨now, now, co, a h.e⟩; have w := wake_pub (c := c) k.1; have f := step_fr (c := c) (s := h.s) i; have e := step_eq (c := c) (s := h.s) i
  refine ⟨wakeUp c h.s, w, f.2.2.2.1, fun x y z => ?_⟩; have t := f.1.trans (x.trans f.2.2.1); have m := emits_ev B (co := co) (a := a) (step c h.s i).2 (h := { h with s := (step c h.s i).1 }) t
  have q := m.1; simp only [Host.fx, State.fr, Prod.mk.injEq] at q; have p := q.1.1.trans e.1
  refine ⟨⟨Nat.le_of_eq (q.1.2.1.trans t), (congrArg Prod.fst p).trans (y.trans ((congrArg Prod.fst w).trans k.2.1)), fun n => ?_⟩, p, q.2.1, q.2.2.1, e.2 ▸ m.2, f.2.2.2.2 ▸ q.1.2.2⟩
  have l := q.2.2.2; have z := z ((pub_none p).1 n); erw [n, (pub_none q.1.1).1 n] at l; erw [q.2.1]; exact l.trans (f.2.1.trans (z.2.trans (f.2.2.2.1.trans (k.2.2 ((pub_none w).1 z.1)))))
def Host.ψ (h : Host L g) := (h.s.pub.2.map (thinP (E := E)), h.hs, h.ev B)
def Keep (now : Nat) (h y : Host L g) : Prop := y.Ok now ∧ y.ψ B = h.ψ B ∧ y.fs = h.fs
theorem Keep.trans {x y} (p : Keep B now h x) (q : Keep B now x y) : Keep B now h y := ⟨q.1, q.2.1.trans p.2.1, q.2.2.trans p.2.2⟩
/-- a quiet input changes nothing public, or is the card that starts the host -/
theorem run_quiet (k : h.Ok now) {i} (l : In.loud i = false) : let y := h.run now co a i; Keep B now h y ∨ (∃ m d, i = .card m d) ∧ h.s.core = none ∧ y.Ok now ∧ y.fs = h.fs ∧ y.hs = h.hs ∧
    ∃ k, let b := boot (S := (L.env g).sys) k ((L.load g h.fs k).map (·.1)); y.s.core.map (·.k) = some k ∧ y.s.pub.2 = some (b.v.ids, b.v.chain, 0) ∧ y.ev B = sy B now (h.ev B) ("s", locOf (E := E) (b.v.ids, b.v.chain, 0)) := by
  obtain ⟨u, p, ld, f⟩ := run_of B (co := co) (a := a) k i; cases o : u.core
  · obtain ⟨x, y, ⟨z, v, w⟩ | ⟨cd, ky, z, w⟩⟩ := act_cold (E := L.env g) (c := ⟨now, now, co, a h.e⟩) (i := i) o (fun _ e => by cases e; cases l) (fun e => by cases e; cases l)
    · obtain ⟨f1, f2, f3, f4, f5, f6⟩ := f y x fun _ => ⟨o, v⟩; exact .inl ⟨f1, by simp only [Host.ψ, f2, f4, f5, w, ← p]; simp only [State.pub, z, o]; rfl, f3⟩
    · obtain ⟨f1, f2, f3, f4, f5, f6⟩ := f y x fun e => by rw [e] at z; cases z
      have n := (pub_none p).1 o; rw [ld, k.2.2 n] at z w; rw [w, show u.srv = "s" from (congrArg Prod.fst p).trans k.2.1] at f5
      exact .inr ⟨cd, n, f1, f3, f4, ky, by rw [f6, z]; rfl, by rw [f2]; simp only [State.pub, z]; rfl, f5⟩
  · have m := act_mute (E := L.env g) (c := ⟨now, now, co, a h.e⟩) (by rw [o]; rfl) l
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := f m.seen (congrArg Prod.fst m.pub) fun e => by rw [pub_none m.pub, o] at e; cases e
    exact .inl ⟨f1, by simp only [Host.ψ, f2, f4, f5, m.2, m.pub, p]; rfl, f3⟩
theorem run_keep (k : h.Ok now) {i} (l : In.loud i = false) (n : ∀ m d, i ≠ .card m d) : Keep B now h (h.run now co a i) := (run_quiet B k l).resolve_right fun ⟨⟨_, _, e⟩, _⟩ => n _ _ e
theorem thin_inj (f : E.stream = false) {p q : Option (Cp E)} (e : p.map thinP = q.map thinP) : p = q := by
  cases p <;> cases q <;> simp_all [thinP, Prod.ext_iff]
/-- a server's or the engine's message moves two hosts alike -/
theorem run_loud (k : h.Ok now) (k' : h'.Ok now) (bn : g.born = g'.born) (e : h.ψ B = h'.ψ B) {hs} {i i'} (x : (∃ w, i = .tip w ∧ i' = .tip w) ∨ (∃ f b t, i = .blocks f b t ∧ i' = .blocks f b t) ∨ ∃ f x b l, i = .feed f x b l ∧ i' = .feed f x b l) :
    let y := h.run now co (L.ora · hs [] []) i; y.Ok now ∧ y.fs = h.fs ∧ (y.s.core = none ↔ h.s.core = none) ∧ y.ψ B = (h'.run now co (L.ora · hs [] []) i').ψ B := by
  have one {g} {h : Host L g} (k : h.Ok now) (i : In (L.env g)) (l : ∀ m d, i ≠ .card m d) (l2 : ∀ v, i ≠ .user v) (F : Option (Cp E) → Option _ × List _) (hF : ∀ c u, E.work c.a = (hs.contains <| L.hx ·) → u.srv = "s" → let r := act (E := L.env g) c u i
      r.1.seen = u.seen ∧ r.1.srv = u.srv ∧ (r.1.pub.2.map (thinP (E := E)), syncs r.2) = F u.pub.2) (n : ∀ p, (F p).1 = none ↔ p = none) : let y := h.run now co (L.ora · hs [] []) i
      y.Ok now ∧ y.fs = h.fs ∧ (y.s.core = none ↔ h.s.core = none) ∧ y.ψ B = ((F h.s.pub.2).1, h.hs, (F h.s.pub.2).2.foldl (sy B now) (h.ev B)) := by
    obtain ⟨u, p, ld, f⟩ := run_of B (co := co) (a := (L.ora · hs [] [])) k i; obtain ⟨x, y, z⟩ := hF ⟨now, now, co, _⟩ u (funext (B.work h.e hs [] [])) ((congrArg Prod.fst p).trans k.2.1)
    have nn := n u.pub.2; rw [← z] at nn; simp only [State.pub, Option.map_eq_none_iff] at nn
    obtain ⟨f1, f2, f3, f4, f5, -⟩ := f x y fun o => ⟨nn.1 o, ((act_cold (nn.1 o) (fun _ => l2 _) (l2 _)).2.2.resolve_right fun ⟨⟨_, _, e⟩, _⟩ => l _ _ e).2.1⟩
    exact ⟨f1, f3, (pub_none f2).trans (nn.trans (pub_none p)), by simp only [Host.ψ, f2, f4, f5, ← p, ← z]⟩
  simp only [Host.ψ, Prod.mk.injEq] at e; obtain ⟨g1, g2, _, _⟩ := g; obtain ⟨g3, _, _, _⟩ := g'; cases bn
  rcases x with ⟨w, rfl, rfl⟩ | ⟨f, b, t, rfl, rfl⟩ | ⟨f, x, b, l, rfl, rfl⟩
  · have z := fun {g} {h : Host L g} (k : h.Ok now) => one k (.tip w) nofun nofun (fun p => (p.map thinP, if E.stream ∨ w ≠ "s" then [] else p.toList.map fun p => ("s", locOf p))) (fun c u _ s => by
      simp only [act, s]; split; exact ⟨rfl, s, rfl⟩; refine ⟨rfl, s, ?_⟩; simp only [R.then, bal, State.pub]; cases u.core; rfl; simp only [← s]; rfl) (by simp)
    refine ⟨(z k).1, (z k).2.1, (z k).2.2.1, ?_⟩; rw [(z k).2.2.2, (z k').2.2.2, e.2.1, e.2.2]; cases st : E.stream; (rw [thin_inj st e.1]; rfl); simp [e.1]
  · have z := fun {g} {h : Host L g} (k : h.Ok now) => one k (.blocks f b t) nofun nofun (fun p => let y := p.bind (blocksP (L.fn g).read (hs.contains <| L.hx ·) · f b); ((y <|> p).map thinP, (y.filter (·.1.size < t)).toList.map fun p => ("s", locOf p)))
      (fun c u w s => by have := act_blocks (c := c) (s := u) (f := f) (bs := b) (top := t); simp only [Prod.mk.injEq] at this; exact ⟨this.1.2, congrArg Prod.fst this.1.1, by rw [this.1.1, this.2, ← w, s]; rfl⟩) (fun p => by cases p <;> simp)
    refine ⟨(z k).1, (z k).2.1, (z k).2.2.1, ?_⟩; rw [(z k).2.2.2, (z k').2.2.2, e.2.1, e.2.2]; cases st : E.stream; (rw [thin_inj st e.1, B.full st g1 g3]; rfl); simp [blocksP, st, e.1]
  · have z := fun {g} {h : Host L g} (k : h.Ok now) => one k (.feed f x b l) nofun nofun (fun p => (p.map (feedP (L.fn g).read (hs.contains <| L.hx ·) f x b), []))
      (fun c u w s => by have := act_feed (c := c) (s := u) (f := f) (h := x) (b := b) (l := l); exact ⟨this.2.2.1, this.2.1, Prod.ext (w ▸ this.2.2.2) this.1⟩) (by simp)
    refine ⟨(z k).1, (z k).2.1, (z k).2.2.1, ?_⟩; rw [(z k).2.2.2, (z k').2.2.2, e.2.1, e.2.2]; have e1 := e.1; revert e1; cases h.s.pub.2 <;> cases h'.s.pub.2 <;> intro e1 <;> first | rfl | cases e1 | skip
    rename_i p q; have e1 := Option.some.inj e1; have e2 := e1; simp only [thinP, Prod.mk.injEq] at e2; simp only [Option.map_some, feedP, e1]; cases st : E.stream; rfl
    rw [B.thin st g1 g3 _ _ _ _ (cutP q f).2 (by simp [cutP, e2.2.1])]; obtain ⟨p1, _⟩ := p; obtain ⟨q1, _⟩ := q; cases e2.1; simp only [cutP, length_drop, e2.2.1]; rfl
theorem lane_eqv (k : h.Ok now) (k' : h'.Ok now) (bn : g.born = g'.born) (e : h.ψ B = h'.ψ B) (m) :
    let y := h.lane now co m; y.Ok now ∧ y.fs = h.fs ∧ (y.s.core = none ↔ h.s.core = none) ∧ y.ψ B = (h'.lane now co m).ψ B := by
  have e0 := e; simp only [Host.ψ, Host.ev, Prod.mk.injEq] at e0; have l := (B.ln h.e now m).trans (e0.2.2.1 ▸ (B.ln h'.e now m).symm); obtain ⟨l1, l2⟩ := Prod.mk.inj l
  unfold Host.lane; dsimp only; rw [l2]; generalize (L.lane h'.e now m).2.2.length = n; generalize (L.lane h'.e now m).2.2.zipIdx = q; generalize hx : Host.put _ _ = x; generalize hy : Host.put _ _ = y
  have i : x.Ok now ∧ y.Ok now ∧ x.fs = h.fs ∧ (x.s.core = none ↔ h.s.core = none) ∧ x.ψ B = y.ψ B := by subst hx hy; exact ⟨k, k', rfl, .rfl, by simp only [Host.ψ, Host.ev, Host.put, va, e0, l1, k.2.1, k'.2.1]⟩
  clear hx hy; induction q generalizing x y with | nil => exact ⟨i.1, i.2.2⟩ | cons a q ih => ?_
  have hs : y.hs = x.hs := congrArg (·.2.1) i.2.2.2.2.symm; refine ih _ _ ?_; dsimp only; rw [hs]
  have z := run_loud B (co := co) (hs := x.hs) i.1 i.2.1 bn i.2.2.2.2 (.inr (.inr ⟨a.1.1, a.1.2.1, a.1.2.2.1, a.1.2.2.2 && a.2 + 1 = n, rfl, rfl⟩))
  exact ⟨z.1, (run_loud B i.2.1 i.1 bn.symm i.2.2.2.2.symm (.inr (.inr ⟨_, _, _, _, rfl, rfl⟩))).1, z.2.1.trans i.2.2.1, z.2.2.1.trans i.2.2.2.1, z.2.2.2⟩
theorem runs_keep {α} {f : α → User (L.env g)} (n : ∀ x, In.loud (.user (f x)) = false) : ∀ (l : List α) {h : Host L g}, h.Ok now → Keep B now h (l.foldl (fun h x => h.run now co a (.user (f x))) h)
  | [], _, k => ⟨k, rfl, rfl⟩ | x :: l, _, k => let p := run_keep B k (n x) nofun; p.trans B (runs_keep n l p.1)
theorem put_keep (k : h.Ok now) {n} : Keep B now h (h.put [.say n]) := ⟨k, by simp only [Host.ψ, put_ev B (l := [.say n]) rfl]; rfl, rfl⟩
def Loud : HushGames.In N (Msg E L.Em) (Gp N × Req E) (Rep E) → Prop | .net _ _ _ .tip | .net _ _ _ (.blocks ..) | .net _ _ _ (.eng _) | .tick | .rep _ _ (some (.card _, _)) => True | _ => False
theorem step_keep (k : h.Ok now) {x} (l : ¬Loud x) : Keep B now h (h.step now co x) := by
  unfold Host.step; dsimp only; split <;> try exact absurd trivial l
  all_goals first | exact run_keep B k rfl nofun | exact ⟨k, rfl, rfl⟩ | exact runs_keep B (fun _ => rfl) _ k | skip
  · split; rotate_left; exact put_keep B k
    generalize h1 : foldl _ _ _ = x; have k1 : Keep B now h x := h1 ▸ runs_keep B (h := { h with via := _ }) (fun _ => rfl) _ k
    generalize h2 : x.run _ _ _ _ = y; have k2 : Keep B now h y := h2 ▸ k1.trans B (run_keep B k1.1 (by cases find? _ _ <;> rfl) nofun)
    split; rotate_left; exact k2
    have k3 := fun i l n => k2.trans B (run_keep B (co := co) (a := (L.ora · [] [] [])) k2.1 (i := i) l n); exact (k3 (.user (.go ..)) rfl nofun).trans B (run_keep B (i := .user (.pay _)) (k3 (.user (.go ..)) rfl nofun).1 rfl nofun)
  · cases Option.bind _ _; exact put_keep B k; exact (fun j x => run_keep B (h := { h with id := j }) (i := .user (.issue x)) k rfl nofun) _ _
  · cases h.s.core; exact ⟨k, rfl, rfl⟩; exact run_keep B k rfl nofun
/-- the disk that a clean line boots on was written under the keys and settings that come -/
def Stay (x : L.prog.St) : Prop := ∀ k ∈ x.2.s.core.map (·.k), ∀ f ∈ x.2.fs, L.kid f.2.1 = L.kid k ∧ f.1 = (x.1.grp, x.1.born) ∧ f.2.2.1.tag = (L.fn x.1).tag k
def Host.dv (h : Host L g) := if h.s.core.isSome then none else h.fs.head?.map fun f => thinP (E := E) (f.2.2.1.ids, f.2.2.1.chain, 0)
def piOf (x : L.prog.St) := (x.1.born, x.2.dv, ({ x.2 with out := [] } : Host L x.1).ψ B)
theorem psi_all {x y : L.prog.St} (b : x.1.born = y.1.born) (d : x.2.dv = y.2.dv) (e : x.2.ψ B = y.2.ψ B) : piOf B x = piOf B y ∧ L.prog.tip x = L.prog.tip y ∧ HushGames.vis (P := L.prog) x.2.out = HushGames.vis (P := L.prog) y.2.out := by
  simp only [Host.ψ, Host.ev, Prod.mk.injEq] at e; refine ⟨by simp only [piOf, Host.ψ, Host.ev, b, d, e], ?_, e.2.2.2⟩
  have := congrArg (fun p => L.up ((p.map fun q => q.1.back?.getD E.gen).getD E.gen)) e.1; simp only [State.pub, Option.map_map] at this; exact this
theorem dv_eq {y : Host L g} (f : y.fs = h.fs) (n : y.s.core = none ↔ h.s.core = none) : y.dv = h.dv := by simp only [Host.dv, f, Option.isSome_iff_ne_none, Ne, n]
theorem Keep.cold {y} (k : Keep B now h y) : y.s.core = none ↔ h.s.core = none := by have := congrArg (·.1 = none) k.2.1; simpa [Host.ψ, State.pub] using this
theorem Keep.all {y} (k : Keep B now h y) : piOf B ⟨g, y⟩ = piOf B ⟨g, h⟩ ∧ L.prog.tip ⟨g, y⟩ = L.prog.tip ⟨g, h⟩ ∧ HushGames.vis (P := L.prog) y.out = HushGames.vis (P := L.prog) h.out :=
  psi_all B (x := ⟨g, y⟩) (y := ⟨g, h⟩) rfl (dv_eq k.2.2 k.cold) k.2.1
theorem emits_keep (k : h.Ok 0) {os} (n : syncs os = []) : Keep B 0 h (foldl (Host.emit · 0 co a) h os) := by
  have m := emits_ev B (co := co) (a := a) os (Nat.le_zero.1 k.1); rw [n] at m; generalize foldl _ h os = y at m; have q := m.1; simp only [Host.fx, State.fr, Prod.mk.injEq] at q
  exact ⟨⟨q.1.2.1 ▸ k.1, (congrArg Prod.fst q.1.1).trans k.2.1, fun n => by have := q.2.2.2; have n' := (pub_none q.1.1).1 n; rw [n, n'] at this; exact q.2.1 ▸ this.trans (k.2.2 n')⟩, by simp only [Host.ψ, q.1.1, q.2.2.1, m.2]; rfl, q.2.1⟩
theorem boot_keep (g fs ad r) : Keep B 0 { s := (start (E := L.env g) (L.load g fs) ((r.filter fun x => L.ro g.grp (L.unro x.1) = x.1).map (L.unro ·.1))).1, e := L.boot g.born ad, fs } (L.prog.boot g fs ad r).1.2 := by
  have k := emits_keep B (co := E.gen) (a := (L.ora · [] [] [])) (h := { s := (start (E := L.env g) (L.load g fs) ((r.filter fun x => L.ro g.grp (L.unro x.1) = x.1).map (L.unro ·.1))).1, e := L.boot g.born ad, fs }) ⟨Nat.le_refl 0, rfl, fun _ => rfl⟩
    (os := (start (E := L.env g) (L.load g fs) ((r.filter fun x => L.ro g.grp (L.unro x.1) = x.1).map (L.unro ·.1))).2) (by simp only [start]; split; rfl; cases Option.filter _ r; rfl; exact (sa ..).trans (append_eq_nil_iff.2 ⟨no_sync fun _ => rfl, rfl⟩))
  show Keep B 0 _ (ite ..); split; exact k.trans B (run_keep B k.1 rfl nofun); exact k
theorem boot_pi (g fs ad r) : piOf B (L.prog.boot g fs ad r).1 = (g.born, fs.head?.map fun f => thinP (E := E) (f.2.2.1.ids, f.2.2.1.chain, 0), none, [], B.ε (L.boot g.born ad), []) :=
  (boot_keep B g fs ad r).all.1
/-- a step: nothing public moves, or the host starts, or a server or the clock spoke -/
theorem step_kinds (k : h.Ok now) (x) : let y := h.step now co x; y.Ok now ∧ y.fs = h.fs ∧ (Keep B now h y ∧ (HushGames.tokH (P := L.prog) x = none ∨ ¬Loud x) ∨
    HushGames.tokH (P := L.prog) x = none ∧ h.s.core = none ∧ y.s.core ≠ none ∧ (∃ i, y.ev B = sy B now (h.ev B) i) ∧ (Stay (L := L) ⟨g, y⟩ → ∃ p : Cp E, p.2.2 = 0 ∧ thinP p = h.dv.getD (thinP (E := E) (#[], [], 0)) ∧ y.ψ B = (some (thinP p), h.hs, sy B now (h.ev B) ("s", locOf p))) ∨
    Loud x ∧ HushGames.tokH (P := L.prog) x ≠ none ∧ (y.s.core = none ↔ h.s.core = none) ∧ ∀ g' (h' : Host L g'), h'.Ok now → g.born = g'.born → h.ψ B = h'.ψ B → y.ψ B = (h'.step now co x).ψ B) := by
  by_cases l : Loud x; rotate_left; exact have z := step_keep B k l; ⟨z.1, z.2.2, .inl ⟨z, .inr l⟩⟩
  unfold Loud at l; split at l <;> try cases l
  · have z := fun g' (h' : Host L g') (k' : h'.Ok now) b e => run_loud B (co := co) (hs := []) k k' b e (.inl ⟨nm ‹Nat›, rfl, rfl⟩); have y := z _ h k rfl rfl; exact ⟨y.1, y.2.1, .inr (.inr ⟨trivial, nofun, y.2.2.1, fun _ _ a b c => (z _ _ a b c).2.2.2⟩)⟩
  · rename_i hs _ f b t; have z := fun g' (h' : Host L g') (k' : h'.Ok now) n e => run_loud B (co := co) (hs := hs) k k' n e (.inr (.inl ⟨f, b, t, rfl, rfl⟩)); have y := z _ h k rfl rfl; exact ⟨y.1, y.2.1, .inr (.inr ⟨trivial, nofun, y.2.2.1, fun _ _ a b c => (z _ _ a b c).2.2.2⟩)⟩
  · have y := fun m => lane_eqv B (co := co) k k rfl rfl m; exact ⟨(y _).1, (y _).2.1, .inr (.inr ⟨trivial, nofun, (y _).2.2.1, fun _ _ a b c => (lane_eqv B k a b c _).2.2.2⟩)⟩
  · have y := lane_eqv B (co := co) k k rfl rfl none; have z := run_keep B (co := co) (a := (L.ora · [] [] [])) (i := .wake) y.1 rfl nofun
    exact ⟨z.1, z.2.2.trans y.2.1, .inr (.inr ⟨trivial, nofun, z.cold.trans y.2.2.1, fun _ _ a b c => z.2.1.trans ((lane_eqv B k a b c _).2.2.2.trans (run_keep B (i := .wake) (lane_eqv B a a rfl rfl none).1 rfl nofun).2.1.symm)⟩)⟩
  · rename_i m _ d _; obtain z | ⟨-, n, o, f, hs, ky, e, p, v⟩ := run_quiet B (co := co) (a := (L.ora · [] [] [])) (i := .card m d) k rfl; exact ⟨z.1, z.2.2, .inl ⟨z, .inl rfl⟩⟩
    refine ⟨o, f, .inr (.inl ⟨rfl, n, (fun u => by erw [u] at e; cases e), ⟨_, v⟩, fun s => ⟨_, rfl, ?_, by simp only [Host.ψ]; erw [p, hs, v]; rfl⟩⟩)⟩
    have s := s ky e; erw [f] at s; simp only [Host.dv, n, Link.load]; cases q : h.fs; rfl
    rename_i f _; obtain ⟨a, b, c⟩ := s f (q ▸ mem_cons_self); obtain ⟨_, _, v, _⟩ := f; cases b; simp only [find?_cons, a, decide_true, Option.map_some, dite_true, (boot_eq ..).2.1, Option.filter_some]; erw [if_pos (decide_eq_true c)]; rfl
theorem sy_loud {x i} : (sy B now x i).2 ≠ [] := by unfold sy; split; simp [B.asks ‹_›]; simp
theorem keep_all {s : L.prog.St} {t co x} (z : Keep B (1000 * t) { s.2 with out := [] } (L.prog.step s t co x).1.2) : piOf B (L.prog.step s t co x).1 = piOf B s ∧ HushGames.loud s x (L.prog.step s t co x) = false := by
  have := z.all; refine ⟨this.1, ?_⟩; simp only [HushGames.loud]; erw [this.2.1, this.2.2]; simp [HushGames.vis]; exact fun _ => ⟨rfl, rfl⟩
theorem same_in {x x'} (l : Loud (L := L) x) (n : HushGames.tokH (P := L.prog) x ≠ none) (c : HushGames.tokH (P := L.prog) x = HushGames.tokH x') : x = x' := by
  unfold Loud at l; split at l <;> (try cases l) <;> (try exact absurd rfl n) <;> (unfold HushGames.tokH at c; dsimp only at c; split at c <;> cases c <;> rfl)
def blind : HushGames.Blind L.prog (Stay (L := L)) where
  Pb := _; π := piOf B; ok g x t := x.2.Ok (1000 * t) ∧ x.1.born = g.2; up x := x.2.s.core ≠ none
  boot g f a r t := have k := boot_keep B g f a r; have z := k.all; ⟨⟨⟨Nat.le_trans k.1.1 (Nat.zero_le _), k.1.2⟩, rfl⟩, z.2.2, z.2.1.trans B.gen⟩
  step {_ s _} co x k := ⟨(step_kinds B (h := { s.2 with out := [] }) k.1 x).1, k.2⟩
  mono k l := ⟨⟨Nat.le_trans k.1.1 (by omega), k.1.2⟩, k.2⟩
  new _ _ _ _ _ _ _ _ := by rw [boot_pi, boot_pi]
  load {_ _ _ s s' _} _ _ _ _ _ cold _ _ e := by
    rw [boot_pi, boot_pi]; simp only [piOf, Host.ψ, Host.ev, Host.dv, State.pub, Prod.mk.injEq] at e; simp only [Link.prog, State.disk, Prod.mk.injEq, true_and, and_true]; refine ⟨?_, by cases cold; simp [B.bt, e]; rfl⟩
    have a := e.2.1; have b := e.2.2.1; revert a b; cases s.2.s.core <;> cases s'.2.s.core <;> intro a b <;> first | exact a | cases b | skip
    simp only [Option.map_some, thinP, Option.some.injEq, Prod.mk.injEq] at b; simp [thinP, b]
  tok {_ _ s s' t co x x'} k k' e := by
    intro y y' a b c d
    have e0 := Prod.mk.inj e; have e1 := Prod.mk.inj e0.2; have p := step_kinds B (co := L.dn co) (h := { s.2 with out := [] }) k.1 x; have q := step_kinds B (co := L.dn co) (h := { s'.2 with out := [] }) k'.1 x'
    suffices y.1.2.dv = y'.1.2.dv ∧ y.1.2.ψ B = y'.1.2.ψ B from psi_all B (x := y.1) (y := y'.1) e0.1 this.1 this.2
    have dv := fun u v => (dv_eq p.2.1 u).trans (e1.1.trans (dv_eq q.2.1 v).symm)
    rcases p.2.2 with p1 | p1 | p1 <;> rcases q.2.2 with q1 | q1 | q1
    · exact ⟨dv p1.1.cold q1.1.cold, p1.1.2.1.trans (e1.2.trans q1.1.2.1.symm)⟩
    · cases (keep_all B p1.1).2.symm.trans (d (c.trans q1.1)).1
    · cases same_in q1.1 q1.2.1 c.symm; exact (p1.2.elim q1.2.1 (· q1.1)).elim
    · cases (keep_all B q1.1).2.symm.trans (d p1.1).2
    · obtain ⟨u, u0, u1, u2⟩ := p1.2.2.2.2 a; obtain ⟨v, v0, v1, v2⟩ := q1.2.2.2.2 b; have w : thinP u = thinP v := u1.trans (.trans (congrArg (·.getD (thinP (E := E) (#[], [], 0))) e1.1) v1.symm)
      have e2 := Prod.mk.inj (Prod.mk.inj e1.2).2; refine ⟨(if_pos (Option.isSome_iff_ne_none.2 p1.2.2.1)).trans (if_pos (Option.isSome_iff_ne_none.2 q1.2.2.1)).symm, u2.trans (.trans ?_ v2.symm)⟩
      rw [w, e2.1, e2.2, locOf, locOf, u0, v0, show u.1 = v.1 from (Prod.mk.inj w).1]
    · exact absurd (c.symm.trans p1.1) q1.2.1
    · cases same_in p1.1 p1.2.1 c; exact (q1.2.elim p1.2.1 (· p1.1)).elim
    · exact absurd (c.trans q1.1) p1.2.1
    · cases same_in p1.1 p1.2.1 c; exact ⟨dv p1.2.2.1 q1.2.2.1, p1.2.2.2 _ _ k'.1 e0.1 e1.2⟩
  hush {_ s t co x} k n l := by
    rcases (step_kinds B (co := L.dn co) (h := { s.2 with out := [] }) k.1 x).2.2 with p | ⟨-, -, -, ⟨i, p⟩, -⟩ | p
    · exact (keep_all B p.1).1
    · simp only [HushGames.loud, n, Option.isNone_none, Bool.true_and, Bool.or_eq_false_iff, Bool.not_eq_false', isEmpty_iff] at l; exact absurd ((congrArg Prod.snd p).symm.trans l.1) (sy_loud B)
    · exact absurd n p.2.1
  once {_ s t co x} k := by
    rcases (step_kinds B (co := L.dn co) (h := { s.2 with out := [] }) k.1 x).2.2 with p | p | p
    · exact ⟨fun _ => (keep_all B p.1).2, fun u => mt p.1.cold.1 (u.resolve_right (by rw [(keep_all B p.1).2]; nofun))⟩
    · exact ⟨fun u => absurd p.2.1 u, fun _ => p.2.2.1⟩
    · have l : HushGames.loud s x (L.prog.step s t co x) = false := by simp [HushGames.loud, p.2.1]
      exact ⟨fun _ => l, fun u => mt p.2.2.1.1 (u.resolve_right (by rw [l]; nofun))⟩
/-- one owner, group and birthday: one set of keys; a View bears its keys' tag -/
def One (C : L.prog.St → Prop) : Prop := ∀ x, C x → ∀ k ∈ x.2.s.core, k.v.tag = (L.fn x.1).tag k.k ∧ ∀ y, C y → ∀ j ∈ y.2.s.core, k.k = j.k
include B
theorem stay {C} (o : One C) {g s p d t} (h : HushGames.Hist C g s p d t) : HushGames.Hist (Stay (L := L)) g s p d t ∧ C s ∧ (s.1.grp, s.1.born) = g ∧
    ∀ f ∈ s.2.fs, f.1 = g ∧ f.2.2.1.tag = (L.fn0 g.1 g.2).tag f.2.1 ∧ ∃ x, C x ∧ ∃ k ∈ x.2.s.core, k.k = f.2.1 := by
  have st {s : L.prog.St} (c : C s) (e : (s.1.grp, s.1.born) = g) (z : ∀ f ∈ s.2.fs, f.1 = g ∧ f.2.2.1.tag = (L.fn0 g.1 g.2).tag f.2.1 ∧ ∃ x, C x ∧ ∃ k ∈ x.2.s.core, k.k = f.2.1) : Stay s := fun k m f u => by
    obtain ⟨j, n, rfl⟩ := Option.map_eq_some_iff.1 m; obtain ⟨a, b, x, y, i, v, q⟩ := z f u; have := q.symm.trans ((o x y i v).2 s c j n); subst e; exact ⟨congrArg _ this, a, this ▸ b⟩
  induction h with
  | new a c =>
    subst a; suffices z : _ from ⟨.new rfl (st c rfl z), c, rfl, z⟩
    erw [(boot_keep B ..).2.2]; nofun
  | @load s _ _ _ _ _ _ _ _ _ _ a c i =>
    subst a; suffices z : _ from ⟨.load i.1 rfl (st c rfl z), c, rfl, z⟩
    erw [(boot_keep B ..).2.2]; simp only [Link.prog, State.disk]; cases e : s.2.s.core; exact i.2.2.2
    intro f m; cases mem_singleton.1 m; exact ⟨i.2.2.1, i.2.2.1 ▸ (o s i.2.1 _ e).1, s, i.2.1, _, e, rfl⟩
  | @tok s _ _ _ co x _ _ _ a k c i => subst a; have z := (step_kinds B (co := L.dn co) (h := { s.2 with out := [] }) (i.1.ok (blind B)).1.1 x).2.1 ▸ i.2.2.2; exact ⟨.tok i.1 rfl k (st c i.2.2.1 z), c, i.2.2.1, z⟩
  | @hush s _ _ _ co x _ _ a k l c i => subst a; have z := (step_kinds B (co := L.dn co) (h := { s.2 with out := [] }) (i.1.ok (blind B)).1.1 x).2.1 ▸ i.2.2.2; exact ⟨.hush i.1 rfl k l (st c i.2.2.1 z), c, i.2.2.1, z⟩
  | wait _ a i => exact ⟨.wait i.1 a, i.2⟩
/-- QUIET, servers' clause, wherever TW holds (play_tw; feed_tw, move_tw inside a move) -/
theorem servers {G} {w : HushGames.World L.prog} (p : HushGames.TW G w) (c : ∀ o, One (HushGames.Clean w o)) :
    (∀ a ∈ w.snaps, ∀ b ∈ w.snaps, (a.ln.mix || a.ln.edit) = false → (b.ln.mix || b.ln.edit) = false → a.ln.pub = b.ln.pub → a.ln.said = b.ln.said) ∧
    ∀ h ∈ w.hosts, h.began = true → ∀ co x, HushGames.loud h.st x (L.prog.step h.st w.now co x) = false := HushGames.servers_quiet (blind B) p fun h => (stay B (c _) h).1
end LedgerRules.ConsentProgram
#print axioms LedgerRules.ConsentProgram.servers
