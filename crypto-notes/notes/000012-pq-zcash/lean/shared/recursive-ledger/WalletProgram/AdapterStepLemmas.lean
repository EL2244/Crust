import WalletProgram.ReleaseFees
import WalletProgram.LineShapes
import WalletProgram.ServerBlindness
/-! The adapter's step: no release and newly built files, or releases at the last View. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
variable {N : HushGames.Net} {E : Env} {L : Link N E} (Φ : LawF E) {g : HushGames.Cfg N}
def LawF.at (g : HushGames.Cfg N) : LawF (L.env g) := ⟨Φ.f0, Φ.rigid, Φ.fee, Φ.aim⟩
theorem rep_at {p} : ∀ l, rep (Φ.at (L := L) g) p l = rep Φ p l | [] => rfl | v :: l => congrArg (some <| nxt Φ p v ·) (rep_at l)
theorem fil_at {γ q} : Fil (Φ.at (L := L) g) γ q ↔ Fil Φ γ q := by unfold Fil; rw [rep_at]; rfl
def sends (o : List (GOut L)) : List N.Form := o.filterMap fun | .send _ f => some f | _ => none
def Host.ef (h : Host L g) : List (Id E) := if h.s.core.isNone then h.fs.flatMap (·.2.2.2.1.map idOf) else h.s.pl
variable (γ : E.I → List (Vw E)) in
structure HI (h : Host L g) (now : Nat) : Prop where
  (ok : h.Ok now) (iv : Iv (Φ.at g) γ h.s)
  cold : h.s.core = none → h.s.pend = [] ∧ h.s.held = [] ∧ ∀ f ∈ h.fs, Inj (E := E) (f.2.2.2.1.map idOf) ∧ ∀ q ∈ f.2.2.2.1, Fil Φ γ q
variable {Φ} {γ : E.I → List (Vw E)} {h : Host L g} {now : Nat} {co : E.I} {a : L.Eg → E.A}
theorem sd (x y : List (GOut L)) : sends (x ++ y) = sends x ++ sends y := filterMap_append
theorem Iv.eq {Φ : LawF E} {s t : State E} (i : Iv Φ γ s) (a : t.pend = s.pend) (b : t.held = s.held) : Iv Φ γ t := (Qt.of i (t := { s with pend := t.pend, held := t.held }) (o := []) rfl (fun _ m => .inl (b ▸ m)) a).1 |> fun j => ⟨j.1, j.2, j.3⟩
theorem emit_sd (B : LawB L) : ∀ os {h : Host L g}, h.s.seen = now → let y := foldl (Host.emit · now co a) h os
    sends y.out = sends h.out ++ (packs os).map (L.form ·.1) ∧ (h.s.core = none → y.s = h.s) ∧ ∀ Ψ δ, Iv Ψ δ h.s → Iv Ψ δ y.s ∧ y.s.pl = h.s.pl ∧ y.s.vs = h.s.vs
  | [], _, _ => ⟨(append_nil _).symm, fun _ => rfl, fun _ _ i => ⟨i, rfl, rfl⟩⟩
  | o :: os, h, t => by
    have y := emit_sd B os ((congrArg (·.1.2.1) (emit_ev B (co := co) (a := a) t o).1).trans t)
    suffices x : sends (h.emit now co a o).out = sends h.out ++ (packs [o]).map (L.form ·.1) ∧ (h.s.core = none → (h.emit now co a o).s = h.s) ∧ ∀ Ψ δ, Iv Ψ δ h.s → Iv Ψ δ (h.emit now co a o).s ∧ (h.emit now co a o).s.pl = h.s.pl ∧ (h.emit now co a o).s.vs = h.s.vs from
      ⟨by rw [show packs (o :: os) = _ from pa [o] os, map_append, ← append_assoc, ← x.1]; exact y.1, fun n => (y.2.1 (x.2.1 n ▸ n)).trans (x.2.1 n), fun _ _ i => have u := x.2.2 _ _ i; have v := y.2.2 _ _ u.1; ⟨v.1, v.2.1.trans u.2.1, v.2.2.trans u.2.2⟩⟩
    clear y; cases o
    case make j q _ f b rd =>
      simp only [Host.emit]; split; rotate_left; exact ⟨(append_nil _).symm, fun _ => rfl, fun _ _ i => ⟨i, rfl, rfl⟩⟩
      rename_i k o; generalize L.make .. = y; refine ⟨(append_nil _).symm, fun n => (nomatch o.symm.trans n), fun _ _ i => ?_⟩; let c : Ctx (L.env g) := ⟨now, now, co, a h.e⟩
      have w := wake_iv (c := c) i (Nat.le_of_eq t); have z := step_sg (c := c) (s := h.s) (.made j y.1 y.2); have m := made_qt (c := c) (j := j) (w := y.1) (kp := y.2) w.1
      exact ⟨m.1.eq z.1 z.2.1, (congrArg (map idOf) z.1).trans (m.2.1.trans w.2.1), z.2.2.1.trans (m.2.2.1.trans w.2.2.1)⟩
    case bal v _ => cases v <;> refine ⟨?_, fun _ => rfl, fun _ _ i => ⟨i, rfl, rfl⟩⟩; exact (append_nil _).symm; exact (sd ..).trans (by cases h.s.core <;> rfl)
    all_goals simp only [Host.emit]; (try split) <;> refine ⟨?_, fun _ => by first | rfl | trivial, fun _ _ i => ⟨i, by first | exact ⟨rfl, rfl⟩ | trivial⟩⟩
    all_goals first | exact (append_nil _).symm | exact sd .. | refine (sd ..).trans (congrArg _ (filterMap_eq_nil_iff.2 fun x m => ?_))
    all_goals first | (obtain ⟨_, -, rfl⟩ := mem_map.1 m; rfl) | (obtain ⟨_, -, m⟩ := Option.bind_eq_some_iff.1 (Option.mem_toList.1 m); obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 m; rfl)
def In.own : In E → Prop | .user (.server _) | .user .rescan => False | _ => True
theorem act_fr {c : Ctx E} {u : State E} {i} (n : In.own i) : let r := act c u i; r.1.seen = u.seen ∧ r.1.srv = u.srv ∧ (r.1.core = none → u.core = none ∧ r.1.load = u.load) := by
  cases o : u.core
  · have z := act_cold (c := c) (i := i) o (fun _ e => by cases e; exact n) fun e => by cases e; exact n
    exact ⟨z.2.1, z.1, fun e => ⟨rfl, (z.2.2.resolve_right fun ⟨_, _, y, _⟩ => nomatch e.symm.trans y).2.1⟩⟩
  cases l : In.loud i
  · have m := act_mute (c := c) (s := u) (by rw [o]; rfl) l; exact ⟨m.seen, congrArg Prod.fst m.pub, fun e => nomatch o.symm.trans ((pub_none m.pub).1 e)⟩
  cases i <;> try cases l
  · rename_i x; cases x <;> first | cases l | cases n
    all_goals cases n
  · simp only [act]; split <;> exact ⟨rfl, rfl, fun e => nomatch o.symm.trans e⟩
  · rename_i f b t; have z := (act_blocks (c := c) (s := u) (f := f) (bs := b) (top := t)).1; simp only [State.pub, Prod.mk.injEq, o] at z; exact ⟨z.2, z.1.1, fun e => by simp [e] at z⟩
  · rename_i f x b t; have z := act_feed (c := c) (s := u) (f := f) (h := x) (b := b) (l := t); exact ⟨z.2.2.1, z.2.1, fun e => by simp [State.pub, e, o] at z⟩
variable (B : LawB L)
include B
/-- one run, from what act does -/
theorem run_iv (k : HI Φ γ h now) {i} (n : In.own i) : let c : Ctx (L.env g) := ⟨now, now, co, a h.e⟩; ∃ u, (Iv (Φ.at g) γ u ∧ u.pl = h.s.pl ∧ u.vs = h.s.vs ∧ u.core.map (·.k) = h.s.core.map (·.k)) ∧ (u.load = h.s.load ∧ u.pub = h.s.pub) ∧ (h.s.held = [] → u.held = []) ∧
    let r := act c u i; let y := h.run now co a i; y.Ok now ∧ y.fs = h.fs ∧ sends y.out = sends h.out ++ (packs r.2).map (L.form ·.1) ∧ (y.s.core.map (·.k) = r.1.core.map (·.k) ∧ y.s.pub = r.1.pub) ∧
      (r.1.core = none → y.s.pend = r.1.pend ∧ y.s.held = r.1.held) ∧ ∀ Ψ δ, Iv Ψ δ r.1 → Iv Ψ δ y.s ∧ y.s.pl = r.1.pl ∧ y.s.vs = r.1.vs := by
  intro c; have f := step_fr (c := c) (s := h.s) i; have z := step_sg (c := c) (s := h.s) i; have t := f.1.trans ((act_fr n).1.trans f.2.2.1)
  have m := emit_sd (co := co) (a := a) B (step c h.s i).2 (h := { h with s := (step c h.s i).1 }) t; have e := (emits_ev B (co := co) (a := a) (step c h.s i).2 (h := { h with s := (step c h.s i).1 }) t).1
  obtain ⟨u, -, -, o⟩ := run_of B (co := co) (a := a) k.ok i; have o := o (act_fr n).1 (act_fr n).2.1 (act_fr n).2.2
  refine ⟨wakeUp c h.s, wake_iv k.iv k.ok.1, ⟨f.2.2.2.1, wake_pub k.ok.1⟩, fun e => by unfold wakeUp; split; rfl; exact e, o.1, o.2.2.1, z.2.2.2.1 ▸ m.1, ⟨f.2.2.2.2 ▸ congrArg (·.1.2.2) e, (congrArg (·.1.1) e).trans (step_eq i).1⟩, fun n => ?_, fun _ _ j => ?_⟩
  · erw [m.2.1 (f.2.2.2.2.trans n)]; exact ⟨z.1, z.2.1⟩
  · have v := m.2.2 _ _ (j.eq z.1 z.2.1); exact ⟨v.1, v.2.1.trans (congrArg (map idOf) z.1), v.2.2.trans z.2.2.1⟩
omit B
variable (Φ γ) in
/-- no release; new files are B -/
def GR (now : Nat) (h y : Host L g) (B : Id E → Prop) : Prop := sends y.out = sends h.out ∧ (∀ k ∈ h.s.core, (y.s.vs, y.s.pub) = (h.s.vs, h.s.pub) ∧ y.s.core.map (·.k) = some k.k) ∧ (∀ p ∈ y.ef, p ∈ h.ef ∨ B p) ∧
  ((∀ p ∈ y.ef, p ∉ h.ef → Φ.rigid p.2.2 ∨ γ (E.txid p.2.2) = []) → HI Φ γ y now)
theorem ef_warm {k} (o : h.s.core.map (·.k) = some k) : h.ef = h.s.pl := by unfold Host.ef; cases e : h.s.core <;> simp_all
theorem GR.hi {y} (r : GR Φ γ now h y fun _ => False) : HI Φ γ y now := r.2.2.2 fun p m n => absurd ((r.2.2.1 p m).resolve_right id) n
theorem GR.refl (k : HI Φ γ h now) {B} : GR Φ γ now h h B := ⟨rfl, fun _ o => ⟨rfl, congrArg _ o⟩, fun _ => .inl, fun _ => k⟩
theorem GR.imp {y B B'} (r : GR Φ γ now h y B) (f : ∀ p ∈ y.ef, B p → B' p) : GR Φ γ now h y B' := ⟨r.1, r.2.1, fun p m => (r.2.2.1 p m).imp_right (f p m), r.2.2.2⟩
theorem GR.trans {x y B} (r : GR Φ γ now h x fun _ => False) (e : h.ef ⊆ x.ef) (t : GR Φ γ now x y B) : GR Φ γ now h y B :=
  ⟨t.1.trans r.1, fun k o => let ⟨j, u, v⟩ := Option.map_eq_some_iff.1 (r.2.1 k o).2; ⟨(t.2.1 j u).1.trans (r.2.1 k o).1, v ▸ (t.2.1 j u).2⟩,
    fun p m => (t.2.2.1 p m).imp_left fun m => (r.2.2.1 p m).resolve_right id, fun n => t.2.2.2 fun p m u => n p m (u <| e ·)⟩
/-- due at a tip of this life, with a txid that no kept file has -/
def Frs (h : Host L g) (k : St (L.env g).sys) (p : Id E) : Prop := (h.s.synced = true ∧ k.time ≠ 0) ∧ (∃ q, idOf q = p ∧ k.v.due q = true) ∧ ∀ a ∈ h.ef, E.txid a.2.2 ≠ E.txid p.2.2
/-- built at the View held, for the act said -/
def NewH (h : Host L g) (i : In (L.env g)) (p : Id E) : Prop := ∃ k ∈ h.s.core, Frs h k p ∧ ∃ x a ins pl co, p.2.1 = E.aid x ∧ (L.fn g).build a k.k k.v.chain x ins pl co = some p.2.2 ∧
  ((∃ y, i = .user (.pay y) ∧ (x = y ∨ ∃ q, x = E.same q y)) ∨ ∃ j q f, i = .user (.go .redo j) ∧ E.redo q f = some x)
include B
theorem run_cold (k : HI Φ γ h now) (o : h.s.core = none) {i} (n : In.own i) : let y := h.run now co a i; GR Φ γ now h y (fun _ => False) ∧ ((∀ m d, i ≠ .card m d) → y.s.core = none ∧ y.ef = h.ef) := by
  obtain ⟨u, ⟨-, p, -, ky⟩, ⟨ld, -⟩, hd, ok, fs, s, ⟨yk, -⟩, cl, iv⟩ := run_iv B (co := co) (a := a) k n; have c := k.cold o; rw [o] at ky
  obtain ⟨x, y, z⟩ := act_bare (E := L.env g) (c := ⟨now, now, co, a h.e⟩) (x := i) (Option.map_eq_none_iff.1 ky) (map_eq_nil_iff.1 (p.trans (congrArg (map idOf) c.1))) (hd c.2.1); rw [x] at s; have s := s.trans (append_nil _)
  obtain ⟨z1, z2, -⟩ | ⟨z1, cd, j, z2⟩ := z
  · rw [z1] at yk; have yk := Option.map_eq_none_iff.1 yk; have e : (h.run now co a i).ef = h.ef := by simp only [Host.ef, yk, o, fs]; rfl
    have p := (cl z1).1.trans z2; have q := (cl z1).2.trans y
    exact ⟨⟨s, o ▸ nofun, fun _ m => .inl (e ▸ m), fun _ => ⟨ok, ⟨by rw [State.pl, p]; nofun, p ▸ nofun, q ▸ nofun⟩, fun _ => ⟨p, q, fs ▸ c.2.2⟩⟩⟩, fun _ => ⟨yk, e⟩⟩
  · obtain ⟨l, l1, l2, l3, z2⟩ : ∃ l : List E.Q, l.map idOf ⊆ h.ef ∧ Inj (E := E) (l.map idOf) ∧ (∀ q ∈ l, Fil Φ γ q) ∧ (act (E := L.env g) ⟨now, now, co, a h.e⟩ u i).1.pend = l.map (shut (E := L.env g)) := by
      rw [ld, k.ok.2.2 o, Link.load] at z2; cases f : find? _ h.fs <;> rw [f] at z2; exact ⟨[], nil_subset _, nofun, nofun, z2⟩
      have m := mem_of_find?_eq_some f; exact ⟨_, fun _ t => by simp only [Host.ef, o]; exact mem_flatMap.2 ⟨_, m, t⟩, (c.2.2 _ m).1, (c.2.2 _ m).2, z2⟩
    obtain ⟨j, e⟩ := Iv.map (s := { u with pend := l, held := [] }) (Φ := Φ.at g) ⟨l2, fun q m => (fil_at Φ).2 (l3 q m), nofun⟩ shut_fil z2 (by rw [y]; exact nil_subset _); obtain ⟨w, z1⟩ := Option.ne_none_iff_exists'.1 z1; rw [z1] at yk
    exact ⟨⟨s, o ▸ nofun, fun _ m => .inl (l1 (by rw [ef_warm yk, (iv _ _ j).2.1, e] at m; exact m)), fun _ => ⟨ok, (iv _ _ j).1, fun e => by rw [e] at yk; cases yk⟩⟩, fun n => let ⟨_, _, e⟩ := cd; absurd e (n _ _)⟩
theorem run_grow (k : HI Φ γ h now) {i} (n : In.own i) (l : In.tm i = false) : let y := h.run now co a i; GR Φ γ now h y (NewH h i) ∧ ((∀ m d, i ≠ .card m d) → h.ef ⊆ y.ef) := by
  cases o : h.s.core; exact have z := run_cold B k o n; ⟨z.1.imp fun _ _ => nofun, fun n => (z.2 n).2 ▸ fun _ => id⟩
  obtain ⟨u, ⟨j, p, v, ky⟩, ⟨-, up⟩, -, ok, -, s, ⟨yk, yp⟩, -, iv⟩ := run_iv B (co := co) (a := a) k n; rw [o] at ky; obtain ⟨k0, uo, k1⟩ := Option.map_eq_some_iff.1 ky
  have gr := fun {Ψ δ} (j : Iv Ψ δ u) => act_grow (E := L.env g) (c := ⟨now, now, co, a h.e⟩) j (by rw [uo]; rfl) l (fun e => by cases e; exact n); have G := gr j
  have e := (iv _ _ ((gr (Ψ := ⟨Φ.f0, fun _ => True, Φ.fee, fun _ => .inl trivial⟩) (δ := fun _ => []) ⟨j.1, fun _ _ => .inl trivial, fun x m => have z := j.3 x m; ⟨z.1, z.2.1, z.2.2.1, .inl trivial⟩⟩).2.2.2.2 fun _ _ _ => .inr rfl)).2
  have rk : (act (E := L.env g) ⟨now, now, co, a h.e⟩ u i).1.fr = u.fr := by
    cases t : In.loud i; exact (act_mute (by rw [uo]; rfl) t).1
    cases i <;> first | cases t | skip
    all_goals first | cases l | skip
    · rename_i x; cases x <;> first | cases t | cases n
      all_goals cases n
    · simp only [act]; split <;> rfl
  have yk := yk.trans ((congrArg (·.2.2) rk).trans ky); rw [G.2.2.1] at s; simp only [GR, ef_warm yk, ef_warm (congrArg _ o), e.1, ← p]
  refine ⟨⟨s.trans (append_nil _), fun _ t => by cases o.symm.trans t; exact ⟨Prod.ext (e.2.trans (G.1.trans v)) (yp.trans ((congrArg (·.1) rk).trans up)), yk⟩, fun q m => (G.2.2.2.1 q m).imp_right ?_, fun w => ⟨ok, (iv _ _ (G.2.2.2.2 w)).1, fun t => by rw [t] at yk; cases yk⟩⟩, fun _ => G.2.1⟩
  rintro ⟨k2, t, x, ⟨b0, b1, ins, pl, b2⟩, z⟩; cases uo.symm.trans (on_core t); have vv := congrArg Prod.fst v; simp only [State.vs, uo, o, Option.map_some, Option.some.injEq] at vv; rw [k1, vv] at b2; rw [vv, p] at b0
  have t := (Option.filter_eq_some_iff.1 t).2; simp only [St.fresh, Bool.and_eq_true, decide_eq_true_eq] at t; simp only [State.pub, uo, o, Option.map_some, Prod.mk.injEq, Option.some.injEq] at up
  exact ⟨_, o, ⟨⟨(congrArg Prod.snd v).symm.trans t.1.2, up.2.2.2 ▸ t.1.1.1.1⟩, b0.1, ef_warm (congrArg _ o) ▸ b0.2⟩, x, _, ins, pl, _, b1, b2, z.imp (fun ⟨y, e, z⟩ => ⟨y, e, z.imp_right fun ⟨_, _, _, z⟩ => ⟨_, z⟩⟩) fun ⟨_, _, _, z⟩ => ⟨_, _, _, z⟩⟩
omit B
variable {vf : View (L.env g).sys}
variable (Φ γ vf) in
/-- no new file; releases at the View vf -/
def FR (now : Nat) (h y : Host L g) : Prop := ∃ pk, sends y.out = sends h.out ++ pk.map (L.form ·.1) ∧ y.ef ⊆ h.ef ∧ HI Φ (aft (E := L.env g) γ vf pk) y now ∧ Outs (Φ.at g) vf h.ef γ pk
theorem FR.trans {x y} (r : FR Φ γ vf now h x) (t : ∀ δ, HI Φ δ x now → FR Φ δ vf now x y) : FR Φ γ vf now h y :=
  let ⟨p, a, b, c, d⟩ := r; let ⟨q, e, f, i, j⟩ := t _ c; ⟨p ++ q, by rw [e, a, map_append, append_assoc], f.trans b, by rw [aft, foldl_append]; exact i, outs_app d (Outs.mono (E := L.env g) b j)⟩
include B
theorem run_fall (k : HI Φ γ h now) {i} (l : In.tm i = true) : let y := h.run now co a i
    (Hv vf y.s → FR Φ γ vf now h y) ∧ (i = .wake → Hv vf y.s → Hv vf h.s) ∧ ∀ f x b, i = .feed f x b false → Hv vf y.s := by
  have n : In.own i := by cases i <;> first | trivial | cases l
  cases o : h.s.core
  · have z := run_cold B (co := co) (a := a) k o n; have c := z.2 fun _ _ e => by cases e; cases l
    exact ⟨fun _ => ⟨[], z.1.1.trans (append_nil _).symm, c.2 ▸ fun _ => id, z.1.hi, trivial⟩, fun _ _ => by simp [Hv, State.vs, o], fun _ _ _ _ => by simp [Hv, State.vs, c.1]⟩
  obtain ⟨u, ⟨j, p, v, ky⟩, -, -, ok, -, s, ⟨yk, -⟩, -, iv⟩ := run_iv B (co := co) (a := a) k n; rw [o] at ky
  have e := (iv _ _ (act_fall (vf := (act (E := L.env g) ⟨now, now, co, a h.e⟩ u i).1.vs.1.getD vf) j l fun _ t _ => by rw [t]; rfl).2.1).2
  obtain ⟨w, z⟩ := Option.ne_none_iff_exists'.1 fun t => by rw [((act_fr (E := L.env g) (c := ⟨now, now, co, a h.e⟩) (u := u) n).2.2 t).1] at ky; cases ky
  rw [z] at yk; simp only [Hv, e.2]; refine ⟨fun t => ?_, fun t => by cases t; erw [fires_vs vf j, v]; exact id, fun _ _ _ t _ _ y => by cases t; cases (feed_off j).symm.trans y⟩
  have F := act_fall j l t; simp only [FR, ef_warm yk, ef_warm (congrArg _ o), e.1, ← p]; exact ⟨_, s, F.1, ⟨ok, (iv _ _ F.2.1).1, fun t => by rw [t] at yk; cases yk⟩, F.2.2.mono F.1⟩
attribute [local irreducible] Host.run
theorem feeds_fall {n} : ∀ (l : List (Nat × E.Hx × E.Raw × Bool)) k {h : Host L g} {γ}, k + l.length = n → HI Φ γ h now →
    let y := (l.zipIdx k).foldl (fun (h : Host L g) (x, j) => h.run now co (L.ora · h.hs [] []) (.feed x.1 x.2.1 x.2.2.1 (x.2.2.2 && j + 1 = n))) h; Hv vf y.s → FR Φ γ vf now h y
  | [], _, _, _, _, i => fun _ => ⟨[], (append_nil _).symm, fun _ => id, i, trivial⟩
  | [_], _, _, _, _, i => (run_fall B i rfl).1
  | _ :: b :: l, k, _, _, e, i => fun v => ((run_fall B i rfl).1 ((run_fall B i rfl).2.2 _ _ _ (by rw [decide_eq_false (by simp at e; omega), Bool.and_false]))).trans fun _ j => feeds_fall (b :: l) (k + 1) (by simp at e ⊢; omega) j v
theorem lane_fall (k : HI Φ γ h now) {m} (v : Hv vf (h.lane now co m).s) : FR Φ γ vf now h (h.lane now co m) := by
  obtain ⟨p, a, b⟩ := feeds_fall B (γ := γ) _ 0 (Nat.zero_add _) (h := Host.put { h with e := _, hs := _ } _) ⟨k.1, k.2, k.3⟩ v
  exact ⟨p, a.trans (congrArg (· ++ _) ((sd ..).trans ((congrArg _ (filterMap_eq_nil_iff.2 fun x m => by obtain ⟨_, -, rfl⟩ := mem_map.1 m; rfl)).trans (append_nil _)))), b⟩
attribute [local irreducible] Host.lane
theorem run_g0 (k : HI Φ γ h now) {i Q} (n : In.own i := by trivial) (l : In.tm i = false := by rfl) (p : ∀ y, i ≠ .user (.pay y) := by nofun) (q : ∀ j, i ≠ .user (.go .redo j) := by nofun) : GR Φ γ now h (h.run now co a i) Q :=
  (run_grow B k n l).1.imp fun _ _ ⟨_, _, _, _, _, _, _, _, _, _, z⟩ => z.elim (fun ⟨_, e, _⟩ => absurd e (p _)) fun ⟨_, _, _, e, _⟩ => absurd e (q _)
theorem runs_g0 {α} {f : α → User (L.env g)} (n : ∀ x, (∃ j, f x = .lost j) ∨ ∃ j, f x = .drop j) : ∀ (l : List α) {h : Host L g}, HI Φ γ h now →
    let y := l.foldl (fun h x => h.run now co a (.user (f x))) h; GR Φ γ now h y (fun _ => False) ∧ h.ef ⊆ y.ef
  | [], _, k => ⟨.refl k, fun _ => id⟩
  | x :: l, h, k => by
    have p : GR Φ γ now h (h.run now co a (.user (f x))) (fun _ => False) ∧ h.ef ⊆ (h.run now co a (.user (f x))).ef := by
      rcases n x with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> exact ⟨run_g0 B k, (run_grow B k (by trivial) (by rfl)).2 nofun⟩
    exact have q := runs_g0 n l p.1.hi; ⟨p.1.trans p.2 q.1, p.2.trans q.2⟩
omit B
variable (L) in
/-- p is built at length n for the payment y as act i says it, or on the inputs of an earlier file -/
def Bt (i : Nat) (y : HushGames.Pay N.I) (ln lg : Bool) (n : Nat) (p : E.P) : Prop := ∃ k v x0 x g a ch ins pl co, L.act k i y ln lg v = some x0 ∧ (x = x0 ∨ ∃ q, x = E.same q x0) ∧ (L.fn g).build a k ch x ins pl co = some p ∧ ch.length = n
def Pv (p : E.P) (fee an : Nat) (w : E.Wi) : Prop := ∃ g a k ch s f, (L.fn g).prove a k ch p s fee an = some f ∧ E.is w f = true
variable (L Φ) in
structure LawZ : Prop where
  du : ∀ x, L.dn (L.up x) = x
  aid : ∀ {k i y ln lg v x}, L.act k i y ln lg v = some x → E.aid x = L.aid i ∧ ∀ q, E.aid (E.same q x) = L.aid i
  redo : ∀ {q f x g a k ch ins pl co p}, E.redo q f = some x → (L.fn g).build a k ch x ins pl co = some p → Φ.rigid p
  form : ∀ {p fee an w}, Pv (L := L) p fee an w → N.txid (N.tx (L.form w)) = L.up (E.txid p)
  /-- plans of one public class are treated alike and look alike -/
  cls : ∀ {i y ln lg i' y' ln' lg' n p p' fee an w fee' an' w'}, Bt L i y ln lg n p → Bt L i' y' ln' lg' n p' → ¬Φ.rigid p → ¬Φ.rigid p' → Pv (L := L) p fee an w → Pv (L := L) p' fee' an' w' →
    HushGames.nums y ln lg (L.form w) = HushGames.nums y' ln' lg' (L.form w') → nxt Φ p = nxt Φ p' ∧ (fee = fee' → an = an' → N.shape (L.form w) = N.shape (L.form w'))
variable (Z : LawZ L Φ)
def Org (Φ : LawF E) (A : Nat → HushGames.Act N.I → Prop) (n : Nat) (p : Id E) : Prop := Φ.rigid p.2.2 ∨ ∃ i y ln lg v, A i (.pay y ln lg v) ∧ p.2.1 = L.aid i ∧ Bt L i y ln lg n p.2.2
include B Z
theorem step_two (k : HI Φ γ h now) {x A} (hA : ∀ i z u v, x = .act i z u v → A i z) : let y := h.step now co x
    GR Φ γ now h y (fun p => ∃ j ∈ h.s.core, Frs h j p ∧ Org (L := L) Φ A j.v.chain.length p) ∨ ∀ vf, Hv vf y.s → FR Φ γ vf now h y := by
  have pt {B} : GR Φ γ now h (h.put [.say 9]) B := ⟨(sd ..).trans (append_nil _), fun _ o => ⟨rfl, congrArg _ o⟩, fun _ => .inl, fun _ => ⟨k.1, k.2, k.3⟩⟩
  unfold Host.step; dsimp only; split
  all_goals first | exact .inl (run_g0 B k) | exact .inl (.refl k) | exact .inl ((runs_g0 B (fun _ => .inr ⟨_, rfl⟩) _ k).1.imp fun _ _ => nofun) | exact .inr fun _ => (run_fall B k (by rfl)).1 | exact .inr fun _ => lane_fall B k | skip
  · refine .inl ?_; split; rotate_left; exact pt
    rename_i i y ln lg v _ _ _ x0 e; obtain ⟨j, o, e⟩ := Option.bind_eq_some_iff.1 e
    generalize h1 : foldl _ _ _ = b; have k1 : GR Φ γ now h b (fun _ => False) ∧ h.ef ⊆ b.ef := h1 ▸ runs_g0 B (h := { h with via := _ }) (fun _ => .inl ⟨_, rfl⟩) _ ⟨k.1, k.2, k.3⟩
    have nw {b : Host L g} (r : GR Φ γ now h b fun _ => False) (sb : h.ef ⊆ b.ef) {u} (t : u = .pay x0 ∨ ∃ r, u = .go .redo r) {p} (z : NewH b (.user u) p) : (u = .pay x0 → p.2.1 = L.aid i) ∧ ∃ j ∈ h.s.core, Frs h j p ∧ Org (L := L) Φ A j.v.chain.length p := by
      obtain ⟨j', o', fr, x, _, _, _, _, p1, p2, z⟩ := z; obtain ⟨r1, r2⟩ := r.2.1 j o; simp only [State.vs, State.pub, show _ = _ from o', show _ = _ from o, Option.map_some, Option.some.injEq, Prod.mk.injEq] at r1 r2; rw [r1.1.1, r2] at p2
      have fr : Frs h j p := ⟨⟨r1.1.2 ▸ fr.1.1, r1.2.2.2.2 ▸ fr.1.2⟩, r1.1.1 ▸ fr.2.1, fun a m => fr.2.2 a (sb m)⟩
      obtain ⟨_, z, w⟩ | ⟨_, _, _, z, w⟩ := z <;> cases z; rotate_left; exact ⟨nofun, j, o, fr, .inl (Z.redo w p2)⟩
      obtain t | ⟨_, t⟩ := t <;> cases t; have ai : p.2.1 = L.aid i := p1.trans (w.elim (· ▸ (Z.aid e).1) fun ⟨_, w⟩ => w ▸ (Z.aid e).2 _)
      exact ⟨fun _ => ai, j, o, fr, .inr ⟨_, _, _, _, _, hA _ _ _ _ rfl, ai, _, _, _, _, _, _, _, _, _, _, e, w, p2, rfl⟩⟩
    generalize hu : Option.getD _ (User.pay _) = u; have t : u = .pay x0 ∨ ∃ q ∈ b.s.pend, q.aid = L.aid i ∧ u = .go .redo q.rid := by
      subst hu; cases f : find? _ _; exact .inl rfl; exact .inr ⟨_, mem_of_find?_eq_some f, by have := find?_some f; simp_all, rfl⟩
    have t' := t.imp_right fun ⟨_, _, _, z⟩ => Exists.intro (p := fun r => u = User.go .redo r) _ z
    have r := run_grow B (co := co) (a := (L.ora · [] [] [])) k1.1.hi (i := .user u) (by rcases t' with rfl | ⟨_, rfl⟩ <;> trivial) rfl; have r1 := k1.1.trans k1.2 r.1; have r2 := r.2 nofun
    split; rotate_left; exact r1.imp fun _ _ z => (nw k1.1 k1.2 t' z).2
    rename_i c; simp only [Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at c; have e1 := ef_warm (r1.2.1 j o).2
    have no : ∀ p ∈ (b.run now co (L.ora · [] [] []) (.user u)).ef, p.2.1 ≠ L.aid i := fun p m => by obtain ⟨q, m', rfl⟩ := mem_map.1 (e1 ▸ m); exact c.1.2 q m'
    have r3 := r1.imp (B' := fun _ => False) fun p m z => t.elim (fun t => no p m ((nw k1.1 k1.2 t' z).1 t)) fun ⟨q, m, a, _⟩ => no (idOf q) (r2 (by rw [ef_warm (k1.1.2.1 j o).2]; exact mem_map_of_mem m)) a
    have r4 := r3.trans (B := fun _ => False) (k1.2.trans r2) (run_g0 B (co := co) (a := (L.ora · [] [] [])) r3.hi (i := .user (.go .doubt (L.aid i))))
    have s4 := (k1.2.trans r2).trans ((run_grow B (co := co) (a := (L.ora · [] [] [])) r3.hi (i := .user (.go .doubt (L.aid i))) trivial rfl).2 nofun)
    exact (r4.trans s4 (run_grow B r4.hi (by trivial) (by rfl)).1).imp fun _ _ z => (nw r4 s4 (.inl rfl) z).2
  · cases Option.bind _ _; exact .inl pt; exact .inl ((fun j x Q => show GR Φ γ now h _ Q from run_g0 B (co := co) (a := (L.ora · [] [] [])) (h := { h with id := j }) (i := .user (.issue x)) ⟨k.1, k.2, k.3⟩) _ _ _)
  · generalize (fun p => ∃ j ∈ h.s.core, _) = Q; cases h.s.core; exact .inl (.refl k); exact .inl (run_g0 B k (i := .user (.go .oldTip _)))
  · refine .inr fun vf v => ?_; obtain ⟨_, -, -, j, -⟩ := lane_fall B (co := co) (m := none) (vf := (h.lane now co none).s.vs.1.getD vf) k fun _ t _ => by rw [t]; rfl
    exact (lane_fall B k ((run_fall B j (i := .wake) rfl).2.1 rfl v)).trans fun _ j => (run_fall B j (i := .wake) rfl).1 v
end LedgerRules.ConsentProgram
