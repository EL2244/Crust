import WalletProgram.EqualPicksIdle
import WalletProgram.EqualPicksEngine
/-! The engine of a clean streaming host holds the true chain of the host's tip. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Chain Cfg Net Play)
section
variable {E : Env} {c : Ctx E} {s : State E}
def Tied (s : State E) (t : E.I) : Prop := s.synced = true → ∀ p ∈ s.pub.2, p.2.2 ≠ 0 → p.1.back?.getD E.gen = t
theorem step_tied (st : E.stream = true) {i} (n : (∀ f h b l, i ≠ .feed f h b l) ∧ i ≠ .user .rescan ∧ ∀ v, i ≠ .user (.server v)) : let r := step c s i
    (∀ t, Tied r.1 t) ∨ syncs r.2 = [] ∧ ∀ t, Tied s t → Tied r.1 t := by
  obtain ⟨_, o, e, -⟩ := step_beat (c := c) (s := s) (i := i); have sy : (step c s i).1.synced = (act c (wk c s) i).1.synced := by rw [e]
  unfold Tied; dsimp only; rw [sy, (step_eq i).1, (step_eq i).2, show wakeUp c s = wk c s from rfl]
  have w (t) (h : Tied s t) : Tied (wk c s) t := by
    unfold wk; split; rotate_left; exact h
    intro y p u z; simp only [State.pub, Option.map_map] at u; obtain ⟨k, v, rfl⟩ := Option.map_eq_some_iff.1 u; dsimp only [Function.comp] at z ⊢; split at z; exact absurd rfl z; rw [if_neg ‹_›]; exact h y _ (Option.mem_map_of_mem _ v) z
  generalize wk c s = u at w; cases o : u.core
  · refine .inl fun _ _ p m z => ?_; rcases (act_cold (c := c) o n.2.2 n.2.1).2.2 with ⟨a, -⟩ | ⟨-, k, a, -⟩ <;> simp only [State.pub, a] at m <;> cases m; exact absurd rfl z
  cases l : i.loud
  · have m := act_mute (c := c) (s := u) (by simp [o]) l; obtain ⟨_, _, _, _, y, _, f, ⟨-, z, -⟩, -⟩ := act_misc (c := c) (s := u) i
    rw [m.pub, show (act c u i).1.synced = y from congrArg (·.2.2.2.2.2.2) f.1, z.resolve_right (·.elim (by cases i <;> simp_all [In.loud, In.chain]) n.2.1)]; exact .inr ⟨m.2, w⟩
  · unfold In.loud at l; split at l <;> first | exact absurd rfl (n.1 _ _ _ _) | (simp only [act, st, o]; exact .inr ⟨rfl, w⟩) | simp_all
theorem feed_tied {f h b l} : let r := step c s (.feed f h b l); syncs r.2 = [] ∧ Tied r.1 (E.hd h).1 := by
  obtain ⟨_, o, e, -⟩ := step_beat (c := c) (s := s) (i := .feed f h b l); refine ⟨(step_eq _).2.trans act_feed.1, ?_⟩; rw [e]; show Tied (act ..).1 _; generalize wk c s = u
  unfold act; dsimp only; split; exact nofun
  rename_i k z; obtain ⟨_, -, z⟩ := Option.bind_eq_some_iff.1 z; obtain ⟨_, -, z⟩ := Option.bind_eq_some_iff.1 z; obtain ⟨-, -, _, m, t, -⟩ := adopt_tip z nofun; cases mem_singleton.1 m
  intro _ p m _; dsimp only [R.then] at m; rw [tend_mute.pub] at m; cases m; exact t
end
variable {N : Net} {E : Env} {L : Link N E} {U : Univ L.prog} {B : LawB L} (Y : LawEn U B) (st : E.stream = true) {g : Cfg N} {h : Host L g} {now co a}
def EI (h : Host L g) : Prop := Y.Gd (B.ε h.e) ∧ Tied h.s (Y.top (B.ε h.e))
variable {Y}
theorem run_ev (B : LawB L) (i) : let r := step (cx h now co a) h.s i; let y := h.run now co a i; (∀ t, Tied r.1 t → Tied y.s t) ∧ B.ε y.e = ((syncs r.2).foldl (sy B now) (h.ev B)).1 := by
  have e := emits_ev B (co := co) (a := a) (step (cx h now co a) h.s i).2 (h := { h with s := (step (cx h now co a) h.s i).1 }) step_seen
  refine ⟨fun t => ?_, congrArg (·.1) e.2⟩; unfold Tied; rw [show (h.run now co a i).s.synced = _ from (congrArg (·.2.2.2.2.2.2) (run_misc (h := h) (now := now) (co := co) (a := a) (i := i)).1 :), show (h.run now co a i).s.pub = _ from congrArg (·.1.1) e.1]; exact id
include Y st
theorem EI.run (k : EI Y h) {i} (n : (∀ f h b l, i ≠ .feed f h b l) ∧ i ≠ .user .rescan ∧ ∀ v, i ≠ .user (.server v) := by exact ⟨nofun, nofun, nofun⟩) : EI Y (h.run now co a i) := by
  obtain ⟨p, q⟩ := run_ev (h := h) (now := now) (co := co) (a := a) B i; unfold EI; rw [q]
  refine ⟨fold_ind (Q := fun x : B.Ep × _ => Y.Gd x.1) (fun x y _ t => by unfold sy; rw [if_pos st]; exact (Y.lane _ _ none (Y.start _ _ _ t) nofun).1) k.1, p _ ?_⟩
  rcases step_tied (E := L.env g) st n with t | ⟨e, t⟩; exact t _; rw [e]; exact t _ k.2
omit st in
theorem EI.lane (k : EI Y h) {m} (t : ∀ u ∈ m, TrueM U u) : EI Y (h.lane now co m) := by
  have l := Y.lane _ now m k.1 t; rw [← B.ln] at l; unfold Host.lane; dsimp only at l ⊢; generalize (L.lane h.e now m).2.2.length = n; generalize hx : Host.put _ _ = x
  have i : B.ε x.e = B.ε (L.lane h.e now m).1 ∧ Tied x.s (Y.top (B.ε h.e)) := hx ▸ ⟨rfl, k.2⟩
  clear hx; generalize Y.top (B.ε h.e) = u at l i; generalize (L.lane h.e now m).2.2 = q at l; generalize 0 = j
  induction q generalizing x u j with
  | nil => unfold EI; rw [zipIdx_nil, foldl_nil, i.1, ← l.2]; exact ⟨l.1, i.2⟩
  | cons z q ih =>
    obtain ⟨p, r⟩ := run_ev (h := x) (now := now) (co := co) (a := (L.ora · x.hs [] [])) B (.feed z.1 z.2.1 z.2.2.1 (z.2.2.2 && j + 1 = n)); rw [feed_tied.1] at r
    exact ih _ (E.hd z.2.1).1 ⟨r.trans i.1, p _ feed_tied.2⟩ ⟨l.1, by rw [← l.2, getLast?_cons]; cases q.getLast? <;> rfl⟩ _
attribute [local irreducible] Host.run Host.lane in
theorem EI.stp (k : EI Y h) {x} (t : ∀ s hs pf m, x = .net s hs pf (.eng m) → TrueM U (hs, m)) : EI Y (h.step now co x) := by
  unfold Host.step; dsimp only; split
  all_goals first | exact k.run st | exact k | exact fold_ind (fun _ _ _ q => q.run st) k | exact k.lane (by rintro _ ⟨⟩; exact t _ _ _ _ rfl) | exact (k.lane (m := none) nofun).run st | skip
  · split; rotate_left; exact k
    generalize h1 : foldl _ _ _ = x; have k1 : EI Y x := h1 ▸ fold_ind (fun _ _ _ q => q.run st) (by exact k)
    generalize h2 : x.run _ _ _ _ = y; have k2 : EI Y y := h2 ▸ k1.run st (by cases find? _ _ <;> exact ⟨nofun, nofun, nofun⟩)
    split; exact (k2.run st).run st; exact k2
  · cases Option.bind _ _; exact k; exact EI.run st (by exact k)
  · cases h.s.core; exact k; exact k.run st
omit st in
theorem EI.boot {g fs ad r} (k : Y.Gd (B.ε (L.boot g.born ad))) : EI Y (L.prog.boot g fs ad r).1.2 := by
  have e := (boot_keep B g fs ad r).2.1; simp only [Host.ψ, Host.ev, Prod.mk.injEq] at e; refine ⟨e.2.2.1 ▸ k, fun _ p u => ?_⟩; exact nomatch (congrArg (Option.map _) u).symm.trans e.1
theorem LawEn.law {S : Read (N := N) (E := E)} {G} (Λ : Laws L S U G) (q : Plug S U G) (f : G.wf = true) : LawE U G := by
  have a {e t} : Eng U G e t → Y.Gd (B.ε e) ∧ L.up (Y.top (B.ε e)) = t := fun ⟨z, p, s, m, x, y, e1, sy, k, u, tm, tp⟩ => by
    have r := Plug.rest Λ (p := q) f p
    have := HushGames.clean_ind (P := L.prog) (Φ := fun s => EI Y s.2) (T := fun y => ∃ b c, U.ch (b :: c) ∧ N.hdr b = y) (fun _ _ _ => .boot (Y.new _)) (fun _ _ _ _ k => .boot (by erw [B.bt]; exact Y.boot _ _ k.1))
      (fun _ _ _ _ k t => EI.stp st (by exact k) fun _ _ _ _ e => (t _ _ _ _ e).symm) p (fun s m y u => let ⟨_, j, _⟩ := r.hosts s (.inl m); let ⟨b, c, d, e⟩ := j.own.heard y u; ⟨b, c, (p.winv f).ch _ d, e⟩) s m x y
    obtain ⟨k0, ck, rfl⟩ := Option.map_eq_some_iff.1 u; exact e1 ▸ ⟨this.1, this.2 sy _ (Option.mem_map_of_mem _ ck) tm ▸ tp⟩
  exact fun {_ _ _} x y => Y.park _ _ (a x).1 (a y).1 (up_inj Λ ((a x).2.trans (a y).2.symm))
omit Y st in
/-- an archive host parks nothing -/
theorem LawE.full {G} (n : ∀ a a', E.parked a = E.parked a') : LawE U G := fun _ _ _ _ => n _ _
end LedgerRules.ConsentProgram
#print axioms LedgerRules.ConsentProgram.LawEn.law
