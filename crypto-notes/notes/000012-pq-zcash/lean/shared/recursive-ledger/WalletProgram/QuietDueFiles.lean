import WalletProgram.OwnProverSigned
import WalletProgram.OnceProgramStep
/-! QUIET: requests and jobs are for due files; a file was built at a length that the line has held. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Chain Cfg Net mined Ap WInv Le HE Drew CI Book Pre)
variable {N : Net} {E : Env} {L : Link N E} {S : Read (N := N) (E := E)} (U : Univ L.prog) (G : HushGames.Env N)
def BL (w : World L.prog) (k : E.K) (n : Nat) (p : Fi E) : Prop := ∃ i y ln lg v x g a ch ins pl co, w.acts[i]? = some (.pay y ln lg v) ∧ Is L k i y ln lg v.isSome x ∧ (L.fn g).build a k ch x ins pl co = some p.2.2 ∧ p.2.1 = L.aid i ∧ ch.length ≤ n
abbrev Cw (c : E.I) : Prop := U.word (L.up c)
def Du (w : World L.prog) {g} (s : Sig (L.env g)) : GOut L → Prop
  | .ask _ _ (_, .press r _) => ∃ k ∈ s.kv, ∃ q : E.Q, q.id ∈ s.pl ∧ k.2.1.due q = true ∧ q.rid = r
  | .job _ (_, _, t) => ∃ k ∈ s.kv, ∃ q : E.Q, q.id ∈ s.pl ∧ k.2.1.due q = true ∧ E.txid q.plan = t ∧ ∃ l, Sgn U G w k.1 q.plan l ∧ E.need k.1 q.plan ≤ l.length
  | _ => True
def FB (w : World L.prog) (gb : Gp N × Nat) (f : L.File) : Prop := f.1 = gb ∧ (E.stream = false → f.2.2.2.2 = 0) ∧ ∀ q ∈ f.2.2.2.1, BL w f.2.1 (max f.2.2.2.2 f.2.2.1.ids.size) q.id
structure KB (w : World L.prog) (mix : Bool) {g} (h : Host L g) (l : List (GOut L)) : Prop where
  fs : mix = false → h.s.sig.kv = none → ∀ f ∈ h.fs, FB w (g.grp, g.born) f
  pl : mix = false → ∀ k ∈ h.s.sig.kv, ∀ p ∈ h.s.sig.pl, BL w k.1 h.s.sig.mx p
  out : ∀ y ∈ l, Du U G w h.s.sig y
variable {U G} (Λ : Laws L S U G) {g : Cfg N} {w v : World L.prog} {e : HE L.prog} {h0 h b b' : Host L g} {V V' : List E.I} {x co i hs sg pf c mix}
theorem BL.le (a : Le w v) {k n n' p} (l : n ≤ n') : BL w k n p → BL v k n' p := fun ⟨i, y, b, c, d, e, f, j, m, o, r, s, t, u1, u2, u3, u4⟩ => ⟨i, y, b, c, d, e, f, j, m, o, r, s, a.act t, u1, u2, u3, Nat.le_trans u4 l⟩
theorem Du.to (a : Le w v) {s s' : Sig (L.env g)} {y} (z : ∀ k ∈ s.kv, k ∈ s'.kv ∧ s.pl ⊆ s'.pl) (d : Du U G w s y) : Du U G v s' y := by
  unfold Du at *; split at d; rotate_left 2; trivial
  · obtain ⟨k, u, q, m, r⟩ := d; exact ⟨k, (z k u).1, q, (z k u).2 m, r⟩
  · obtain ⟨k, u, q, m, r, t, l, o, n⟩ := d; exact ⟨k, (z k u).1, q, (z k u).2 m, r, t, l, o.le a, n⟩
theorem KB.to (a : Le w v) {l l'} (k : KB U G w mix b l) (s : b'.s = b.s ∧ b'.fs = b.fs) (o : ∀ y ∈ l', y ∈ l ∨ Dull y) : KB U G v mix b' l' :=
  ⟨s.1 ▸ s.2 ▸ fun m n f u => (k.fs m n f u).imp_right (.imp_right fun t q r => (t q r).le a (Nat.le_refl _)), s.1 ▸ fun m y u p r => (k.pl m y u p r).le a (Nat.le_refl _),
    s.1 ▸ fun y u => (o y u).elim (fun u => (k.out y u).to a fun _ u => ⟨u, fun _ => id⟩) fun d => by cases y <;> first | trivial | exact d.elim⟩
theorem emits_job {T X now a} : ∀ (os : List _) {h : Host L g}, Inv T X h.s V → h.s.seen = now → ∀ d y, .job d y ∈ (os.foldl (Host.emit · now co a) h).out → .job d y ∈ h.out ∨
    ∃ k ∈ h.s.sig.kv, ∃ q : E.Q, q.id ∈ h.s.sig.pl ∧ k.2.1.due q = true ∧ E.txid q.plan = y.2.2 ∧ X.fine k.1 q.id q.sigs ∧ E.need k.1 q.plan ≤ q.sigs.length
  | [], _, _, _, _, _, u => .inl u
  | o :: os, h, j, e, d, y, u => by
    obtain ⟨j1, s1, l, e1, g1, -⟩ := emit_ok (co := co) (a := a) j e o; refine (emits_job os j1 ((congrArg (·.2.2.1) s1.misc).trans e) d y u).elim (fun u => ?_) (.inr <| s1.sig ▸ ·)
    refine (mem_append.1 (e1 ▸ u)).imp_right fun t => ?_; obtain ⟨_, m, t'⟩ := g1 _ t; cases mem_singleton.1 m; cases t' with | dull z => exact z.elim | job => ?_
    simp only [Host.emit, Host.put, append_cancel_left_eq] at e1; subst e1
    simp only [Option.mem_toList, Option.bind_eq_some_iff, Option.filter_eq_some_iff, Option.map_eq_some_iff, Option.any_eq_true, Bool.and_eq_true, HushGames.Out.job.injEq, Prod.mk.injEq] at t
    obtain ⟨b, ⟨t, q, f, -, k, ck, du⟩, _, -, -, -, -, r⟩ := t; obtain ⟨_, n, m, ⟨-, fi, nd, -⟩, -⟩ := j.held _ (look t); cases (kv_mem ck).symm.trans n
    have := j.sig.fn _ (mem_map_of_mem (file_inv f).1) _ m (file_inv f).2; simp only [Prod.mk.injEq] at this
    exact ⟨_, kv_mem ck, b.q, m, by rw [← du]; simp only [View.due, View.void, this], r, fi, nd⟩
include Λ
theorem KB.run (cx : Cx U G w e h0 x co) (m : M S U G w e b V) (m' : M S U G w e b' V') (ft : ∀ y ∈ b.out, Fact U G w e x b y) (a : Al h0 (1000 * w.now) b x i hs sg) (ec : c = LedgerRules.ConsentProgram.cx b (1000 * w.now) co (L.ora · hs sg pf))
    (eb : b' = b.run (1000 * w.now) co (L.ora · hs sg pf) i) (μ : Mic S U G w e b V c i b' V') (kv : (∃ j y ag hd, x = .act j y ag hd) → b.s.sig.kv = h0.s.sig.kv) (h : KB U G w mix b b.out) : KB U G w mix b' b'.out := by
  obtain ⟨-, sm, l, eo, gn, -⟩ := μ.em; have fs : b'.fs = b.fs := sm.rest.1; have sg := μ.sig
  have old (y) (u : y ∈ b.out) : Du U G w b'.s.sig y := by
    have st {k} (n) (p : Lit w b.s k) := (h.out y u).to (s' := b'.s.sig) (.refl w) fun k' t => by cases p.1.symm.trans t; exact (μ.stay a cx.out u n p).imp (·.1) (·.1)
    cases ft y u with
    | press p => exact st id p | job p => exact st id p | dull d => cases y <;> first | trivial | exact d.elim
    | key p => rename_i r _ _ _ _; cases r <;> first | trivial | exact p.elim
    | _ => trivial
  suffices _ ∧ _ from ⟨this.1, this.2, fun y u => (mem_append.1 (eo ▸ u)).elim (old y) fun t => by
    obtain ⟨o, mo, t⟩ := gn y t; cases t with
    | dull d => cases y <;> first | trivial | exact d.elim
    | press p => obtain ⟨k, q, _, _, op, hq, er, -, -, du, -⟩ := (μ.st.outs _ mo).resolve_right id; rw [sg]; exact ⟨_, op.2.1, q, hq.1.1, du, er⟩
    | job =>
      subst ec; rw [eb] at u; refine (emits_job _ μ.st.inv step_seen _ _ u).elim (old _) fun ⟨k, p, q, r, s, t, o, n⟩ => ?_
      rw [sg]; exact ⟨k, p, q, r, s, t, _, o.2, n⟩
    | _ => trivial⟩
  cases z : b.s.sig.kv with
  | none =>
    refine ⟨fun mx _ => fs ▸ h.fs mx z, fun mx k u => ?_⟩; rw [sg] at u ⊢; obtain ⟨k0, t, rfl⟩ := Option.map_eq_some_iff.1 u
    obtain ⟨p, q, r, -, hk⟩ := μ.st.boot (kv_none.1 (μ.kv.trans z)) k0 t; rw [show (wk c b.s).load = _ from (congrArg Sig.load μ.wk.1).trans (m.nil (kv_none.1 z)).2.2] at p q r
    have pl : (step c b.s i).1.sig.pl = (((L.load g b.fs k0.k).map (·.2.1)).getD []).map (·.id) := by simp only [State.sig, q, shut_id]
    rw [pl]; cases y : L.load g b.fs k0.k with
    | none => nofun
    | some d =>
      obtain ⟨-, f, f1, f2, f3, f4⟩ := load_ok Λ m.fs (cx.ci.sfx _ cx.ci.best [] nil_suffix) hk d y; rw [y] at p r; simp only [Option.map_some, Option.getD_some, f3] at r ⊢
      obtain ⟨g2, g3, g4⟩ := h.fs mx z f f1; have sz : k0.v.ids.size = f.2.2.1.ids.size := by
        have := f4 g2; obtain ⟨_, _, _, _⟩ := f; cases g2; rw [p]; exact congrArg (·.ids.size) (eq_of_heq this)
      refine forall_mem_map.2 fun s u => f2 ▸ (g4 s u).le (.refl w) ?_
      simp only [Sig.mx, State.sig, t, r, Option.map_some, Option.getD_some, sz]; cases s : E.stream <;> simp [g3, s] <;> omega
  | some k0 =>
    obtain ⟨k, u, p, mv⟩ := μ.key a.no.1 k0 z
    have mx : b.s.sig.mx ≤ b'.s.sig.mx := mv.elim (fun ⟨r, q, _⟩ => by subst r; simp only [Sig.mx, q, z, Option.mem_def.1 u]; exact Nat.le_refl _) fun t => (t.2.2 (m.top _ z).1 (m.top _ z).2.1).2.2.1
    refine ⟨fun _ t => (nomatch t.symm.trans u), fun o _ t s r => ?_⟩; cases u.symm.trans t; rw [p]; refine BL.le (.refl w) mx ?_
    refine (μ.st.news (fun t => nomatch (μ.kv.symm.trans (kv_none.2 t)).symm.trans z) s (sg ▸ r)).elim (fun t => h.pl o _ z s (wk_pl.1 ▸ t)) fun ⟨_, _, q, t1, t2, _⟩ => ?_
    subst t2; obtain ⟨-, sy, -, k1, op, pl⟩ := (μ.st.outs _ t1).resolve_left id; cases op.2.1.symm.trans (μ.kv.trans z); obtain ⟨M, tk, bd, ai, -⟩ := plan_spec (TU_truth Λ) op.1 pl
    obtain ⟨j, _, _, _, _, _, _, rfl⟩ := μ.plan a t1; have i0 := Mic.is Λ cx m a (kv ⟨_, _, _, _, rfl⟩) z sy
    refine ⟨j, _, _, _, _, _, g, _, _, _, _, _, cx.act rfl, i0, bd, ai.trans (Λ.P.aid i0).1, Nat.le_trans ?_ (mx_ge z)⟩
    dsimp only; rw [(cache (Tk_truth (TU_truth Λ) _) op.1 tk).1, viewOf_eq]; simp
theorem KB.step {h b : HushGames.Host L.prog} {x co} (j : J S U G w h.e V) (k : KB U G w mix h.st.2 []) (pre : Pre G w h x) : let h0 := { h.st.2 with out := [] }
    Cx U G w b.e h0 x co → M S U G w b.e h0 V → let t := h0.step (1000 * w.now) co x; ∃ V, M S U G w b.e t V ∧ (∀ y ∈ t.out, Fact U G w b.e (some x) t y) ∧ KB U G w mix t t.out := fun cx m =>
  (pstep' Λ (Q := fun t _ => KB U G w mix t t.out ∧ ((∃ j y ag hd, x = .act j y ag hd) → t.s.sig.kv = h.st.2.s.sig.kv)) cx m (fun t p q r => ⟨k.to (.refl w) ⟨p, q⟩ fun y u => .inr (r y u), fun _ => p ▸ rfl⟩)
    fun m1 f q a ec eb μ m2 => ⟨q.1.run Λ cx m1 m2 f a ec eb μ q.2, fun u => by
      have r := q.2 u; obtain ⟨_, _, _, _, rfl⟩ := u; obtain ⟨s, u⟩ := Option.isSome_iff_exists.1 pre.2.2.1; obtain ⟨k0, u, -⟩ := j.m.shown s u
      obtain ⟨_, p, -, ⟨rfl, -⟩ | ⟨c, -⟩⟩ := μ.key a.no.1 k0 (r ▸ u); exact p.trans u.symm; exact absurd rfl (a.chain c _ _ _ _)⟩).imp fun _ a => ⟨a.1, a.2.1, a.2.2.1⟩
omit Λ in
theorem KB.disk {l} (j : J S U G w e V) (k : KB U G w false e.st.2 l) : ∀ f ∈ (L.prog.disk e.st).1, FB w (e.st.1.grp, e.st.1.born) f := fun f u => by
  have m := j.m; generalize e.st = s at m k u ⊢; obtain ⟨g, h⟩ := s; simp only [Link.prog, State.disk] at u; cases c : h.s.core <;> rw [c] at u; exact k.fs rfl (kv_none.2 c) f u
  cases mem_singleton.1 u; have u := kv_mem c; refine ⟨rfl, (m.top _ u).1, fun q t => ?_⟩; have := k.pl rfl _ u _ (mem_map_of_mem t); simp only [Sig.mx, State.sig, c] at this; exact this
def plugB : Plug S U G where
  Gl _ := True; F := FW S U G (Cw U); R w e _ := KB U G w e.mix e.st.2 [] ∧ KW S U G (Cw U) w e []; K w e _ l := (KB U G w e.mix e.st.2 l ∧ KW S U G (Cw U) w e l) ∧ l ⊆ e.st.2.out
  nil := trivial; fle a h := h.le a; rle a _ _ h := ⟨h.1.to a ⟨rfl, rfl⟩ fun _ => .inl, h.2.to a rfl fun _ => id⟩
  eqv a := ⟨id, .imp_left fun h => ⟨h.1.to a.le ⟨rfl, rfl⟩ fun _ => .inl, h.2.to a.le rfl fun _ => id⟩⟩
  soft _ _ _ := id; answer _ _ _ _ := id; mine _ _ _ _ _ _ _ _ _ := id
  disk _ r := r.2.disk
  boot := fun {w e} _ j _ n _ _ _ _ f o h x y => ⟨⟨⟨fun mx _ t m => h.elim (fun h => by simp [h.2.2.2 mx] at m) fun ⟨s, V, i, k, c, d⟩ => by
      simp only [Prod.mk.injEq] at d; have z : (s.st.1.grp, s.st.1.born) = (e.st.1.grp, e.st.1.born) := by rw [i.own.cfg, j.own.cfg]; simp only [HE.cfg, HE.g, d]
      exact z ▸ KB.disk i ((d.2.2.2.2.2.2.2.symm.trans mx) ▸ k.1) t (c ▸ m), fun _ _ u => (nomatch (kv_none.2 n).symm.trans u), fun y u => by
      cases o y u with
      | press p | job p => exact nomatch (kv_none.2 n).symm.trans p.1 | dull d => cases y <;> first | trivial | exact d.elim
      | key p => rename_i r _ _ _ _; cases r <;> first | trivial | exact p.elim
      | _ => trivial⟩, KW.boot n f o x y⟩, fun _ => id⟩
  step _ _ _ _ j r pre bk := fun cx m => let ⟨V, a, b, c⟩ := KB.step Λ j r.1 pre cx m; ⟨V, a, b, fun x y => ⟨⟨(congrArg HE.mix bk.e :).symm ▸ c, KW.step Λ cx.co r.2 cx m x y⟩, fun _ => id⟩⟩
  emit := fun {_ w i co h _ _ y _} a _ _ _ _ k => ⟨trivial, fun t m => by
    obtain ⟨_, ht, fx, -⟩ := ((HushGames.emit_ef (E := G) (co := co) a.at' y).1.get a.at').1; cases ht.symm.trans m; refine and_right_comm.1 ⟨?_, k.1.2.emit a.at' t m⟩
    rw [show t.e.mix = h.e.mix from (congrArg HE.mix fx :), show t.e.st = h.e.st from (congrArg HE.st fx :)]; exact ⟨k.1.1.to (HushGames.emit_fm ..).le ⟨rfl, rfl⟩ fun _ u => .inl (mem_cons_of_mem _ u), subset_of_cons_subset k.2⟩⟩
  done := And.left
end LedgerRules.ConsentProgram
