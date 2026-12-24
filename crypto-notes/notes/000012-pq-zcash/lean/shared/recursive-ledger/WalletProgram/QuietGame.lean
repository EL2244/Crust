import WalletProgram.QuietDueFiles
import WalletProgram.QuietOutputRings
import WalletProgram.QuietInvariantPlug
import WalletProgram.OnceGame
import WalletProgram.ServerBlindness
/-! QUIET: no dead request, form or job; the game, up to its pair clauses. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Chain Cfg Net mined Ap WInv Le HE Drew CI Play emit LawN Loc Pairs Twins sub sigOk)
variable {N : Net} {E : Env} {L : Link N E} {S : Read (N := N) (E := E)} {U : Univ L.prog} {G : HushGames.Env N} {A : Prop} {Z : E.P → Prop} (Λ : Laws L S U G) (Sg : LawS S U G) (O : LawO L S U G Λ.A) (Nm : LawN U G)
  (Q : LawQ L S U G) (Vl : LawV L S U G Z) (qu : LawQuo L S U G) {w v z : World L.prog} {V : List E.I} {h : HushGames.Host L.prog} {i : Nat}
theorem sub_permQ {α} [DecidableEq α] {a b c : List α} (p : a.Perm b) (s : sub b c = true) : sub a c = true := all_eq_true.2 fun x m => p.count_eq x ▸ all_eq_true.1 s x (p.subset m)
theorem chOf_anc {g} : ∀ c, (chOf L S g c).map (·.1.anc) = c.map S.anc | [] => rfl | _ :: c => congrArg _ (chOf_anc c)
theorem Acs.hon {k} : Acs S U G w k → ∀ y ∈ S.ks k, HushGames.Hon U G y := fun ⟨_, _, a, _, b, c⟩ y u => by rw [b] at u; obtain ⟨y, u', rfl⟩ := mem_map.1 u; exact a.hon (c u')
include Λ O
theorem GO.first (go : GO S U G A w) {k p r} (u : U.plan k p) (m : r ∈ w.first (L.up (E.txid p))) : (L.prog.ins r.1.q).Perm ((E.ins p).map L.up) ∧
    ∃ k', ∃ f : Fi E, r.1.id = L.unaid f.2.1 ∧ U.plan k' f.2.2 ∧ FndA L S U k' f.2.2 ∧ Blt S U w k' f ∧ Acs S U G w k' ∧ E.txid p = E.txid f.2.2 := by
  obtain ⟨a, b, -⟩ := HushGames.find_first (p := fun r => r.use && L.prog.about r.q == L.up (E.txid p)) m; simp only [Bool.and_eq_true, beq_iff_eq] at b
  obtain ⟨-, _, k', _, _, _, f, (e0 : r.1.q = _), e1, ⟨-, k2, k3, k4, k5⟩, -⟩ := go.ur _ _ a b.1; rw [e0] at b ⊢
  have t := up_inj Λ ((Λ.P.about ..).1.symm.trans b.2); exact ⟨(Perm.of_eq (Λ.P.about ..).2).trans ((O.same k2 u t).1.map _), k', f, e1, k2, k3, k4, k5, t.symm⟩
include Q Vl qu
theorem loc {co x y l} (a : Hot S U G z w i h V) (le : Le (emit G i co w y) z) (f : Fact U G w h.e x h.st.2 y) (ac : ∀ j a ag hd, x = some (.act j a ag hd) → w.acts[j]? = some a) (go : GO S U G A w)
    (kl : KL S U G w h.e (y :: l)) (ko : KO S U A w h.e (y :: l)) (kb : KB U G w h.e.mix h.st.2 (y :: l)) (kw : KW S U G (Cw U) w h.e (y :: l)) (om : y ∈ h.st.2.out)
    (zz : ∀ s f k p, y = .send s f → U.plan k p → N.txid (N.tx f) = L.up (E.txid p) → Z p) (nd : ∀ d j t i a b, ∀ p ∈ h.st.2.s.sig.pl, y = .job d (j, t, E.txid p.2.2) → p.2.1 = L.aid i → w.acts[i]? ≠ some (.pay a true b (some d))) : Loc G w h ((w.chain (L.prog.tip h.st)).getD []) y := by
  have ua := (a.fin.ins.le a.le).act; have du := kb.out y mem_cons_self
  have base {k} (lt : Lit w h.st.2.s k) : ∃ c, w.chain (L.prog.tip h.st) = some c ∧ h.fresh w c = true ∧ (U.ch c ∧ Born S h.st.1 k.1 c ∧ k.2.1 = viewOf (S := (L.env h.st.1).sys) k.1 (keptOf L S h.st.1 k.1 c) ∧ k.2.1.chain.length = c.length ∧ h.st.2.s.sig.mx = c.length) ∧
      (∀ y ∈ S.ks k.1, HushGames.Hon U G y) ∧ ∀ q : E.Q, q.id ∈ h.st.2.s.sig.pl → U.plan k.1 q.plan ∧ (k.2.1.due q = true → Alive q.plan c.length ∧ ∀ {j y b d v x g a ch ins pl co}, Is L k.1 j y b d v x → (L.fn g).build a k.1 ch x ins pl co = some q.plan →
        sub ((E.ins q.plan).map L.up) (HushGames.held G w h y.src c) = true) := by
    obtain ⟨c, c1, c2, c3, -, c4, c5⟩ := a.fresh Λ lt; have v := a.j.m.view Λ a.wi lt.1 c1 c3; have ky := (a.j.m.keys Λ a.wi a.j.own lt.1).1
    have hn : ∀ y ∈ S.ks k.1, HushGames.Hon U G y := Acs.hon ⟨w, .refl w, a.wi, h.e, ky, OnceProperty.accs_sub a.j.own⟩
    refine ⟨c, c2, c4, ⟨a.wi.ch c c1, c5, v.1, v.2.2, a.len Λ lt c1 c3⟩, hn, fun q m => ?_⟩; have up : U.plan k.1 q.plan := ((kl.2.pl _ lt.1).1 _ m).2.elim (·.1) (·.1)
    refine ⟨up, fun d => ?_⟩; rw [v.1] at d; simp only [View.due, Bool.and_eq_true, Bool.not_eq_true'] at d
    exact ⟨alive d.2, fun s b => held_ids ky ▸ O.held (a.j.m.key _ lt.1).1 hn (a.wi.ch c c1) c5 s up (ko.fa.2 _ lt.1 _ m) (Q.src b) d.1⟩
  cases f with
  | dull d => cases y <;> first | trivial | exact d.elim
  | keep | «show» => trivial
  | key p _ s => exact fun _ _ _ _ t => absurd (kl.1 s) (HushGames.actOf_mem t).2
  | shw p => exact fun _ _ _ _ t => nomatch (HushGames.actOf_mem t).1.symm.trans (ac _ _ _ _ p)
  | @press k p m d a' rd lt pm md cd =>
    obtain ⟨c, c1, c2, ⟨-, -, -, -, c3⟩, -, c4⟩ := base lt; obtain ⟨_, u, q, qm, dq, er⟩ := du; cases lt.1.symm.trans u; cases a.j.m.inv.sig.fn _ qm _ pm er; obtain ⟨up, c4⟩ := c4 q pm
    intro y _ _ _ t; have t := (HushGames.actOf_mem t).1; have ab : L.prog.about (h.st.1.grp, .press q.rid (E.req a' k.1 q.plan rd d)) = _ ∧ L.prog.ins (h.st.1.grp, .press q.rid (E.req a' k.1 q.plan rd d)) = _ := Λ.P.about ..
    erw [c1, ab.1, ab.2]
    obtain ⟨j, _, _, _, _, _, _, _, _, _, _, _, o1, o2, o3, o4, -⟩ := a.j.m.blt lt.1 pm; have e := (congrArg L.unaid o4).trans (Λ.C.aid (ua _ _ o1)); rw [e] at t; cases o1.symm.trans t
    refine ⟨c2, (c4 dq).2 o2 o3, by simpa using Q.most o2 o3, fun r u => (go.first Λ O up u).1, fun lg mx s n sc => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, b1, b2, b3, b4, b5⟩ := kb.pl mx _ lt.1 _ pm; cases e.symm.trans ((congrArg L.unaid b4).trans (Λ.C.aid (ua _ _ b1))); cases o1.symm.trans b1
    obtain ⟨_, _, o, dr⟩ := a.drew le sc; have ti := a.j.m.tie a.wi lt.1 md o
    obtain ⟨_, ⟨⟩, -, tl, -⟩ := Λ.P.fits (ua _ _ b1) b2 b3 up (ti.2.2.imp_right fun ⟨l, x, _, y⟩ => ⟨⟨l, x, y⟩, ti.1⟩) cd dr; have := tl lg; simp only [Option.getD_some]; omega
  | @job k p d j y lt pm vi =>
    obtain ⟨c, c1, c2, -, hn, c4⟩ := base lt; obtain ⟨_, u, q, qm, dq, er, sg, s1, s2⟩ := du; cases lt.1.symm.trans u; obtain ⟨up, c4⟩ := c4 q qm
    rw [c1, ← er]; refine ⟨c2, ?_, fun r u => ?_⟩
    · obtain ⟨t, m⟩ := exists_mem_of_ne_nil _ (qu a.wi (a.j.m.key _ lt.1).1 (a.j.m.crd a.wi a.j.own lt.1) up (fun y u => by
        rw [(a.j.m.keys Λ a.wi a.j.own lt.1).1] at u; obtain ⟨y, u', rfl⟩ := mem_map.1 u; exact ⟨y, OnceProperty.accs_sub a.j.own u', rfl⟩) s1.1 s2 fun y u => let ⟨e, s, pf, rd, d, _, _, _, b1, b2, b3, _⟩ := s1.2 y u; ⟨e, _, s, pf, rd, d, b2, b3, b1⟩)
      obtain ⟨t1, -, t2, _, _, s, t3, t4⟩ := a.wi.pressed m
      exact Nat.le_trans (Q.ends up t4 t2 (c4 dq).1) (HushGames.le_till (mem_map.2 ⟨_, mem_filter.2 ⟨t1, beq_iff_eq.2 t2⟩, by simp [HushGames.Rec.till, Option.mem_def.1 t3]⟩))
    · obtain ⟨r1, k', f, r2, r3, r4, ⟨_, y', _, _, _, _, _, _, _, _, _, _, b1, b2, b3, b4, -⟩, r5, r6⟩ := go.first Λ O up u
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, o2, o3, -⟩ := a.j.m.blt lt.1 qm
      obtain ⟨_, _, ln, _, _, _, _, _, _, _, _, _, p1, p2, p3, p4, -⟩ := a.j.m.blt lt.1 pm; obtain ⟨_, _, _, _, v1, v2⟩ := a.j.m.via _ vi
      cases (Λ.C.aid (ua _ _ p1)).symm.trans ((congrArg L.unaid (p4.symm.trans v2)).trans (Λ.C.aid (ua _ _ v1))); cases p1.symm.trans v1; cases ln; rotate_left; exact absurd v1 (nd _ _ _ _ _ _ _ pm rfl p4)
      have pp : U.plan k.1 p.2.2 := ((kl.2.pl _ lt.1).1 _ pm).2.elim (·.1) (·.1)
      exact ⟨y', by simp [World.pay, r2, b4, Λ.C.aid (ua _ _ b1), b1], sub_permQ r1 (Q.own (fun y u => (mem_append.1 u).elim (hn y) (r5.hon y)) p2 p3 pp (ko.fa.2 _ lt.1 _ pm) b2 b3 r3 r4 (er.symm.trans r6) ▸
        Q.own (fun y u => (mem_append.1 u).elim (hn y) (hn y)) p2 p3 pp (ko.fa.2 _ lt.1 _ pm) o2 o3 up (ko.fa.2 _ lt.1 _ qm) er.symm ▸ (c4 dq).2 o2 o3)⟩
  | @send k p s f _ lt =>
    obtain ⟨c, c1, c2, ⟨v1, v2, v3, v4, -⟩, hn, c4⟩ := base lt; obtain ⟨_, u, q, wi, fm, an, sg, fee, pv, rfl, qm, s1, s2, s3, s4, s5, s6, s7, s8, s9, s0⟩ := (kw.out _ _ mem_cons_self).snd; cases lt.1.symm.trans u
    have up := (c4 q qm).1; have tx : N.txid (N.tx (L.form wi)) = _ := let ⟨_, _, _, _, _, t⟩ := s7; Λ.P.form t s9
    rw [v4] at s1 s3 s4; rw [v3] at s2 s6
    obtain ⟨⟨t, t1, t2⟩, t3⟩ := Vl (zz _ _ _ _ rfl up tx) (a.j.m.key _ lt.1).1 hn v1 v2 up (ko.fa.2 _ lt.1 _ qm) s1 s2 s3 s4 s5 (by
      have e : (keptOf L S h.st.1 k.1 c).map (·.1.anc) = c.map S.anc := by rw [← chOf_anc (g := h.st.1)]; have := congrArg (map (·.anc)) (kept_len (E := L.env h.st.1) k.1 (chOf L S h.st.1 c)); rw [map_map, map_map] at this; exact this
      rw [viewOf_eq] at s6; simpa [← getElem?_map, map_reverse, e] using s6) s7 s8 s9 s0 ⟨_, s, _, a.j.u, om⟩
    rw [c1]; refine ⟨c2, (Option.any_eq_true ..).2 ⟨t, t1, all_eq_true.2 fun y u => ?_⟩, fun r u => t3.trans (go.first Λ O up (tx ▸ u)).1.symm⟩
    rcases t2 y u with o | o; simpa [Bx, sigOk] using o; exact Bool.or_eq_true_iff.2 (.inr (by simpa using o))
omit Λ O Q Vl qu in
variable (U Z) in
/-- every form released is of a plan that the law on forms covers; no act on lane coins names a delegate -/
def Cov (w : World L.prog) : Prop := (∀ y b d, .pay y true b (some d) ∉ w.acts) ∧ ∀ f ∈ w.forms.map (·.2), ∀ k p, U.plan k p → N.txid (N.tx f) = L.up (E.txid p) → Z p
include Sg Nm
/-- QUIET rings only by a pair clause -/
theorem quiet_of (B : LawB L) (f : G.wf = true) (a : Play U G w) (tw : Twins w) (p : Pairs w) (cv : Cov U Z w) : .quiet ∉ w.alarm :=
  have mono {w v} (x : Le w v) (s : w.forms ⊆ v.forms) (t : Pairs v ∧ Cov U Z v) : Pairs w ∧ Cov U Z w := ⟨t.1.le x s, fun y b d u => t.2.1 y b d (x.acts.subset u), fun y u => t.2.2 y (map_subset _ s u)⟩
  Beside.play Λ (p := plugO (A := False) Λ Sg O Nm (plugB Λ) nofun) (B := False) (I := fun w => Pairs w ∧ Cov U Z w → .quiet ∉ w.alarm)
    ⟨fun _ => not_mem_nil, fun x e _ q j t m => j (mono x (e ▸ fun _ => id) t) ((q m).resolve_right id), fun x e j t m => j (mono x.le (e ▸ fun _ => id) t) ((x.alarm _ m).resolve_right nofun),
      fun a _ le f ac g k j t m => j (mono (HushGames.emit_fm ..).le HushGames.emit_forms.1 t) (HushGames.emit_quiet a.at' (loc Λ O Q Vl qu a le f ac g.2 k.2.1 k.2.2 k.1.1.1 k.1.1.2 (k.1.2 mem_cons_self)
        (fun _ _ _ _ e => t.2.2 _ (HushGames.emit_forms.2 _ _ e (by simp [a.at'])) _ _) fun _ _ _ _ _ _ _ _ _ _ u => (mono (HushGames.emit_fm ..).le HushGames.emit_forms.1 t).2.1 _ _ _ (mem_of_getElem? u)) t.1 m)⟩
    f (fun s l => let ⟨⟨_, o⟩, u⟩ := s.up (blind B); nomatch l.symm.trans (((blind B).once o).1 (u rfl))) a (· tw) ⟨p, cv⟩
end LedgerRules.ConsentProgram
#print axioms LedgerRules.ConsentProgram.quiet_of
