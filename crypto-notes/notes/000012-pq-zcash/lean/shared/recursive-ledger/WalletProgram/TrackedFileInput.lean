import WalletProgram.TrackedFileSteps
/-! One input of the program, seen from the tracked file. -/
namespace LedgerRules.ConsentProgram.PressSources
open LedgerRules.HostCore List
open LedgerRules.HushGames (Phs)
variable {E : Env} {Z : Win E} {Λ : Z.Law} {σ : List (Nat × E.G) → Prop} {top now τ : Nat} {v : View E.sys} {c : Ctx E} {s t : State E} {q y : E.Q} {hd : Option (E.I × Held E)} {k : St E.sys} {Q : Phs → Prop} {φ : Phs}
theorem each_res {α} {f : α → State E → R E} {l : List α} (h : ∀ a ∈ l, ∀ t q hd, Trk Z t q hd → Amb Z c t → Rids Z t → Fr Z t q hd (f a t)) (m : Amb Z c s) (r : Rids Z s) :
    ∀ {x : R E}, Res Λ σ top v now Q s x → Res Λ σ top v now Q s (l.foldl (fun r a => r.then (f a)) x) := by
  induction l with | nil => exact id | cons a l i => exact fun x => i (fun b u => h b (mem_cons_of_mem _ u)) (x.thenF fun q hd _ z _ => h a mem_cons_self _ q hd z (m.to x.1) (r.to x.2.1))
theorem each_me {α} {f : α → State E → R E} {l : List α} {p : α → Bool} {x} (e : l.filter p = [x]) (a : Trk Z s q hd) (m : Amb Z c s) (r : Rids Z s)
    (h : ∀ a ∈ l, ¬p a → ∀ t q hd, Trk Z t q hd → Amb Z c t → Rids Z t → Fr Z t q hd (f a t)) (g : ∀ t, Trk Z t q hd → t.sg = s.sg → Res Λ σ top v now Q t (f x t)) : Res Λ σ top v now Q s (each l s f) := by
  obtain ⟨l1, l2, rfl, n, -, e⟩ := filter_eq_cons_iff.1 e; rw [each, foldl_append, foldl_cons]
  have := each_fr (f := f) (l := l1) (fun b u t => h b (by simp [u]) (n b u) t q hd) m r (.refl (o := []) a)
  exact each_res (fun b u => h b (by simp [u]) (filter_eq_nil_iff.1 e b u)) m r (this.thenR (g _ this.1 this.2.1))
theorem off_sg (e : t.sg = s.sg) (o : s.on c = none) : t.on c = none := by cases h : t.on c; rfl; obtain ⟨_, x, _⟩ := on_sg e h; cases o.symm.trans x
theorem each_off {α} {f : α → State E → R E} (h : ∀ a, f a s = (s, [])) (l) : each l s f = (s, []) := by
  unfold each; induction l with | nil => rfl | cons a l i => simpa [R.then, h] using i
theorem fire_off (o : s.on c = none) (h) : fire c h s = (s, []) := by simp [fire, o]
theorem care_off (o : s.on c = none) (h) : care c h s = (s, []) := by simp [care, o]
variable (ar : c.arr = c.now) (tn : c.now = 1000 * τ)
include ar tn
theorem fires (a : Trk Z s q hd) (m : Amb Z c s) (r : Rids Z s) (o : s.on c = some k) (b : Sh Λ σ top k.v c.now q hd φ) :
    Res Λ σ top k.v c.now (fun ψ => Nx τ k.v.chain.length φ ψ ∧ (ψ = φ ∨ ∃ u r, ψ = .due u r) ∧ ∀ u r, φ = .due u r → ψ = φ → c.now < u) s (each s.held s (fire c)) := by
  cases hd with
  | none => exact (each_fr (fun h u t x y z => fire_fr x y z (fun e => nomatch a.mem.2 ⟨u, e⟩) (a.job h u)) m r (.refl a)).res b ⟨.refl, .inl rfl, by rintro _ _ rfl; cases b⟩
  | some h => exact each_me a.held a m r (fun h u n t _ _ x y z => fire_fr x y z (by simpa using n) (a.job h u)) fun t x e => by obtain ⟨j, o, -, z⟩ := on_sg e.symm o; rw [← z] at b ⊢; exact fire_me x (m.to e) o ar tn b
theorem cares (a : Trk Z s q hd) (m : Amb Z c s) (r : Rids Z s) (o : s.on c = some k) (b : Sh Λ σ top k.v c.now q hd φ) :
    Res Λ σ top k.v c.now (fun ψ => Nx τ k.v.chain.length φ ψ ∧ Past k.v.chain.length ψ ∧ ∀ u r, φ = .due u r → ψ = φ) s (each s.pend s (care c)) :=
  each_me a.pend a m r (fun y u n t _ _ x z _ => care_fr x z ⟨by simpa using n, a.oth y u (by simpa using n)⟩ (r y u)) fun t x e => by obtain ⟨j, o, -, z⟩ := on_sg e.symm o; rw [← z] at b ⊢; exact care_me x (m.to e) o ar tn b
omit ar tn in
theorem cares_fr (a : Trk Z s q hd) (m : Amb Z c s) (r : Rids Z s) (g : ∀ t, Trk Z t q hd → t.sg = s.sg → care c q t = (t, [])) : Fr Z s q hd (each s.pend s (care c)) := by
  suffices ∀ l ⊆ s.pend, ∀ x, Fr Z s q hd x → Fr Z s q hd (l.foldl (fun r a => r.then (care c a)) x) from this _ (fun _ => id) _ (.refl a)
  intro l; induction l with | nil => exact fun _ _ => id | cons y l i => ?_
  refine fun u x f => i (subset_of_cons_subset u) _ (f.then ?_); have u := u mem_cons_self
  by_cases e : y.rid = Z.r; rw [a.eq u e, g _ f.1 f.2.1]; exact .refl f.1; exact care_fr f.1 (m.to f.2.1) ⟨e, a.oth y u e⟩ (r y u)
theorem work (a : Trk Z s q hd) (m : Amb Z c s) (r : Rids Z s) (o : s.on c = some k) (b : Sh Λ σ top k.v c.now q hd φ) :
    Res Λ σ top k.v c.now (fun ψ => Nx τ k.v.chain.length φ ψ ∧ Past k.v.chain.length ψ) s ((each s.held s (fire c)).then fun s => each s.pend s (care c)) := by
  have f := fires ar tn a m r o b; generalize each s.held s (fire c) = x at f; obtain ⟨e1, e2, q, hd, l1, mm, l2, a, e, cl, kd⟩ := f; obtain ⟨j, o, -, z⟩ := on_sg e1.symm o; rw [← z] at kd ⊢; have m := m.to e1; have r := r.to e2
  have fin {mm} (e : x.2 = l1 ++ mm ++ l2) (kd : Kind Λ σ top j.v c.now (fun ψ => Nx τ j.v.chain.length φ ψ ∧ Past j.v.chain.length ψ) q hd mm) (g) : Res Λ σ top j.v c.now _ s (x.then fun s => each s.pend s (care c)) :=
    have b := cares_fr a m r g; ⟨b.2.1.trans e1, b.2.2.1.trans e2, q, hd, l1, mm, l2 ++ (each x.1.pend x.1 (care c)).2, b.1, by simp [R.then, e], fun o i => by rw [← append_assoc] at i; exact (mem_append.1 i).elim (cl o) (b.2.2.2 o), kd⟩
  cases kd with
  | stay b p => exact (Fr.thenR ⟨a, e1, e2, by simpa [e] using cl⟩ (cares ar tn a m r o b)).mono fun ψ u => ⟨p.2.1.elim (· ▸ u.1) fun ⟨_, _, z⟩ => u.2.2 _ _ z ▸ p.1, u.2.1⟩
  | mk a1 a2 a3 a4 a5 a6 a7 a8 => exact fin e (.mk a1 a2 a3 a4 a5 a6 a7 ⟨a8.1, nofun⟩) fun t x _ => care_hold x x.rid.2 (by simp [a3])
  | sent a1 a2 a3 a4 =>
    refine fin e (.sent a1 a2 a3 a4) fun t x y => ?_; obtain ⟨i, o, -, z⟩ := on_sg y.symm o; rw [← z] at a1 a3; have R := Λ.retry a1.1 a1.2.1 x.id.2.1
    obtain ⟨_, _, _, _, _, _, ⟨_, _, _, fe, _⟩, e, _⟩ := a4; have n : q.fee ≠ 0 := fun z => Λ.fee.2.1 (z ▸ e ▸ fe); have l := ((Λ.fee.2.2 _ _ _ a1.2.1).2 n).1
    have : try' i q = .wait := by cases g : try' i q <;> rw [g] at R <;> first | rfl | exact R.elim | (have := R n; omega) | (have := R.1; omega)
    unfold care; split; rfl; rename_i u; cases o.symm.trans (Option.filter_eq_some_iff.1 u).1; simp [this, Option.isSome_iff_ne_none.1 l]
omit ar tn
def Rs (Λ : Z.Law) (σ : List (Nat × E.G) → Prop) (top : Nat) (v : View E.sys) (now : Nat) (Q : Phs → Prop) (r : R E) : Prop := ∃ q hd a m b, Trk Z r.1 q hd ∧ r.2 = a ++ m ++ b ∧ (∀ o ∈ a ++ b, Calm Z o) ∧ Kind Λ σ top v now Q q hd m
theorem Rs.mono {r Q'} (a : Rs Λ σ top v now Q r) (h : ∀ ψ, Q ψ → Q' ψ) : Rs Λ σ top v now Q' r := let ⟨q, hd, a, m, b, z, w, u, k⟩ := a; ⟨q, hd, a, m, b, z, w, u, k.mono h⟩
theorem bal_fr (a : Trk Z s q hd) : Fr Z s q hd (bal c s) := .refl a
/-- the core, once synced, is on view v -/
def Am (Z : Win E) (c : Ctx E) (v : View E.sys) (s : State E) : Prop := s.synced = true → ∀ k ∈ s.core, k.v = v ∧ Z.Vw v ∧ Z.Ora c.a v ∧ ∀ x, Z.Rid x → Z.J (coin c k "job" [x, v.tip]) x
theorem Am.on (a : Am Z c v s) (o : s.on c = some k) : k.v = v := by have := (Option.filter_eq_some_iff.1 o).2; simp only [Bool.and_eq_true] at this; exact (a this.1.2 k (on_core' o)).1
theorem Am.amb (a : Am Z c v s) : Amb Z c s := fun k o => by have := (Option.filter_eq_some_iff.1 o).2; simp only [Bool.and_eq_true] at this; obtain ⟨rfl, x⟩ := a this.1.2 k (on_core' o); exact x
/-- a new core with the same keys and words, on which the file is kept -/
theorem tend_me (ar : c.arr = c.now) (tn : c.now = 1000 * τ) (a : Trk Z s q hd) (r : Rids Z s) (z : Armed Z k) (kp : k.v.keep E.fin q = true) (m : Am Z c v { s with core := k }) (b : Sh Λ σ top v c.now q hd φ) : let x := tend c s k
    Rids Z x.1 ∧ x.1.sg = State.sg { s with core := k } ∧ Rs Λ σ top v c.now (fun ψ => Nx τ v.chain.length φ ψ ∧ (Past v.chain.length ψ ∨ x.1.on c = none) ∧ (s.synced = false → ψ = φ)) x ∧ (s.synced = false → Trk Z x.1 q hd ∧ ∀ o ∈ x.2, Calm Z o) := by
  unfold tend; extract_lets p u t x; have qp : q ∈ p := mem_filter.2 ⟨a.rid.1, any_eq_true.2 ⟨q, a.rid.1, by simp [kp]⟩⟩
  have a1 : Trk Z { s with core := k, pend := p } q hd := ⟨by rw [filter_filter, filter_congr fun _ _ => Bool.and_comm .., ← filter_filter, a.pend, filter_cons, if_pos (mem_filter.1 qp).2]; rfl, a.held, a.id, fun y i => a.oth y (mem_filter.1 i).1, a.job, ⟨_, rfl, z⟩, a.card⟩
  have a2 : Trk Z t q hd := (a1.fil (u ·.2.q.rid) (by cases hd; rfl; rw [Option.filter_some, if_pos]; exact any_eq_true.2 ⟨q, qp, by simp [(a.mem.1 (Option.mem_def.2 rfl)).2, a.rid.2]⟩)).of _
  have r2 : Rids Z t := fun y i => r y (mem_filter.1 i).1; have f := side_fr (c := c) (m := none) a2; have mt : Amb Z c t := m.amb.to rfl
  have e : x = ((side c t none).then fun s => (each s.held s (fire c)).then fun s => each s.pend s (care c)).then (bal c) := by simp [x, R.then]
  rw [e]; generalize side c t none = y at f; cases o : y.1.on c with
  | none =>
    have g : Fr Z t q hd ((y.then fun s => (each s.held s (fire c)).then fun s => each s.pend s (care c)).then (bal c)) := by
      have : ((each y.1.held y.1 (fire c)).then fun s => each s.pend s (care c)) = (y.1, []) := by simp [R.then, each_off (fire_off o), each_off (care_off o)]
      have := f.then (f := fun s => (each s.held s (fire c)).then fun s => each s.pend s (care c)) (this ▸ .refl f.1); exact this.then (bal_fr this.1)
    exact ⟨r2.to g.2.2.1, g.2.1, (g.res b ⟨.refl, .inr (off_sg (g.2.1.trans f.2.1.symm) o), fun _ => rfl⟩).2.2, fun _ => ⟨g.1, g.2.2.2⟩⟩
  | some j =>
    obtain ⟨i, o', -, e⟩ := on_sg f.2.1 o; have e := e.symm.trans (m.on o'); subst e; have sy : ¬s.synced = false := by have := (Option.filter_eq_some_iff.1 o').2; simp only [Bool.and_eq_true] at this; simp [show s.synced = true from this.1.2]
    have g := (f.thenR (f := fun s => (each s.held s (fire c)).then fun s => each s.pend s (care c)) (work ar tn f.1 (mt.to f.2.1) (r2.to f.2.2.1) o b)).thenF (f := bal c) fun _ _ _ x _ => bal_fr x
    exact ⟨r2.to g.2.1, g.1, Rs.mono g.2.2 fun _ w => ⟨w.1, .inl w.2, (absurd · sy)⟩, (absurd · sy)⟩
theorem Trk.stops (a : Trk Z s q hd) {f : E.Q → Bool} (e : f q = false) : Trk Z { s with pend := s.pend.map fun y => { y with stop := f y } } q hd :=
  ⟨by rw [filter_map]; erw [a.pend]; simp [e, ← a.id.2.2.1], a.held, a.id, fun x m n => by obtain ⟨y, u, rfl⟩ := mem_map.1 m; exact a.oth y u n, a.job, a.arm, a.card⟩
theorem go_fr (a : Trk Z s q hd) (m : Amb Z c s) (r : Rids Z s) (o : s.on c = some k) (u : y ∈ s.pend) (n : y.aid ≠ Z.aid) : Fr Z s q hd (go c s k y) := by
  have z : y.rid ≠ Z.r := fun e => n (a.eq u e ▸ a.id.1); have ot : Oth Z { y with stop := false, nay := false } := ⟨z, a.oth y u z⟩
  obtain ⟨b, g⟩ := ((a.stops (f := fun x => x.stop || x.aid = y.aid) (by simp [a.id, n.symm])).upd ot).act (on_core' o) (Z.due (m k o).1 a.id.2.1).2.1 (E.sys.rid y)
  unfold go; extract_lets x t0 t; have b : Trk Z t q hd := b.of t rfl rfl rfl rfl; have g : t.sg = s.sg := g; have e : t.pend.map (·.rid) = s.pend.map (·.rid) := upd_rid.trans (by simp)
  split; exact (form_fr b (m.to g) ot (r y u)).to g e; exact (poll_fr b ot).to g e
/-- the act x is another's -/
def Pay (Z : Win E) (x : E.Act) : Prop := E.aid x ≠ Z.aid
def Fr' (Z : Win E) (s : State E) (q : E.Q) (hd : Option (E.I × Held E)) (i : E.I → Prop) (r : R E) : Prop := Trk Z r.1 q hd ∧ r.1.sg = s.sg ∧ (Rids Z r.1 ∨ (∃ y ∈ r.1.pend, i y.aid) ∧ ∀ a b c d e f, .make a b c d e f ∉ r.2) ∧ ∀ o ∈ r.2, Calm Z o
theorem Fr.weak {r i} (a : Fr Z s q hd r) (b : Rids Z s) : Fr' Z s q hd i r := ⟨a.1, a.2.1, .inl (b.to a.2.2.1), a.2.2.2⟩
theorem pay_fr {x} {n : E.I → Prop} (nx : n (E.aid x)) (a : Trk Z s q hd) (m : Amb Z c s) (r : Rids Z s) (o : s.on c = some k) (p : Pay Z x) : Fr' Z s q hd n (pay c s k x) := by
  unfold pay; extract_lets t rd A pp ask; repeat' (first | split | extract_lets)
  all_goals first | exact ⟨a.of _, rfl, .inl r, by simp [ask, Calm]⟩ | skip
  all_goals
    rename_i l e _ _ _ y f z _; have d := Z.due (m k o).1 a.id.2.1; obtain ⟨f, g⟩ := Option.filter_eq_some_iff.1 f; simp only [Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at g
    have ot : Oth Z y := ⟨fun e => by simp [e, a.file] at g, a.id.2.1 ▸ (g.2 q a.rid.1).symm⟩
    have ya : y.aid = E.aid x := by simp only [St.build, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at f; obtain ⟨-, _, -, rfl⟩ := f; rfl
    have nm : meets 0 l q = false := by
      have e := (Option.filter_eq_some_iff.1 e).1; simp only [St.pick, Option.ite_none_right_eq_some, Option.some.injEq] at e; obtain ⟨-, rfl⟩ := e
      simp only [meets, ne_eq, not_true, decide_false, Bool.false_and, Bool.false_or, any_eq_false]; intro n u i; have := (mem_filter.1 (pick_sub _ _ _ n u)).2
      simp only [A, askOf, Bool.and_eq_true, Bool.or_eq_true, all_eq_true] at this; have w := this.2; have nv := d.1; simp only [View.due, Bool.and_eq_true, Bool.not_eq_true'] at nv
      have lo : loose s k q = false := all_eq_false.2 ⟨q, a.rid.1, by simp [View.lapsed, nv.2, a.id.2.2]⟩
      have w := w q a.rid.1; simp only [lo, nv.2, a.id.1, Ne.symm p, meets, any_cons, i] at w; simp at w
    have b := a.stops (f := fun x => x.stop || x.aid = y.aid || meets 0 l x) (by simp [a.id, nm, ya, Ne.symm p])
    obtain ⟨b, g⟩ := Trk.act (s := { s with pend := _ ++ [y] }) ⟨by simp only [filter_append]; rw [b.pend]; simp [ot.1], b.held, b.id, fun w i => (mem_append.1 i).elim (b.oth w) fun i _ => mem_singleton.1 i ▸ ot.2, b.job, b.arm, b.card⟩ (on_core' o) d.2.1 (E.sys.rid y)
    have h := Fr.then (f := (poll c · y)) (Fr.refl (o := [.save, .planned x (l.map (·.x)) c.co y]) (b.of { s with core := k.act (E.sys.rid y), pend := _, once := y.rid :: s.once, sureOf := [] })) (poll_fr (b.of _) ot)
    refine ⟨h.1, h.2.1.trans g, .inr ?_, h.2.2.2⟩; simp only [z, R.then, poll]; split; exact ⟨⟨y, by simp, ya ▸ nx⟩, by simp⟩
    exact ⟨⟨_, mem_map.2 ⟨y, by simp, if_pos rfl⟩, ya ▸ nx⟩, by generalize take _ _ = u; dsimp only; split <;> simp⟩
theorem nq_kept {kp} : nq { q with kept := kp } = nq q := rfl
/-- the prover's answer for the file's own form -/
theorem made_me {j h w kp} (a : Trk Z s q (some (j, h))) (n : h.w = none) : let x := act c s (.made j w kp); let q := { q with kept := kp }
    x.1.sg = s.sg ∧ x.1.pend.map (·.rid) = s.pend.map (·.rid) ∧ Trk Z x.1 q ((w.filter (E.is · h.m.w)).map fun w => (j, { h with w := (w, E.due h.t0 c.now h.z) })) := by
  have mm := a.mem.1 (Option.mem_def.2 rfl); have J := a.job _ mm.1
  have l : s.held.lookup j = some h := by
    cases e : s.held.lookup j; exact absurd (lookup_eq_none_iff.1 e _ mm.1) (by simp)
    have e := lk_mem e; cases a.mem.2 ⟨e, Z.inj (mm.2 ▸ J.1) (a.job _ e).1⟩; rfl
  have b := (a.set (y := { q with kept := kp }) a.rid.2 a.id).fil (·.1 ≠ j) (hd' := none) (by simp [Option.filter])
  simp only [act, l, Option.filter_some, n, Option.isNone_none, ite_true, show h.q.rid = Z.r from mm.2, a.file, Option.map_some, Option.getD_some]
  cases i : w.filter (E.is · h.m.w); exact ⟨rfl, upd_rid, b⟩
  exact ⟨rfl, upd_rid, b.cons _ (.inr ⟨mm.2, rfl, rfl⟩) ⟨J.1, by rintro _ ⟨⟩; exact (Option.filter_eq_some_iff.1 i).2, J.2.2⟩⟩
def InOk (Λ : Z.Law) (σ : List (Nat × E.G) → Prop) (c : Ctx E) (s : State E) (n : E.I → Prop) : In E → Prop
  | .user (.pay x) => n (E.aid x) ∧ Pay Z x ∧ ∀ p, n (E.aid (E.same p x)) ∧ Pay Z (E.same p x)
  | .user (.go .redo i) => ∀ y ∈ s.file i, ∀ f, ∀ x ∈ E.redo y.plan f, n (E.aid x) ∧ Pay Z x
  | .user (.go .plan _) | .user (.go .press _) | .user .rescan | .user .found | .made .. | .feed .. => False | .blocks .. => E.stream = true
  | .user (.drop i) => i ≠ Z.r | .user (.lost m) => m ≠ 0 | .proved j _ => ¬Z.J j Z.r
  | .pressed _ i g => i = Z.r → g ≠ none ∧ ∀ y ∈ g, ∀ rd, ∀ d ∈ s.cards, E.cdAcct d.2 = E.acct Z.p → E.good c.a Z.K Z.p rd d.2 y = true → Λ.Sg [(E.place d.2, y)] ∧ σ [(E.place d.2, y)]
  | _ => True
def Qa (Z : Win E) (c : Ctx E) (τ l : Nat) (s t : State E) (i : In E) (φ ψ : Phs) : Prop := Nx τ l φ ψ ∧ (Past l ψ ∨ t.on c = none) ∧ (i = .wake → s.on c ≠ none → ∀ u r, φ = .due u r → ψ = φ → c.now < u) ∧
  ∀ g, i = .pressed 0 Z.r (some g) → (∀ rd, E.good c.a Z.K Z.p rd Z.d g = true) → ∀ r, ψ ≠ .ask r
def Dumb : In E → Prop | .user (.pay _) | .user (.lost _) | .user (.drop _) | .user (.go .redo _) | .user (.go .doubt _) => True | _ => False
theorem act_me {i n} (ar : c.arr = c.now) (tn : c.now = 1000 * τ) (a : Trk Z s q hd) (r : Rids Z s) (m : Am Z c v s) (b : Sh Λ σ top v c.now q hd φ) (p : Past v.chain.length φ ∨ s.on c = none) (ok : InOk Λ σ c s n i) : let x := act c s i
    (Dumb i → Fr' Z s q hd n x) ∧ (x.1.sg = s.sg ∨ x.1.sg = State.sg { s with ok := c.now / 1000 }) ∧ Rs Λ σ top v c.now (Qa Z c τ v.chain.length s x.1 i φ) x := by
  have mb := m.amb
  have F' {x} (f : Fr' Z s q hd n x) (z : (i = .wake → s.on c = none) ∧ ∀ g, i = .pressed 0 Z.r (some g) → (∀ rd, E.good c.a Z.K Z.p rd Z.d g = true) → ∀ r, φ ≠ .ask r := by exact ⟨nofun, nofun⟩) :
      (Dumb i → Fr' Z s q hd n x) ∧ (x.1.sg = s.sg ∨ x.1.sg = State.sg { s with ok := c.now / 1000 }) ∧ Rs Λ σ top v c.now (Qa Z c τ v.chain.length s x.1 i φ) x :=
    ⟨fun _ => f, .inl f.2.1, q, hd, x.2, [], [], f.1, by simp, by simpa using f.2.2.2, .stay b ⟨.refl, p.imp_right (off_sg f.2.1), fun u w => absurd (z.1 u) w, z.2⟩⟩
  have F {x} (f : Fr Z s q hd x) (z : (i = .wake → s.on c = none) ∧ ∀ g, i = .pressed 0 Z.r (some g) → (∀ rd, E.good c.a Z.K Z.p rd Z.d g = true) → ∀ r, φ ≠ .ask r := by exact ⟨nofun, nofun⟩) := F' (f.weak r) z
  have mp {α} {l : List α} {f : α → Out E} (h : ∀ a, Calm Z (f a)) : ∀ o ∈ l.map f, Calm Z o := fun o u => by obtain ⟨_, -, rfl⟩ := mem_map.1 u; exact h _
  obtain ⟨k0, c0, ar0⟩ := a.arm
  cases i with
  | made | feed => exact ok.elim
  | blocks f bs t => rw [show act c s (.blocks f bs t) = (s, [.note "host-bad-advice"]) by simp [act, show E.stream = true from ok, show s.core = some k0 from c0, Option.filter]]; exact F (.refl a)
  | aux => simp only [act]; split; exact F (.refl a); exact F (side_fr a)
  | tip => simp only [act]; split; exact F (.refl a); exact F ((bal_fr a).then (.refl a (mp fun _ => trivial)))
  | card j d => rw [show act c s (.card j d) = (s, []) by simp only [act, Λ.one.2.2.2.2, show s.core = some k0 from c0, Option.isSome_some, true_or, ite_true, ite_self]]; exact F (.refl a)
  | part => simp only [act]; repeat' split
            all_goals first | exact F (.refl a) | exact F ⟨a.of _ rfl rfl rfl rfl, rfl, rfl, by first | exact mp fun _ => trivial | nofun⟩
  | proved j x =>
    simp only [act]; split; rotate_left; exact F (.refl a)
    rename_i h e; have J := a.job _ (lk_mem (Option.filter_eq_some_iff.1 e).1); have z : h.q.rid ≠ Z.r := fun z => ok (z ▸ J.1)
    exact F ⟨(a.fil _ (a.keepJ ok)).cons _ (.inl ⟨z, rfl⟩) J, rfl, rfl, by simpa [Calm, InOk] using ok⟩
  | wake =>
    simp only [act]; cases o : s.on c; rw [each_off (fire_off o)]; exact F (.refl a) ⟨fun _ => o, nofun⟩
    cases m.on o; have f := fires ar tn a mb r o b
    exact ⟨nofun, .inl f.1, Rs.mono f.2.2 fun ψ w => ⟨w.1, .inl (w.2.1.elim (· ▸ p.resolve_right (by simp [o])) (by rintro ⟨_, _, rfl⟩; nofun)), fun _ _ => w.2.2, nofun⟩⟩
  | pressed j i g =>
    simp only [act]; split; rotate_left; exact F (.refl a) ⟨nofun, by rintro _ ⟨⟩; rename_i z; exact (z _ _ c0 a.file).elim⟩
    rename_i k y e f; cases e.symm.trans c0; have f := file_mem f; have a' := a.of { s with asked := s.asked.filter (· ≠ (i, j)) }; have sg : State.sg { s with asked := s.asked.filter (· ≠ (i, j)) } = s.sg := rfl
    by_cases e : y.rid = Z.r
    · cases a.eq f.1 e; obtain ⟨g0, ok⟩ := ok (f.2 ▸ e); have sn := sgn Λ a ar0.1; split; exact F (.refl a) ⟨nofun, by rintro _ _ _ _ rfl; cases b; simp_all⟩
      rename_i ns; cases b <;> try exact absurd (by simpa [sn] using ‹Cm ..›.2.2.1) ns
      rename_i b1 b2 b3 b4; simp only [a.id.2.1, Λ.one.2.1, ar0.1, b3, Bool.false_eq_true, ite_false]; split
      · rename_i w e; simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.filter_eq_some_iff, Option.any_some, Bool.and_eq_true] at e; obtain ⟨d, dm, x, ⟨rfl, e, -⟩, rfl⟩ := e; have ok := ok x rfl _ d (mem_of_find?_eq_some dm) (by have := find?_some dm; simp at this; exact this.2) e
        have a2 := a'.set (y := { q with sigs := [(E.place d.2, x)], nay := false, plan := Z.p }) a.rid.2 ⟨a.id.1, rfl, a.id.2.2.1, rfl⟩; have cm : Cm Λ σ top v { q with sigs := [(E.place d.2, x)], nay := false, plan := Z.p } := ⟨b1, b2, nofun, ok.1, ok.2, by simp [b4]⟩
        rw [sgn Λ a2 ar0.1]; simp only [isEmpty_cons, Bool.not_false, ite_true]; generalize hy : ({ q with sigs := [(E.place d.2, x)], nay := false, plan := Z.p } : E.Q) = y at a2 cm; have yl : y.last = none := hy ▸ b4
        generalize ht : State.upd _ y = t at a2; have s2 : t.sg = s.sg := ht ▸ sg; have r2 : Rids Z t := r.to (ht ▸ upd_rid); have e : q.fee = y.fee := hy ▸ rfl; rw [e]
        have g : Res Λ σ top v c.now (fun ψ => Nx τ v.chain.length (.ask (15 * Λ.ρ top + 87)) ψ ∧ (Past v.chain.length ψ ∨ t.on c = none) ∧ ∀ r, ψ ≠ .ask r) t (form c t y y.fee) := by
          cases o : t.on c; simp only [form, o]; exact (Fr.refl a2).res (.dg cm yl) ⟨.wait (by simp [Phs.res]), .inr trivial, nofun⟩
          obtain ⟨_, o', -, e⟩ := on_sg s2 o; cases e.symm.trans (m.on o')
          exact form_me (ρ := Λ.ρ top) a2 (mb.to s2) o ar cm (Λ.fee.2.2 _ _ _ cm.2.1).1 (absurd (top0 cm.2.1 yl)) (.inl ⟨Nat.le_of_lt (rk_le a2 b1), .inl yl⟩) (Nat.le_refl _)
            (fun _ => ⟨yl, rfl, .wait (by simp [Phs.res]; omega), .inl (by rintro _ _ ⟨⟩; omega), nofun⟩) fun u x y => ⟨.due (by omega) (by simp [Phs.res] at y ⊢; omega), .inl nofun, nofun⟩
        have g := (Fr.refl (o := [.save]) a2).thenR (f := (form c · y y.fee)) g
        exact ⟨nofun, .inl (g.1.trans s2), Rs.mono g.2.2 fun ψ w => ⟨w.1, w.2.1.imp_right (off_sg g.1), nofun, fun _ _ _ => w.2.2⟩⟩
      rename_i e; have z : (In.pressed j i g = .wake → s.on c = none) ∧ ∀ x, In.pressed j i g = .pressed 0 Z.r (some x) → (∀ rd, E.good c.a Z.K Z.p rd Z.d x = true) → ∀ r, Phs.ask (15 * Λ.ρ top + 87) ≠ .ask r :=
        ⟨nofun, by rintro x ⟨⟩ u; simp [a.card, u] at e⟩
      rw [if_neg (by simp [g0])]; split; exact F ⟨a', sg, rfl, by simp [Calm]⟩ z; split; exact F ⟨a', sg, rfl, nofun⟩ z
      have g := poll_me (c := c) (Q := (· = .ask (15 * Λ.ρ top + 87))) a' (.ask (σ := σ) (now := c.now) b1 b2 b3 b4) rfl
      exact ⟨nofun, .inl (g.1.trans sg), Rs.mono g.2.2 (by rintro _ rfl; exact ⟨.refl, .inl nofun, nofun, z.2⟩)⟩
    have ot : Oth Z y := ⟨e, a.oth y f.1 e⟩; refine F ?_ ⟨nofun, by rintro _ ⟨⟩; exact absurd f.2 e⟩
    split; exact .refl a; split
    · rename_i w _; have a2 := a'.upd (y := { y with sigs := w :: y.sigs, nay := false }) ot; refine (Fr.then (Fr.refl a2) ?_).to sg upd_rid; dsimp only; split; refine form_fr a2 (mb.to sg) ?_ ?_; exact ot; exact r y f.1; exact .refl a2
    · split; refine ⟨a'.upd ?_, sg, upd_rid, by simp [Calm]⟩; exact ot; split; exact (Fr.refl a').to sg; split; exact (Fr.refl a').to sg; exact (poll_fr a' ot).to sg
  | user u =>
    cases u with
    | rescan | found => exact ok.elim
    | opt => exact F (side_fr a) | look => exact F (bal_fr a) | server => exact F ⟨a.of _ rfl rfl rfl rfl, rfl, rfl, nofun⟩
    | lost j => exact F ⟨⟨a.pend, a.held, a.id, a.oth, a.job, a.arm, by simp only [act, user, find?_filter]; rw [← a.card]; congr 1; funext x; by_cases x.1 = 0 <;> simp [*, Ne.symm ok]⟩, rfl, rfl, nofun⟩
    | drop i => simp only [act, user]; cases f : s.file i; exact F (.refl a); have f := file_mem f; have z := f.2 ▸ show i ≠ Z.r from ok
                refine F (x := (quit s ‹E.Q›, [])) ?_; exact ⟨((a.upd (y := { ‹E.Q› with stop := true }) ⟨z, a.oth ‹E.Q› f.1 z⟩).fil _ (a.keepR z)).of _ rfl rfl rfl rfl, rfl, upd_rid, nofun⟩
    | issue => simp only [act, user]; repeat' split
               all_goals first | contradiction | (refine F (.refl a fun o u => ?_); obtain ⟨_, -, u⟩ := mem_flatMap.1 u; obtain ⟨_, -, rfl⟩ := mem_map.1 u; trivial) | exact F (.refl a)
    | pay x =>
      simp only [act, user]; split; exact F (.refl a); (repeat' split) <;> first | exact F (.refl a) | contradiction
      rename_i k o; cases e : find? _ s.pend.reverse
      · cases find? _ s.pend; exact F' (pay_fr ok.1 a mb r o ok.2.1); exact F' (pay_fr (ok.2.2 _).1 a mb r o (ok.2.2 _).2)
      · have := find?_some e; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact F (go_fr a mb r o (mem_reverse.1 (mem_of_find?_eq_some e)) (this.1.1 ▸ ok.2.1))
    | go w i =>
      simp only [act, user]; split; exact F (.refl a)
      · split; exact F (.refl a); split; rotate_left; exact F (.refl a); split; rotate_left; exact F (.refl a)
        have nd {p} : Dumb (.user (.go w i)) → p := by rename_i z _; cases z; nofun
        have a2 := a.of { s with ok := c.now / 1000 }; have m2 : Am Z c v { s with ok := c.now / 1000 } := m; have r2 : Rids Z { s with ok := c.now / 1000 } := r; erw [show s.pend = State.pend { s with ok := c.now / 1000 } from rfl]
        generalize ({ s with ok := c.now / 1000 } : State E) = t at a2 m2 r2; cases o : t.on c
        · rw [each_off (care_off o)]; exact ⟨nd, .inr rfl, (((Fr.refl (o := []) a2).then (bal_fr a2)).res b ⟨.refl, .inr o, nofun, nofun⟩).2.2⟩
        · cases m2.on o; have g := (cares ar tn a2 m2.amb r2 o b).thenF (f := bal c) fun _ _ _ x _ => bal_fr x
          exact ⟨nd, .inr g.1, Rs.mono g.2.2 fun ψ w => ⟨w.1, .inl w.2.1, nofun, nofun⟩⟩
      rename_i k o; cases w <;> dsimp only <;> first | exact ok.elim | exact F (.refl a) | skip
      · split; exact F (x := (_, [])) ⟨a.of _ rfl rfl rfl rfl, rfl, rfl, nofun⟩; exact F (.refl a)
      · cases e : Option.bind _ _; exact F (.refl a); obtain ⟨y, e, f⟩ := Option.bind_eq_some_iff.1 e; have := ok y (Option.filter_eq_some_iff.1 e).1 _ _ f; exact F' (pay_fr this.1 a mb r o this.2)
end LedgerRules.ConsentProgram.PressSources
