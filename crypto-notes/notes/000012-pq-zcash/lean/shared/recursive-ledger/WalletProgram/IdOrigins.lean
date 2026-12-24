import WalletProgram.CalmWindowLaws
import WalletProgram.ConsentGame
import WalletProgram.OnceWorldSide
/-! Where job ids, file names and press requests come from. -/
namespace LedgerRules.ConsentProgram.PressSources
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Cfg Net WInv Le HE Pre)
section
variable {E : Env} {c : Ctx E} {s : State E} {q : E.Q} {J : E.I → E.I → Prop}
def JH (J : E.I → E.I → Prop) (s : State E) : Prop := ∀ h ∈ s.held, J h.1 h.2.q.rid
def Aj (J : E.I → E.I → Prop) (c : Ctx E) (z : Option (E.K × View E.sys × Nat × Nat)) : Prop := ∀ k ∈ z, ∀ x, J (E.hash "job" [E.saltOf k.1 c.co, x, k.2.1.tip]) x
theorem JH.fil (a : JH J s) {f t} (e : State.held t = s.held.filter f) : JH J t := fun h m => a h (mem_filter.1 (e ▸ m)).1
theorem JH.cons (a : JH J s) {f h t} (e : State.held t = h :: s.held.filter f) (j : J h.1 h.2.q.rid) : JH J t := fun y m => by rw [e] at m; exact (mem_cons.1 m).elim (· ▸ j) fun m => a y (mem_filter.1 m).1
theorem JH.form (a : JH J s) (b : Aj J c s.z.kv) {f n} : JH J (form c s q f n).1 := by
  unfold LedgerRules.ConsentProgram.form; split; exact a; rename_i k o; dsimp only; split; exact a
  rename_i e; obtain ⟨-, -, -, -, rfl⟩ := out_eq (made_eq (Option.filter_eq_some_iff.1 e).1).1; have j := b _ (Option.mem_map_of_mem _ (on_core' o)) q.rid
  split; exact (a.fil (t := { s with held := _ }) rfl).cons rfl j; exact a.cons rfl (by cases n <;> exact j)
theorem JH.poll (a : JH J s) : JH J (poll c s q).1 := by unfold LedgerRules.ConsentProgram.poll; split <;> exact a
theorem JH.care (a : JH J s) (b : Aj J c s.z.kv) : JH J (care c q s).1 := by
  unfold LedgerRules.ConsentProgram.care; split; exact a; dsimp only; repeat' split
  all_goals first | exact a | exact a.form b | exact a.poll | exact JH.form (by exact a) (by exact b)
theorem JH.fire (a : JH J s) (b : Aj J c s.z.kv) {h} (j : J h.1 h.2.q.rid) : JH J (fire c h s).1 := by
  unfold LedgerRules.ConsentProgram.fire; split; rotate_left; exact a; dsimp only; repeat' split
  all_goals first | exact a | exact a.cons rfl j | exact a.fil rfl | exact JH.form (a.fil rfl) (by exact b)
theorem JH.each {α} {f : α → State E → R E} {l} (m : ∀ a t, Mu c t.z (f a t)) (h : ∀ x ∈ l, ∀ t, JH J t → Aj J c t.z.kv → JH J (f x t).1) (a : JH J s) (b : Aj J c s.z.kv) : JH J (each l s f).1 ∧ Aj J c (each l s f).1.z.kv :=
  fold_ind (Q := fun r : R E => JH J r.1 ∧ Aj J c r.1.z.kv) (fun r x u p => ⟨h x u _ p.1 p.2, by show Aj J c (f x r.1).1.z.kv; rw [(m x r.1).1]; exact p.2⟩) ⟨a, b⟩
theorem JH.fires (a : JH J s) (b : Aj J c s.z.kv) : let x := (LedgerRules.ConsentProgram.each s.held s (LedgerRules.ConsentProgram.fire c)).1; JH J x ∧ Aj J c x.z.kv := a.each (fun _ _ => fire_mu) (fun h m _ x y => x.fire y (a h m)) b
theorem JH.cares (a : JH J s) (b : Aj J c s.z.kv) {l} : JH J (LedgerRules.ConsentProgram.each l s (LedgerRules.ConsentProgram.care c)).1 := (a.each (fun _ _ => care_mu) (fun _ _ _ x y => x.care y) b).1
theorem JH.side (a : JH J s) {m} : JH J (side c s m).1 := by unfold LedgerRules.ConsentProgram.side; split <;> exact a
theorem JH.tend (a : JH J s) {k} (b : Aj J c (tend c s k).1.z.kv) : JH J (tend c s k).1 := by
  rw [tend_mu.1] at b; unfold LedgerRules.ConsentProgram.tend; extract_lets p u t; have := (JH.side (c := c) (m := none) (a.fil (t := t) rfl)).fires (by rw [side_mu.1]; exact b); exact this.1.cares this.2
theorem JH.go (a : JH J s) (b : Aj J c s.z.kv) {k} (o : s.on c = some k) : JH J (go c s k q).1 := by
  unfold LedgerRules.ConsentProgram.go; dsimp only; split; exact JH.form (by exact a) (by rintro _ ⟨⟩; exact b (k.k, k.v, k.time, k.got) (Option.mem_map_of_mem _ (on_core' o))); exact JH.poll (by exact a)
theorem JH.pay (a : JH J s) {k x} : JH J (pay c s k x).1 := by
  unfold LedgerRules.ConsentProgram.pay; repeat' (first | split | dsimp only)
  all_goals first | exact a | exact JH.poll (by exact a)
theorem elim_jh {α} {o : Option α} {a : R E} {f} (x : JH J a.1) (y : ∀ u, JH J (f u).1) : JH J (o.elim a f).1 := by cases o; exact x; exact y _
theorem JH.made (a : JH J s) {j w k} : JH J (act c s (.made j w k)).1 := by
  simp only [act]; split; rotate_left; exact a; rename_i e; have := a _ (lk_mem (Option.filter_eq_some_iff.1 e).1)
  cases s.file _ <;> exact elim_jh (a.fil rfl) fun _ => a.cons rfl this
theorem JH.keys (a : JH J s) {k} : JH J (keys s k).1 := by unfold LedgerRules.ConsentProgram.keys; split <;> exact a
theorem JH.act (a : JH J s) (b : Aj J c s.z.kv) {i} (d : Aj J c (act c s i).1.z.kv) : JH J (act c s i).1 := by
  cases i
  case made => exact a.made
  case wake => exact (a.fires b).1
  case proved => simp only [LedgerRules.ConsentProgram.act]; split; rotate_left; exact a; rename_i e; have := a _ (lk_mem (Option.filter_eq_some_iff.1 e).1); exact a.cons rfl this
  case blocks | feed => simp only [LedgerRules.ConsentProgram.act] at d ⊢; split at d; exact a; exact JH.tend (by exact a) d
  case user u =>
    cases u <;> simp only [LedgerRules.ConsentProgram.act, user] <;> repeat' (first | split | dsimp only)
    all_goals first | exact a | exact a.side | exact fun _ m => absurd m not_mem_nil | exact JH.cares (by exact a) (by exact b) | contradiction | exact elim_jh a.pay fun _ => a.go b ‹_› | exact elim_jh a fun _ => a.go b ‹_› | exact elim_jh a fun _ => a.pay | skip
    rename_i i; cases s.file i; exact a; exact a.fil rfl
  all_goals simp only [LedgerRules.ConsentProgram.act, R.then]; repeat' (first | split | dsimp only)
  all_goals first | exact a | exact a.side | exact JH.form (by exact a) (by exact b) | exact JH.poll (by exact a) | exact elim_jh a fun _ => JH.keys (by exact a)
theorem step_held {i} : (step c s i).1.held = (act c (wk c s) i).1.held := by show ((act c (wk c s) i).then _).1.held = _; unfold R.then; dsimp only; split <;> rfl
theorem JH.wk (a : JH J s) : JH J (wk c s) := by unfold LedgerRules.ConsentProgram.wk; split; exact nofun; exact a
theorem ok_step (a : 1000 * s.ok ≤ s.seen) (i) : 1000 * (step c s i).1.ok ≤ (step c s i).1.seen := by
  obtain ⟨_, _, o, _, _, _, f, -, p, -⟩ := step_misc (c := c) (s := s) i; rw [step_seen, show (step c s i).1.ok = o from congrArg (·.2.2.2.1) f.1]
  rcases p with rfl | ⟨rfl, -⟩; unfold LedgerRules.ConsentProgram.wk; split; exact Nat.zero_le _; (rename_i z; unfold slept at z; dsimp only; omega); omega
end
variable {N : Net} {E : Env} {L : Link N E} {g : Cfg N} {S : Read (N := N) (E := E)} {U : Univ L.prog} {G : HushGames.Env N}
section
variable {Q : State (L.env g) → Prop} {n co} (hs : ∀ a s i, Q s → Q (step ⟨n, n, co, a⟩ s i).1) {h : Host L g} {a : L.Eg → E.A}
include hs
theorem emit_q (h : Host L g) (o) (x : Q h.s) : Q (h.emit n co a o).s := by
  unfold Host.emit; repeat' split
  all_goals first | exact x | exact hs _ _ _ x
theorem run_q (x : Q h.s) {i} : Q (h.run n co a i).s := fold_ind (Q := fun b : Host L g => Q b.s) (fun b o _ => emit_q hs b o) (hs _ _ i x)
theorem runs_q {α} {f : Host L g → α → Host L g} (x : ∀ b y, Q b.s → Q (f b y).s) (l : List α) {b : Host L g} (y : Q b.s) : Q (l.foldl f b).s := fold_ind (Q := fun b : Host L g => Q b.s) (fun b o _ => x b o) y
theorem lane_q (x : Q h.s) {m} : Q (h.lane n co m).s := runs_q hs (fun _ _ y => run_q hs y) _ x
attribute [local irreducible] Host.run Host.lane in
theorem hstep_q (x : Q h.s) (i) : Q (h.step n co i).s := by
  unfold Host.step; dsimp only; split
  case h_1 => split; rotate_left; exact x; split; refine run_q hs (run_q hs ?_); all_goals refine run_q hs (runs_q hs ?_ _ ?_); exact fun _ _ y => run_q hs y; exact x
  case h_2 => cases Option.bind _ _; exact x; exact run_q hs (by exact x)
  case h_6 => cases h.s.core; exact x; exact run_q hs x
  all_goals first | exact x | exact run_q hs x | exact lane_q hs x | exact run_q hs (lane_q hs x) | exact runs_q hs (fun _ _ y => run_q hs y) _ x
end
theorem seen_step {h : Host L g} {n co u x} (l : u ≤ n) : (u ≤ h.s.seen → u ≤ (h.step n co x).s.seen) ∧ (x = .tick → (h.step n co x).s.seen = n) :=
  ⟨(hstep_q (Q := fun s => u ≤ s.seen) (fun _ _ _ _ => step_seen.symm ▸ l) · x), by
    rintro rfl; have := (run_misc (h := h.lane n co none) (now := n) (co := co) (a := (L.ora · [] [] [])) (i := .wake)).1; exact (congrArg (·.2.2.1) this).trans step_seen⟩
/-- for Mid.pure -/
theorem ok_pure : (∀ g fs a r, let s := (L.prog.boot g fs a r).1.2.s; 1000 * s.ok ≤ s.seen) ∧ ∀ (x : L.prog.St) t co i, 1000 * x.2.s.ok ≤ x.2.s.seen → let s := (L.prog.step x t co i).1.2.s; 1000 * s.ok ≤ s.seen :=
  ⟨fun g _ _ _ => by
    simp only [Link.prog]; split; refine run_q (Q := fun s => 1000 * s.ok ≤ s.seen) (fun _ _ i x => ok_step x i) ?_
    all_goals exact fold_ind (Q := fun b : Host L g => 1000 * b.s.ok ≤ b.s.seen) (fun b o _ => emit_q (Q := fun s => 1000 * s.ok ≤ s.seen) (fun _ _ i x => ok_step x i) b o) (Nat.le_refl _),
   fun x _ _ i y => hstep_q (Q := fun s => 1000 * s.ok ≤ s.seen) (h := { x.2 with out := [] }) (fun _ _ i x => ok_step x i) y i⟩
variable (U) in
def Fi (p : E.I × E.I × E.P) : Prop := ∃ co, U.word co ∧ p.1 = E.hash "file" [L.dn co, E.txid p.2.2]
variable (U) in
def JI (h : Host L g) : Prop := JH (E := L.env g) (Jc (E := E) L U) h.s ∧ (∀ p ∈ h.s.sig.pl, Fi U p) ∧ ∀ f ∈ h.fs, ∀ q ∈ f.2.2.2.1, Fi U q.id
variable (U) in
def GJ (w : World L.prog) : Prop := ∀ z ∈ w.recs, z.lie = false → ∀ a j x, z.q = (a, .press j x) → z.use = true ∧ ∃ k p, U.plan k p.2.2 ∧ Fi U p ∧ p.1 = j ∧ L.about x = L.up (E.txid p.2.2)
variable (Λ : Laws L S U G) {w v z : World L.prog} {e : HE L.prog} {h0 b b' : Host L g} {V V' x co i c}
include Λ
theorem JobIdSource.new (cx : Cx U G w e h0 x co) (m : M S U G w e b V) (m' : M S U G w e b' V') (cc : c.co = co) (μ : Mic S U G w e b V c i b' V') : ∀ p ∈ b'.s.sig.pl, p ∈ b.s.sig.pl ∨ (b.s.core = none ∧ ∃ f ∈ b.fs, ∃ q ∈ f.2.2.2.1, p = q.id) ∨
    Fi U p ∧ ∃ y, Says (wk c b.s) i y ∧ p.2.1 = E.aid y := fun p u => by
  rw [μ.sig] at u; by_cases n : (wk c b.s).core = none
  · have nb := kv_none.1 (μ.kv ▸ kv_none.2 n); cases ck : (step c b.s i).1.core; (have := (m'.nil (kv_none.1 (μ.sig ▸ kv_none.2 ck))).2.1; rw [← μ.sig] at u; simp [State.sig, this] at u)
    have := (μ.st.boot n _ ck).2.1; rw [show (wk c b.s).load = L.load g b.fs from (congrArg Sig.load μ.wk.1).trans (m.nil nb).2.2] at this; simp only [State.sig, this, shut_id, Link.load, Option.map_map] at u
    cases f : find? _ b.fs <;> rw [f] at u; cases u; obtain ⟨q, a, rfl⟩ := mem_map.1 u; exact .inr (.inl ⟨nb, _, mem_of_find?_eq_some f, q, a, rfl⟩)
  rcases μ.st.news n p u with u | ⟨y, _, q, u', rfl, -⟩; exact .inl (wk_pl.1 ▸ u)
  obtain ⟨-, s, -, k, -, _, _, _, -, -, -, t⟩ := (μ.st.outs _ u').resolve_left id; simp only [St.build, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at t; obtain ⟨-, _, -, rfl⟩ := t
  exact .inr (.inr ⟨⟨_, cx.co, by rw [Λ.C.du, ← cc]⟩, y, s, rfl⟩)
theorem JI.step (cx : Cx U G w e h0 x co) (m : M S U G w e h0 V) (j : JI U h0) : JI U (h0.step (1000 * w.now) co x) :=
  let ⟨_, _, _, q⟩ := pstep Λ (Q := fun b _ => JI U b) cx m (fun b p q _ => by unfold JI; rw [p, q]; exact j) fun {b V i hs sg pf c b' V'} m _ j _ cc μ m' => by
    have cc : c.co = co := cc ▸ rfl; have A {b : Host L g} {V} (m : M S U G w e b V) : Aj (E := L.env g) (Jc (E := E) L U) c b.s.sig.kv := fun k u x => let ⟨h, ⟨a, p, q, _⟩, _⟩ := m.key k u; ⟨g, _, _, a, h, cx.co, cx.wi.ch a p, by rw [q, Λ.C.du, Λ.C.du, cc]⟩
    refine ⟨?_, fun p u => (JobIdSource.new Λ cx m m' cc μ p u).elim (j.2.1 p) (·.elim (fun ⟨_, f, a, q, b, e⟩ => e ▸ j.2.2 f a q b) (·.1)), μ.em.2.1.rest.1 ▸ j.2.2⟩
    have : JH (E := L.env g) (Jc (E := E) L U) (LedgerRules.ConsentProgram.step c b.s i).1 := by
      unfold JH; rw [step_held]; exact j.1.wk.act (by have := A m; rwa [← μ.kv] at this) (by have := A m'; rw [μ.sig] at this; simpa only [State.sig, State.z, step_core] using this)
    obtain ⟨_, _, _, rfl⟩ := μ.eq; refine fold_ind (Q := fun b : Host L g => JH (E := L.env g) (Jc (E := E) L U) b.s) (fun b o _ y => ?_) this
    unfold Host.emit; repeat' split
    all_goals first | exact y | (unfold JH; rw [step_held]; exact y.wk.made)
  q
omit Λ in
theorem GJ.to (a : GJ U w) (n : ∀ r ∈ v.recs, r.lie = true ∨ ∃ s ∈ w.recs, s.lie = r.lie ∧ s.q = r.q ∧ s.use = r.use) : GJ U v := fun r m l _ _ _ e =>
  let ⟨s, u, x, y, z⟩ := (n r m).resolve_left (by simp [l]); z ▸ a s u (x.trans l) _ _ _ (y.trans e)
omit Λ in
theorem GJ.of (a : GJ U w) (n : ∀ r ∈ v.recs, r.lie = true ∨ r.e ∈ w.recs.map (·.e)) : GJ U v := a.to fun r m => (n r m).imp_right fun u => let ⟨s, u, x⟩ := mem_map.1 u; ⟨s, u, congrArg (·.lie) x, congrArg (·.q) x, congrArg (·.use) x⟩
theorem GJ.emit {n co x y l} {h : HushGames.Host L.prog} (a : Hot S U G z w n h V) (le : Le (HushGames.emit G n co w y) z) (f : Fact U G w h.e x h.st.2 y) (k : KC w h.e V (y :: l)) (j : JI U h.st.2) (d : GJ U w) : GJ U (HushGames.emit G n co w y) := by
  by_cases o : ∀ m j q, y ≠ .ask m j q; exact d.of fun r m => .inr (mem_map_of_mem ((HushGames.emit_once (E := G) (co := co) a.at' o).2.1 ▸ m))
  simp only [Classical.not_forall, Classical.not_not] at o; obtain ⟨m, i, q, rfl⟩ := o
  have ee : HushGames.emit G n co w (.ask m i q) = HushGames.onAsk G w n h ((w.chain (L.prog.tip h.st)).getD []) co m i q := by unfold HushGames.emit; rw [a.at']
  obtain ⟨-, -, ⟨r, r1, -, r2, -, r3⟩, -⟩ := HushGames.ask_eq (E := G) (w := w) (h := h) (m := m) (id := i) (q := q) (i := n) (co := co) (c := (w.chain (L.prog.tip h.st)).getD []); rw [← ee] at r1
  intro t mu u a' j' y e; rcases mem_append.1 (r1 ▸ mu) with s | s; exact d t s u a' j' y e
  cases mem_singleton.1 s; rw [r2] at e; obtain ⟨-, τ, c⟩ := k; have iy := c.item _ mem_cons_self
  cases f with
  | dull d => exact d.elim | key p => cases e; exact p.elim | shw => cases e
  | @press k0 p _ c a' rd lt pm md cd =>
    cases e; obtain ⟨t, t1, -⟩ := arm_of iy.1; obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, bd, -⟩, _, _, _, _, wa⟩ := a.blt Λ lt.1 pm
    refine ⟨?_, k0.1, p, ?_, j.2.1 p pm, rfl, (Λ.P.about ..).1⟩
    · rw [r3]; unfold HushGames.actOf HushGames.keyS; have dr {s} := a.drew (s := s) le; generalize HushGames.scr G w h m (h.st.1.grp, .press p.1 (E.req a' k0.1 p.2.2 rd _)) = sc at dr; rw [t1, wa]; cases sc; rfl
      obtain ⟨_, _, -, d⟩ := dr rfl; have := Λ.K.kind d; rename_i s _ _; cases s <;> first | rfl | exact this.elim
    · obtain ⟨k1, b1, rfl⟩ := Option.map_eq_some_iff.1 lt.1; obtain ⟨q, b2, rfl⟩ := mem_map.1 pm; exact ⟨_, h.st.2, a.j.u, ⟨k1, b1, rfl⟩, ⟨q, b2, rfl⟩, _, _, _, _, _, _, _, bd⟩
def plugJ (p : Plug S U G) (kc : ∀ {w e V l}, p.K w e V l → KC w e V l) : Plug S U G where
  Gl w := p.Gl w ∧ GJ U w; F w f := p.F w f ∧ ∀ q ∈ f.2.2.2.1, Fi U q.id; R w e V := p.R w e V ∧ JI U e.st.2; K w e V l := p.K w e V l ∧ JI U e.st.2
  nil := ⟨p.nil, fun _ m => nomatch m⟩
  fle a h := ⟨p.fle a h.1, h.2⟩
  rle a b c h := ⟨p.rle a b c h.1, h.2⟩
  eqv a := ⟨.imp (p.eqv a).1 (·.of fun _ m => .inr (a.same.2.2.2.2.1 ▸ mem_map_of_mem m)), fun h => ⟨(p.eqv a).2 h.1, h.2⟩⟩
  soft a b c := .imp (p.soft a b c) (·.of fun r m => let ⟨_, e, q⟩ := a.recs; (mem_append.1 (e ▸ mem_map_of_mem m)).symm.imp_left fun m => (q r.e m).1)
  answer c wi l f := .imp (p.answer c wi l f) (·.to fun r m => .inr <| by
    rcases HushGames.answer_eq.2.2.2 with ⟨b, -⟩ | ⟨s, _, _, _, _, y, -, b⟩ <;> rw [b] at m; exact ⟨r, m, rfl, rfl, rfl⟩
    rcases mem_or_eq_of_mem_set m with m | rfl; exact ⟨r, m, rfl, rfl, rfl⟩; exact ⟨s, mem_of_getElem? y, rfl, rfl, rfl⟩)
  mine q s m u d wi ci l f := .imp (p.mine q s m u d wi ci l f) (·.of fun _ x => .inr (mem_map_of_mem (HushGames.mine_eq.1 ▸ x)))
  disk := fun {w e V} j r f u => ⟨p.disk j r.1 f u, by
    have c := r.2; generalize e.st = s at c u; simp only [Link.prog, State.disk] at u; cases z : s.2.s.core <;> rw [z] at u; exact c.2.2 f u
    cases mem_singleton.1 u; exact fun q t => c.2.1 _ (mem_map_of_mem t)⟩
  boot wi j g n s c a sh f o h x y := ⟨p.boot wi j g.1 n s c a sh (fun t m => (f t m).1) o (h.imp_right fun ⟨s, V, a, b, c⟩ => ⟨s, V, a, b.1, c⟩) x y,
    fun h m => let ⟨_, u, _⟩ := j.m.inv.held h m; (nomatch (kv_none.2 n).symm.trans u), by simp [State.sig, (j.m.nil n).2.1], fun t m => (f t m).2⟩
  step l f s g j r pre bk := fun cx m => let ⟨V, a, b, c⟩ := p.step l f s g.1 j r.1 pre bk cx m; ⟨V, a, b, fun x y => ⟨c x y, JI.step Λ cx m r.2⟩⟩
  emit := fun {z w n co h V x y l} a le f c g k => have t := p.emit a le f c g.1 k.1; ⟨⟨t.1, g.2.emit Λ a le f (kc k.1) k.2⟩, fun u m => ⟨t.2 u m, by
    obtain ⟨_, s, e, -⟩ := ((HushGames.emit_ef (E := G) (co := co) a.at' y).1.get a.at').1; cases m.symm.trans s; rw [show u.e.st = h.e.st from (congrArg HE.st e :)]; exact k.2⟩⟩
  done k := ⟨p.done k.1, k.2⟩
variable {h : HushGames.Host L.prog}
omit Λ in
/-- the Job part of BK.held -/
theorem bf_job (j : J S U G w h.e V) (i : JI U h.st.2) : ∀ y ∈ h.st.2.s.held, Job L U y.1 y.2.q.rid := fun y m =>
  let ⟨_, _, u, _⟩ := j.m.inv.held y m; let ⟨q, a, b⟩ := mem_map.1 u; ⟨⟨_, _, j.u, q, a, congrArg (·.1) b⟩, i.1 y m⟩
omit Λ in
/-- BF.nay, given that a file's name fixes its txid -/
theorem bf_nay (fl : ∀ {k k' p p'}, U.plan k p.2.2 → U.plan k' p'.2.2 → Fi U p → Fi U p' → p.1 = p'.1 → E.txid p.2.2 = E.txid p'.2.2) (j : J S U G w h.e V) (i : JI U h.st.2) (k : KC w h.e V []) (d : GJ U w) :
    ∀ z ∈ w.recs, z.lie = false → ∀ a x, ∀ q ∈ h.st.2.s.pend, z.q = (a, .press q.rid x) → z.use = true ∧ w.asked z.id (L.up (E.txid q.plan)) ∧ w.asked (L.unaid q.aid) (L.up (E.txid q.plan)) := fun z m l a x q u e => by
  obtain ⟨s, k', p, p1, p2, p3, p4⟩ := d z m l _ _ _ e; obtain ⟨-, _, c⟩ := k; have mq := mem_map_of_mem (f := Env.Q.id) u
  cases ck : h.st.2.s.core; (have := (j.m.nil ck).2.1; erw [this] at u; cases u)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, bd, -⟩ := ((j.m.inv.pend q u).2 _ (kv_mem ck)).1
  have := fl (p' := q.id) p1 ⟨_, h.st.2, j.u, ⟨_, ck, rfl⟩, ⟨q, u, rfl⟩, _, _, _, _, _, _, _, bd⟩ p2 (i.2.1 _ mq) p3
  exact ⟨s, any_eq_true.2 ⟨z, m, by rw [s, e, ← this, ← p4]; simp [Link.prog]⟩, (c.ask _ mq).resolve_right fun ⟨_, _, _, s, _⟩ => nomatch s⟩
/-- BF.old -/
theorem bf_old (sa : ∀ p x, E.aid (E.same p x) = E.aid x) {p : Plug S U G} (kc : ∀ {w e V}, p.R w e V → KC w e V []) {n co x m i r} (R : Rest p w none) (wi : WInv U G w) (a : w.hosts[n]? = some h) (pre : Pre G w h x) (uc : U.word co) (l : Le (HushGames.feed G n co w x) z) (fin : HushGames.Fin U G z)
    (ar : h.armed ≠ []) (ni : ∀ a g hd, x ≠ .act i a g hd) (ak : .ask m i r ∈ (L.prog.step h.st w.now co x).2) : (w.first (L.prog.about r)).isSome := by
  have lw := (HushGames.feed_fm n co w x).le.trans l; obtain ⟨b, bk, e⟩ := HushGames.feed_eq (E := G) (co := co) (x := x) a; rw [e] at l; obtain ⟨V, j, rj⟩ := R.hosts h (.inr ⟨n, nofun, a⟩)
  have lt := (List.getElem?_eq_some_iff.1 a).1; obtain ⟨s, s1, s2, s3⟩ := HushGames.close_snap (E := G) (co := co) lt; have s1 := l.snaps s1; have us := fin.ins.st s s1
  have ok : (∀ o ∈ h.ok, ∃ o' ∈ b.ok, o ≤ o') ∧ ∀ o ∈ b.ok, o ≤ w.now := by
    have := R.ok h (mem_append_left _ (mem_of_getElem? a)); rw [bk.ok]; split; exact ⟨fun o u => ⟨_, rfl, this o u⟩, by simp⟩; exact ⟨fun o u => ⟨o, u, Nat.le_refl _⟩, this⟩
  have b1 : b.own = h.own ∧ b.grp = h.grp ∧ b.born = h.born := ⟨(congrArg HE.own bk.e :), (congrArg HE.grp bk.e :), (congrArg HE.born bk.e :)⟩; have b2 : b.e.last = w.now := (congrArg HE.last bk.e :)
  have own : Own G w b.e h.st.1 := by
    rw [bk.e]; refine ⟨j.own.cfg, j.own.own, fun y u => (mem_append.1 (bk.heard ▸ u)).elim (fun u => ?_) (j.own.heard y), Nat.le_refl _⟩
    split at u; rotate_left; cases u; simp only [Pre, HushGames.heardOk, Bool.and_eq_true, all_eq_true, any_eq_true, Option.any_eq_true, beq_iff_eq] at pre
    obtain ⟨c, c1, t, c2, c3⟩ := pre.1 y u; cases c <;> cases c2; exact ⟨_, _, c1, c3⟩
  have mm := j.m.to (e' := b.e) ⟨b1.1, b1.2.1⟩ (show _ ⊆ b.heard from bk.heard ▸ subset_append_right ..) (b2 ▸ j.own.last) ok.1 (by rw [bk.e]; exact j.m.shown)
  have cx : Cx U G w b.e { h.st.2 with out := [] } x (L.dn co) := ⟨wi, R.ci, (fin.ins.le lw).act, own, b2, rfl, ⟨h.st.2, j.u, rfl, rfl⟩, by have := us.1; rw [s2.1] at this; exact this,
    fun q => by subst q; exact ⟨us.2 _ _ _ _ _ _ (s3 _ rfl), show _ ⊆ b.heard from bk.heard ▸ subset_append_left ..⟩, fun q => by subst q; exact pre.1, fun q => by
      subst q; rw [bk.e]; rcases pre with ⟨t, t1, rfl, t2, t3⟩ | ⟨-, t1, t2⟩; rotate_left; exact ⟨fun _ u => (nomatch t1.symm.trans u), t2⟩
      obtain ⟨_, y, y1, y2, -⟩ := wi.rc _ (mem_map_of_mem t1) _ t2; exact ⟨fun _ u => ⟨y, t.id, mem_map.2 ⟨t, t1, by rw [HushGames.Rec.ess, t2, t3.trans u, show t.scr = _ from y2]; rfl⟩⟩, HushGames.sigOk_ans t1 t2⟩,
    fun q => by subst q; exact bk.ok, (Λ.C.ud co).symm ▸ uc⟩
  obtain ⟨c0, τ, c⟩ := kc rj; have sh : h.e.shown ≠ none := fun s => ar (map_eq_nil_iff.1 (c0 s)); obtain ⟨_, sv⟩ := Option.ne_none_iff_exists'.1 sh; obtain ⟨k0, u0, -⟩ := j.m.shown _ sv
  obtain ⟨_, m', f, -, q⟩ := pstep Λ (Q := fun d _ => d.s.sig.kv ≠ none ∧ ∀ p ∈ d.s.sig.pl, p ∈ h.st.2.s.sig.pl ∨ ∃ j a g hd, x = .act j a g hd ∧ p.2.1 = L.aid j) cx ⟨mm.inv, mm.nil, mm.fs, mm.key, mm.hs, mm.seen, mm.ok, mm.top, mm.found, mm.shown, mm.cd, mm.via⟩
    (fun d e _ _ => by rw [e]; exact ⟨(nomatch ·.symm.trans u0), fun _ => .inl⟩) fun {d V y hs sg pf c d' V'} m _ q al cc μ m' => by
    obtain ⟨k1, u1⟩ := Option.ne_none_iff_exists'.1 q.1; obtain ⟨_, u2, -⟩ := μ.key al.no.1 k1 u1; refine ⟨(nomatch ·.symm.trans u2), fun p u => ?_⟩
    rcases JobIdSource.new Λ cx m m' (cc ▸ rfl) μ p u with u | ⟨u, -⟩ | ⟨-, t, sy, u⟩; exact q.2 p u; exact absurd (kv_none.2 u) q.1
    refine .inr ?_; rw [u]; rcases sy with ⟨x0, rfl, sy⟩ | ⟨t0, tm, rfl, -, rd⟩ <;> cases al <;> try (rename_i z; simp at z; done)
    · rename_i la _ z; cases z.resolve_right (by simp); clear la; have la := ‹L.act .. = _›; exact ⟨_, _, _, _, rfl, by rw [← (Λ.P.aid (.act la)).1]; rcases sy with rfl | ⟨_, _, _, rfl⟩; rfl; exact sa ..⟩
    · rename_i _ _ z; obtain ⟨t1, m1, a1, e1⟩ := z.resolve_left nofun; injection e1 with _ e1; have := m.inv.sig.fn _ (wk_pl.1 ▸ show t0.id ∈ (wk c d.s).sig.pl from mem_map_of_mem tm) _ (mem_map_of_mem m1) e1
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, is, bd, ai, -⟩ := ((m.inv.pend t1 m1).2 _ u1).1
      exact ⟨_, _, _, _, rfl, (Λ.P.aid (.redo is bd ((show t0.plan = t1.plan from (Prod.mk.inj (Prod.mk.inj this).2).2) ▸ rd))).1.trans (ai.symm.trans a1)⟩
  generalize hy : HushGames.Out.ask m i r = y at ak; cases f y ak <;> cases hy
  · rename_i d; exact d.elim
  · exact absurd (by rw [← ‹b.e.shown = none›, bk.e]) sh
  · exact absurd (Option.some.inj ‹some x = _›) (ni _ _ _)
  · rename_i p _ _ _ _ pm _ _; rcases q p pm with u | ⟨_, _, _, _, rfl, u⟩; rotate_left; exact absurd (by rw [u, Λ.C.aid (cx.ua _ _ (cx.act rfl))]) (ni _ _ _)
    obtain ⟨t, t1, t2⟩ := any_eq_true.1 ((c.ask p u).resolve_right fun ⟨_, _, _, s, _⟩ => nomatch s); obtain ⟨o, t1⟩ := mem_iff_getElem?.1 t1; simp only [Bool.and_eq_true] at t2
    exact find?_isSome.2 ⟨(t, o), mem_zipIdx_iff_getElem?.2 t1, Bool.and_eq_true_iff.2 ⟨t2.1.1, beq_iff_eq.2 ((beq_iff_eq.1 t2.2).trans (Λ.P.about ..).1.symm)⟩⟩
end LedgerRules.ConsentProgram.PressSources
#print axioms LedgerRules.ConsentProgram.PressSources.plugJ
#print axioms LedgerRules.ConsentProgram.PressSources.bf_old
#print axioms LedgerRules.ConsentProgram.PressSources.ok_pure
