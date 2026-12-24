import WalletProgram.ServerViewRestore
/-! Fee and anchor of a release are a function of the plan and of the chains held at its releases. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
variable {E : Env}
abbrev Sg (E : Env) := Nat × Nat × E.I × Nat      -- fee, anchor, block id there, length
abbrev Vw (E : Env) := Array E.I × Nat × List Nat      -- ids, length, units
def sg (q : E.Q) : Option (Sg E) := q.last.map fun x => (q.fee, x.2.1, x.2.2, q.sent)
def vw (v : View E.sys) : Vw E := (v.ids, v.chain.length, v.chain.map E.units)
structure LawF (E : Env) where
  (f0 : E.P → Nat) (rigid : E.P → Prop)      -- rigid: the form shows no fee or anchor of the host's
  (fee : ∀ a k ch p n, E.fee0 a k ch p n = f0 p) (aim : ∀ {l p v a}, E.leave l p v a = true → rigid p ∨ a = E.aim l p v)
variable (Φ : LawF E)
def nxt (p : E.P) (v : Vw E) (o : Option (Sg E)) : Sg E := let pv := o.map fun x => (x.2.1, decide (v.1[x.2.1 - 1]? = some x.2.2.1)); let a := E.aim v.2.1 p pv
  (o.elim (Φ.f0 p) fun x => match (if x.2.2.2 < v.2.1 ∧ pv.any (!·.2) then .resend else E.retry p x.1 [(v.2.2.take (v.2.1 - x.2.2.2)).foldl max 0] v.2.1 x.2.2.2 a) with | .bump y => if (E.redo p y).isNone then y else x.1 | _ => x.1, a, v.1.getD (a - 1) E.gen, v.2.1)
def rep (p : E.P) : List (Vw E) → Option (Sg E) | [] => none | v :: r => some (nxt Φ p v (rep p r))
abbrev Id (E : Env) := E.I × E.I × E.P
abbrev idOf (q : E.Q) : Id E := (q.rid, q.aid, q.plan)
def State.pl (s : State E) : List (Id E) := s.pend.map idOf
def State.vs (s : State E) := (s.core.map (·.v), s.synced)
def Inj (l : List (Id E)) : Prop := ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 ∨ E.txid a.2.2 = E.txid b.2.2 → a = b
variable (γ : E.I → List (Vw E)) (vf : View E.sys)
def Fil (q : E.Q) : Prop := Φ.rigid q.plan ∨ sg q = rep Φ q.plan (γ (E.txid q.plan)) ∧ (q.last = none → q.fee = 0)
def Fst (p : E.P) (x : Nat) : Prop := Φ.rigid p ∨ (γ (E.txid p) = [] → x = Φ.f0 p)
def Hld (l : List (Id E)) (h : Held E) : Prop := idOf h.q ∈ l ∧ (∃ a k ch g, E.prove a k ch h.q.plan g h.q.fee h.m.an = some h.m.w) ∧ (∀ w ∈ h.w, E.is w.1 h.m.w = true) ∧ Fst Φ γ h.q.plan h.q.fee
def Cur (l : List (Id E)) (q : E.Q) : Prop := idOf q ∈ l ∧ Fil Φ γ q
structure Iv (s : State E) : Prop where (inj : Inj s.pl) (fil : ∀ q ∈ s.pend, Fil Φ γ q) (hld : ∀ h ∈ s.held, Hld Φ γ s.pl h.2)
def packs (o : List (Out E)) : List (E.Wi × E.Q) := o.filterMap fun | .pack _ w q _ => some (w, q) | _ => none
def put1 (x : E.I) : E.I → List (Vw E) := fun y => if y = x then vw vf :: γ y else γ y
def aft (l : List (E.Wi × E.Q)) : E.I → List (Vw E) := l.foldl (fun γ y => put1 γ vf (E.txid y.2.plan)) γ
def Pk (p : E.P) (w : E.Wi) (vs : List (Vw E)) : Prop := ∃ fee an a k ch g f, E.prove a k ch p g fee an = some f ∧ E.is w f = true ∧ (Φ.rigid p ∨ ∃ z, rep Φ p vs = some (fee, an, z))
def Outs (l : List (Id E)) : (E.I → List (Vw E)) → List (E.Wi × E.Q) → Prop
  | _, [] => True | γ, y :: r => (idOf y.2 ∈ l ∧ vf.due y.2 = true ∧ Pk Φ y.2.plan y.1 (vw vf :: γ (E.txid y.2.plan))) ∧ Outs l (put1 γ vf (E.txid y.2.plan)) r
def Res (s : State E) (r : R E) : Prop := Iv Φ (aft γ vf (packs r.2)) r.1 ∧ r.1.pl = s.pl ∧ r.1.vs = s.vs ∧ Outs Φ vf s.pl γ (packs r.2)
def Qt (s : State E) (r : R E) : Prop := Iv Φ γ r.1 ∧ r.1.pl = s.pl ∧ r.1.vs = s.vs ∧ packs r.2 = []
def Hv (s : State E) : Prop := ∀ v ∈ s.vs.1, s.vs.2 = true → v = vf
variable {Φ γ vf} {c : Ctx E} {s : State E} {q : E.Q}
theorem pa (x y : List (Out E)) : packs (x ++ y) = packs x ++ packs y := filterMap_append
theorem outs_app {l} : ∀ {a b γ}, Outs Φ vf l γ a → Outs Φ vf l (aft γ vf a) b → Outs Φ vf l γ (a ++ b) | [], _, _, _, y => y | _ :: _, _, _, x, y => ⟨x.1, outs_app x.2 y⟩
theorem Outs.mono {l l'} (h : l ⊆ l') : ∀ {a γ}, Outs Φ vf l γ a → Outs Φ vf l' γ a | [], _, x => x | _ :: _, _, x => ⟨⟨h x.1.1, x.1.2⟩, x.2.mono h⟩
theorem Qt.res {r} (h : Qt Φ γ s r) : Res Φ γ vf s r := ⟨h.2.2.2 ▸ h.1, h.2.1, h.2.2.1, h.2.2.2 ▸ trivial⟩
theorem Res.then {r f} (a : Res Φ γ vf s r) (b : Res Φ (aft γ vf (packs r.2)) vf r.1 (f r.1)) : Res Φ γ vf s (r.then f) := by
  simp only [Res, R.then, pa, aft, foldl_append]; exact ⟨b.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, outs_app a.2.2.2 (a.2.1 ▸ b.2.2.2)⟩
theorem Qt.then {r f} (a : Qt Φ γ s r) (b : Qt Φ γ r.1 (f r.1)) : Qt Φ γ s (r.then f) := ⟨b.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, by rw [R.then, pa, a.2.2.2, b.2.2.2]; rfl⟩
theorem Iv.cur (i : Iv Φ γ s) (m : q ∈ s.pend) : Cur Φ γ s.pl q := ⟨mem_map_of_mem m, i.fil q m⟩
theorem upd_pl (i : Inj s.pl) (m : idOf q ∈ s.pl) : (s.upd q).pl = s.pl := by
  simp only [State.pl, State.upd, map_map]; exact map_congr_left fun x u => by simp only [Function.comp]; split; exact (i _ (mem_map_of_mem u) _ m (.inl ‹_›)).symm; rfl
theorem Iv.of (i : Iv Φ γ s) {t : State E} (a : t.pl = s.pl) (b : ∀ q ∈ t.pend, Fil Φ γ q) (d : ∀ h ∈ t.held, h ∈ s.held ∨ Hld Φ γ s.pl h.2) : Iv Φ γ t := ⟨a ▸ i.inj, b, fun h m => a ▸ (d h m).elim (i.hld h) id⟩
theorem Iv.fup (i : Iv Φ γ s) (m : Fil Φ γ q) : ∀ x ∈ (s.upd q).pend, Fil Φ γ x := fun x u => by obtain ⟨y, v, rfl⟩ := mem_map.1 u; split; exact m; exact i.fil y v
theorem Qt.upd (i : Iv Φ γ s) (m : Cur Φ γ s.pl q) {t : State E} {o} (a : t.pend = (s.upd q).pend) (b : t.vs = s.vs) (d : ∀ h ∈ t.held, h ∈ s.held ∨ Hld Φ γ s.pl h.2) (e : packs o = []) : Qt Φ γ s (t, o) :=
  have z : t.pl = s.pl := (congrArg (map idOf) a).trans (upd_pl i.inj m.1); ⟨i.of z (a ▸ i.fup m.2) d, z, b, e⟩
theorem Qt.of (i : Iv Φ γ s) {t : State E} {o} (e : packs o = []) (d : ∀ h ∈ t.held, h ∈ s.held ∨ Hld Φ γ s.pl h.2 := by exact fun _ => .inl) (a : t.pend = s.pend := by rfl) (b : t.vs = s.vs := by rfl) : Qt Φ γ s (t, o) :=
  ⟨i.of (congrArg (map idOf) a) (a ▸ i.fil) d, congrArg (map idOf) a, b, e⟩
theorem no_pack {α} {l : List α} {f : α → Out E} (h : ∀ a, packs [f a] = []) : packs (l.map f) = [] := by
  induction l with | nil => rfl | cons a l i => exact (pa [f a] _).trans (append_eq_nil_iff.2 ⟨h a, i⟩)
theorem Cur.sent {l} (m : Cur Φ γ l q) (n d) : Cur Φ γ l { q with sent := if q.last.isSome then q.sent else n, deleg := d } := ⟨m.1, m.2.imp_right fun x => ⟨.trans (by unfold sg; cases q.last <;> rfl) x.1, x.2⟩⟩
theorem Fil.none (m : sg q = rep Φ q.plan (γ (E.txid q.plan))) : γ (E.txid q.plan) = [] ↔ q.last = none := by unfold sg at m; cases e : γ _ <;> cases f : q.last <;> simp_all [rep]
theorem arm_h {l j h w} (a : Hld Φ γ l h) (b : E.is w h.m.w = true) : ∀ y ∈ (arm c s j h w).1.held, y ∈ s.held ∨ Hld Φ γ l y.2 := fun y m =>
  (mem_cons.1 m).symm.imp (fun m => (mem_filter.1 m).1) fun e => by rw [e]; exact ⟨a.1, a.2.1, fun _ u => by cases u; exact b, a.2.2.2⟩
theorem form_qt (i : Iv Φ γ s) (m : Cur Φ γ s.pl q) {fee n} (f : Φ.rigid q.plan ∨ (γ (E.txid q.plan) = [] → fee = 0 ∨ fee = Φ.f0 q.plan)) : Qt Φ γ s (form c s q fee n) := by
  unfold form; split; exact .of i rfl
  rename_i k o; dsimp only; split; exact .upd i (m.sent ..) rfl rfl (fun _ => .inl) rfl
  rename_i y k' e; obtain ⟨e, -, an⟩ := made_eq (Option.filter_eq_some_iff.1 e).1; obtain ⟨-, p, -, -, rfl⟩ := out_eq e
  have h (t o z) : Hld Φ γ s.pl ⟨{ q with sent := k.v.chain.length, deleg := false, fee := if fee = 0 then E.fee0 c.a k.k k.v.chain q.plan (E.aim k.v.chain.length q.plan (prev k q)) else fee }, y, t, o, z, none⟩ :=
    ⟨m.1, ⟨_, _, _, _, by dsimp only; rw [an]; exact p⟩, nofun, f.imp_right fun f z => by dsimp only; split; exact Φ.fee ..; exact (f z).resolve_left ‹_›⟩
  split <;> refine .upd i (m.sent ..) rfl (by simp only [State.vs, arm, on_core o]; rfl) (fun x u => ?_) ?_
  · rename_i f'; exact (arm_h (h ..) (Option.filter_eq_some_iff.1 f').2 x u).imp_left fun u => (mem_filter.1 u).1
  · rfl
  · exact (mem_cons.1 u).symm.imp (fun u => (mem_filter.1 u).1) fun e => by rw [e]; cases n <;> exact h ..
  · cases q.deleg <;> rfl
theorem form_own (i : Iv Φ γ s) (m : Cur Φ γ s.pl q) {n} : Qt Φ γ s (form c s q q.fee n) := form_qt i m (m.2.imp_right fun x z => .inl (x.2 ((Fil.none x.1).1 z)))
theorem poll_qt (i : Iv Φ γ s) (m : Cur Φ γ s.pl q) : Qt Φ γ s (poll c s q) := by
  unfold poll; split; exact .of i rfl
  refine .upd i (m.sent _ q.deleg) rfl rfl (fun _ => .inl) ?_; generalize take _ _ = l; split; rfl; exact no_pack fun _ => rfl
theorem care_qt (i : Iv Φ γ s) (m : Cur Φ γ s.pl q) : Qt Φ γ s (care c q s) := by
  unfold care; split; exact .of i rfl
  dsimp only; repeat' split
  all_goals first | exact .of i rfl | exact form_own i m | exact poll_qt i m | (refine .then (.of i rfl) (form_own ⟨?_, ?_, ?_⟩ ?_); exact i.1; exact i.2; exact i.3; exact m) | skip
  · rename_i z; have := fun n => m.sent n q.deleg; simp only [Option.isNone_iff_eq_none.1 z, Option.isSome_none, Bool.false_eq_true, ite_false] at this ⊢; exact .upd i (this _) rfl rfl (fun _ => .inl) rfl
  · rename_i z; exact form_qt i m (m.2.imp_right fun x u => by rw [(Fil.none x.1).1 u] at z; cases z)
theorem Hld.put {l h x} (a : Hld Φ γ l h) : Hld Φ (put1 γ vf x) l h := ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.imp_right fun f z => f (by unfold put1 at z; split at z; cases z; exact z)⟩
theorem fire_res (i : Iv Φ γ s) (v : Hv vf s) {h} (a : Hld Φ γ s.pl h.2) : Res Φ γ vf s (fire c h s) := by
  unfold fire; split; rotate_left; exact (Qt.of i rfl).res
  rename_i k w u q o hw f; have m := i.cur (mem_of_find?_eq_some f); have e := i.inj _ m.1 _ a.1 (.inl (by simpa using find?_some f)); have e : q.plan = h.2.q.plan := congrArg (·.2.2) e
  have i' : Iv Φ γ { s with held := s.held.filter (·.1 ≠ h.1) } := i.of rfl i.fil fun _ u => .inl (mem_filter.1 u).1
  dsimp only; repeat' split
  · exact (Qt.of i rfl).res
  · exact (Qt.of i rfl (arm_h (h := { h.2 with z := pace c "late" s.held.length }) a (a.2.2.1 _ hw))).res
  rotate_left
  · exact (form_qt i' m (m.2.elim .inl fun x => (e ▸ a.2.2.2).imp_right fun y z => .inr (by rw [want, (Fil.none x.1).1 z]; exact y z))).res
  rename_i t; simp only [Bool.and_eq_true, decide_eq_true_eq, St.leave, St.gate] at t; have o' := (Option.filter_eq_some_iff.1 o).2; simp only [Bool.and_eq_true] at o'
  cases v k.v (by simp only [State.vs, on_core o]; rfl) o'.1.2
  have z : Φ.rigid q.plan ∨ rep Φ q.plan (vw k.v :: γ (E.txid q.plan)) = some (h.2.q.fee, h.2.m.an, k.v.ids.getD (h.2.m.an - 1) E.gen, k.v.chain.length) :=
    m.2.elim .inl fun x => (Φ.aim t.2).elim .inl fun y => (e ▸ a.2.2.2).imp_right fun g => by
      have n := Fil.none x.1; have t := t.1.1.2; rw [rep, ← x.1, y]; unfold want try' at t; unfold prev at *; unfold sg; cases l : q.last <;> rw [l] at t n; rw [g (n.2 rfl)]; rfl; rw [t]; simp only [map_take]; rfl
  have p := upd_pl (s := s) (q := { q with fee := h.2.q.fee, first := q.first <|> some h.2.m.an, last := (w, h.2.m.an, k.v.ids.getD (h.2.m.an - 1) E.gen), node := E.via q.node (pace c "via" (s.held.filter (·.1 ≠ h.1)).length), sent := k.v.chain.length }) i.inj m.1
  obtain ⟨_, _, _, _, pr⟩ := a.2.1
  refine ⟨⟨p ▸ i.inj, fun x u => ?_, fun x u => p ▸ (i'.hld x u).put⟩, p, rfl, ⟨m.1, t.1.2.1.1.1.2, _, _, _, _, _, _, _, e ▸ pr, a.2.2.1 _ hw, z.imp_right (⟨_, ·⟩)⟩, trivial⟩
  obtain ⟨y, u', rfl⟩ := mem_map.1 u; show Fil Φ (put1 γ k.v (E.txid q.plan)) _; unfold Fil put1; split
  · rw [if_pos rfl]; exact z.imp_right (⟨·.symm, nofun⟩)
  · rename_i n; rw [if_neg fun t => n (congrArg (·.1) (i.inj _ (mem_map_of_mem u') _ m.1 (.inr t)))]; exact i.fil y u'
theorem Hld.aft {l h} : ∀ {a γ}, Hld Φ γ l h → Hld Φ (aft γ vf a) l h | [], _, x => x | _ :: a, _, x => Hld.aft (a := a) x.put
theorem fires_res (i : Iv Φ γ s) (v : Hv vf s) : Res Φ γ vf s (each s.held s (fire c)) := by
  suffices ∀ (l : List _) (r : R E), (∀ h ∈ l, Hld Φ γ s.pl h.2) → Res Φ γ vf s r → Res Φ γ vf s (l.foldl (fun r a => r.then (fire c a)) r) from this _ _ i.hld (Qt.of i rfl).res
  intro l; induction l with | nil => exact fun _ _ => id | cons h l ih => ?_
  exact fun r a b => ih _ (fun x u => a x (mem_cons_of_mem _ u)) (b.then (fire_res b.1 (by unfold Hv; rw [b.2.2.1]; exact v) (b.2.1 ▸ (a h mem_cons_self).aft)))
theorem cares_qt (i : Iv Φ γ s) : Qt Φ γ s (each s.pend s (care c)) := by
  suffices ∀ (l : List _) (r : R E), (∀ q ∈ l, Cur Φ γ s.pl q) → Qt Φ γ s r → Qt Φ γ s (l.foldl (fun r a => r.then (care c a)) r) from this _ _ (fun _ => i.cur) (.of i rfl)
  intro l; induction l with | nil => exact fun _ _ => id | cons h l ih => ?_
  exact fun r a b => ih _ (fun x u => a x (mem_cons_of_mem _ u)) (b.then (care_qt b.1 (b.2.1 ▸ a h mem_cons_self)))
theorem side_qt (i : Iv Φ γ s) {m} : Qt Φ γ s (side c s m) := by unfold side; split; exact .of i rfl; exact .of i (no_pack fun _ => rfl)
theorem Iv.map (i : Iv Φ γ s) {f : E.Q → E.Q} (h : ∀ q, idOf (f q) = idOf q ∧ (Fil Φ γ q → Fil Φ γ (f q))) {t : State E} (a : t.pend = s.pend.map f) (b : t.held ⊆ s.held) : Iv Φ γ t ∧ t.pl = s.pl :=
  have z : t.pl = s.pl := by rw [State.pl, a, map_map]; exact map_congr_left fun q _ => (h q).1
  ⟨i.of z (fun q m => by obtain ⟨y, u, rfl⟩ := mem_map.1 (a ▸ m); exact (h y).2 (i.fil y u)) fun _ m => .inl (b m), z⟩
theorem Qt.to {t r} (h : Qt Φ γ t r) (a : t.pl = s.pl) (b : t.vs = s.vs) : Qt Φ γ s r := ⟨h.1, h.2.1.trans a, h.2.2.1.trans b, h.2.2.2⟩
theorem go_qt (i : Iv Φ γ s) {k} (o : s.core = some k) (m : q ∈ s.pend) : Qt Φ γ s (go c s k q) := by
  obtain ⟨j, e⟩ := i.map (f := fun y => { y with stop := y.stop || y.aid = q.aid }) (fun _ => ⟨rfl, id⟩) (t := { s with pend := _ }) rfl fun _ => id
  have m : Cur Φ γ s.pl { q with stop := false, nay := false } := (i.cur m :); unfold go; extract_lets p _ t
  have z := Qt.upd j (e ▸ m) (t := t) (o := []) rfl (by simp only [State.vs, o]; rfl) (fun _ => .inl) rfl; have y := z.2.1.trans e
  split; exact (form_own z.1 (y ▸ m)).to y z.2.2.1; exact (poll_qt z.1 (y ▸ m)).to y z.2.2.1
theorem poll_pl (i : Inj s.pl) (m : idOf q ∈ s.pl) : (poll c s q).1.pl = s.pl := by unfold poll; split; rfl; exact upd_pl i m
/-- p is built here for x -/
def Made' (c : Ctx E) (l : List (Id E)) (k : St E.sys) (x : E.Act) (p : Id E) : Prop := ((∃ q, idOf q = p ∧ k.v.due q = true) ∧ ∀ a ∈ l, E.txid a.2.2 ≠ E.txid p.2.2) ∧ p.2.1 = E.aid x ∧ ∃ ins pl, E.build c.a k.k k.v.chain x ins pl c.co = some p.2.2
variable (Φ γ) in
def Grow (s : State E) (r : R E) (B : Id E → Prop) : Prop := r.1.vs = s.vs ∧ s.pl ⊆ r.1.pl ∧ packs r.2 = [] ∧ (∀ p ∈ r.1.pl, p ∈ s.pl ∨ B p) ∧ ((∀ p ∈ r.1.pl, p ∉ s.pl → Φ.rigid p.2.2 ∨ γ (E.txid p.2.2) = []) → Iv Φ γ r.1)
theorem Qt.grow {r B} (h : Qt Φ γ s r) : Grow Φ γ s r B := ⟨h.2.2.1, h.2.1 ▸ fun _ => id, h.2.2.2, fun _ m => .inl (h.2.1 ▸ m), fun _ => h.1⟩
theorem pay_grow (i : Iv Φ γ s) {k x} (o : s.core = some k) : Grow Φ γ s (pay c s k x) (Made' c s.pl k x) := by
  unfold pay; repeat' (first | split | dsimp only)
  all_goals first | exact (Qt.of i rfl).grow | skip
  rename_i l _ _ q e ok; obtain ⟨e, n⟩ := Option.filter_eq_some_iff.1 e; simp only [Bool.and_eq_true, all_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, State.file, find?_eq_none] at n
  simp only [St.build, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at e; obtain ⟨-, p, b, e⟩ := e
  obtain ⟨j, z⟩ := i.map (f := fun y => { y with stop := y.stop || y.aid = q.aid || meets 0 l y }) (fun _ => ⟨rfl, id⟩) (t := { s with pend := _ }) rfl fun _ => id
  generalize ht : State.mk .. = t at ok ⊢; have tp : t.pl = s.pl ++ [idOf q] := by rw [← ht, ← z]; exact map_append
  have nm : ∀ a ∈ s.pl, ¬(a.1 = q.rid ∨ E.txid a.2.2 = E.txid q.plan) := fun a m => by obtain ⟨y, u, rfl⟩ := mem_map.1 m; exact fun h => h.elim (n.1 y u) (n.2 y u)
  have ij : Inj t.pl := fun a m b u h => by
    rw [tp, mem_append, mem_singleton] at m u; rcases m with m | rfl <;> rcases u with u | rfl
    exact i.inj a m b u h; exact absurd h (nm a m); exact absurd (h.imp .symm .symm) (nm b u); rfl
  have du : k.v.due q = true := by
    simp only [R.then, poll] at ok; split at ok; cases ok
    rename_i j z; obtain ⟨z, y⟩ := Option.filter_eq_some_iff.1 z; have := on_core z; subst ht; cases this; simp only [Bool.and_eq_true] at y; exact y.1.2
  have mq : idOf q ∈ t.pl := by simp [tp]
  have pp : (poll c t q).1.pl = s.pl ++ [idOf q] := (poll_pl ij mq).trans tp
  refine ⟨.trans (by unfold poll R.then; dsimp only; split <;> rfl) (show t.vs = _ by simp only [← ht, State.vs, o]; rfl), pp ▸ subset_append_left .., ?_, fun y m => (mem_append.1 (pp ▸ m)).imp_right fun m => by cases mem_singleton.1 m; refine ⟨⟨⟨q, rfl, du⟩, fun a m h => nm a m (.inr h)⟩, ?_⟩; subst e; exact ⟨rfl, _, _, b⟩, fun w => ?_⟩
  · show packs (poll c t q).2 = []; unfold poll; split; rfl; dsimp only; generalize take _ _ = l; split; rfl; exact no_pack fun _ => rfl
  have f : Fil Φ γ q := (w (idOf q) (pp ▸ by simp) fun m => nm _ m (.inl rfl)).imp_right fun z => by rw [show γ (E.txid q.plan) = [] from z]; subst e; exact ⟨rfl, fun _ => rfl⟩
  exact (poll_qt ⟨ij, fun y m => (mem_append.1 (ht ▸ m :)).elim (j.fil y) fun m => mem_singleton.1 m ▸ f, fun y m => have a := i.hld y (ht ▸ m :); ⟨tp ▸ mem_append_left _ a.1, a.2⟩⟩ ⟨mq, f⟩).1
theorem Grow.imp {r B B'} (h : Grow Φ γ s r B) (f : ∀ p, B p → B' p) : Grow Φ γ s r B' := ⟨h.1, h.2.1, h.2.2.1, fun p m => (h.2.2.2.1 p m).imp_right (f p), h.2.2.2.2⟩
/-- for the act said, on the inputs of an earlier file of it, or a bump of a kept file -/
def NewP (c : Ctx E) (s : State E) (i : In E) (p : Id E) : Prop := ∃ k ∈ s.on c, ∃ x, Made' c s.pl k x p ∧
  ((∃ y, i = .user (.pay y) ∧ (x = y ∨ ∃ q ∈ s.pl, q.2.1 = E.aid y ∧ x = E.same q.2.2 y)) ∨ ∃ q ∈ s.pl, ∃ f, i = .user (.go .redo q.1) ∧ E.redo q.2.2 f = some x)
def In.tm : In E → Bool | .blocks .. | .feed .. | .wake => true | _ => false
theorem made_qt (i : Iv Φ γ s) {j w kp} : Qt Φ γ s (act c s (.made j w kp)) := by
  simp only [act]; split; rotate_left; exact (Qt.of i rfl)
  rename_i h e; have a := i.hld (j, h) (by have := (Option.filter_eq_some_iff.1 e).1; obtain ⟨_, _, z, _⟩ := lookup_eq_some_iff.1 this; simp [z])
  have z : Qt Φ γ s (((s.file h.q.rid).map fun q => s.upd { q with kept := kp }).getD s, []) := by cases f : s.file _; exact .of i rfl; exact .upd i (q := { ‹E.Q› with kept := kp }) (i.cur (mem_of_find?_eq_some f) :) rfl rfl (fun _ => .inl) rfl
  cases f : Option.filter _ w
  · exact ((Qt.of z.1 rfl fun _ u => .inl (mem_filter.1 u).1).to z.2.1 z.2.2.1)
  · exact ((Qt.of z.1 rfl (arm_h (z.2.1 ▸ a) (Option.filter_eq_some_iff.1 f).2)).to z.2.1 z.2.2.1)
theorem act_grow (i : Iv Φ γ s) (k : s.core.isSome) {x} (l : In.tm x = false) (r : x ≠ .user .rescan) : Grow Φ γ s (act c s x) (NewP c s x) := by
  have fl {j q} (f : s.file j = some q) : q ∈ s.pend := mem_of_find?_eq_some f
  cases x <;> try cases l
  case user u =>
    cases u <;> simp only [act, user] <;> repeat' (first | split | dsimp only)
    all_goals first | exact (Qt.of i rfl).grow | exact (Qt.of i (no_pack fun _ => rfl)).grow | exact (side_qt i).grow | exact (fun n => have z := cares_qt (c := c) (s := { s with ok := n }) ⟨i.1, i.2, i.3⟩; ((z.then (f := bal c) (.of z.1 rfl)).to (s := s) rfl rfl).grow) _ | contradiction | skip
    · rename_i y _ _ k o; cases e : find? _ s.pend.reverse; rotate_left; exact (go_qt i (on_core o) (mem_reverse.1 (mem_of_find?_eq_some e))).grow
      refine (pay_grow i (on_core o)).imp fun p m => ⟨k, o, _, m, .inl ⟨_, rfl, ?_⟩⟩; cases f : find? _ s.pend; exact .inl rfl
      exact .inr ⟨_, mem_map_of_mem (mem_of_find?_eq_some f), by have := find?_some f; simp_all, rfl⟩
    · rename_i k o _ j e; cases e; cases f : Option.bind _ _; exact (Qt.of i rfl).grow
      obtain ⟨q, a, b⟩ := Option.bind_eq_some_iff.1 f; have a := (Option.filter_eq_some_iff.1 a).1
      exact (pay_grow i (on_core o)).imp fun p m => ⟨k, o, _, m, .inr ⟨_, mem_map_of_mem (fl a), _, by have := find?_some a; simp_all, b⟩⟩
    · cases f : s.file _; exact (Qt.of i rfl).grow; exact (go_qt i (on_core ‹_›) (fl f)).grow
    · cases f : s.file _; exact (Qt.of i rfl).grow; exact (go_qt i (on_core ‹_›) (fl f)).grow
    · cases f : s.file _; exact (Qt.of i rfl).grow; rename_i q; exact (Qt.upd i (q := { q with stop := true }) (t := quit s q) (o := []) (i.cur (fl f) :) rfl rfl (fun _ u => .inl (mem_filter.1 u).1) rfl).grow
    · refine (Qt.of i (filterMap_eq_nil_iff.2 fun x m => ?_)).grow; obtain ⟨_, -, m⟩ := mem_flatMap.1 m; obtain ⟨_, -, rfl⟩ := mem_map.1 m; rfl
  case card m d =>
    simp only [act]; repeat' (first | split | dsimp only)
    all_goals first | exact (Qt.of i rfl).grow | exact absurd (Or.inl k) ‹¬(_ ∨ _)› | skip
    rename_i o _; cases o; exact (Qt.of i rfl).grow; simp only [R.then, Option.elim, keys, k]; exact (Qt.of i rfl).grow
  case made => exact (made_qt i).grow
  case proved j b =>
    simp only [act]; split; rotate_left; exact (Qt.of i rfl).grow
    rename_i h e; have a := i.hld (j, h) (by have := (Option.filter_eq_some_iff.1 e).1; obtain ⟨_, _, z, _⟩ := lookup_eq_some_iff.1 this; simp [z])
    exact (Qt.of i rfl fun y u => (mem_cons.1 u).symm.imp (fun u => (mem_filter.1 u).1) fun e => by rw [e]; exact a).grow
  case pressed m j g =>
    simp only [act]; split; rotate_left; exact (Qt.of i rfl).grow
    rename_i q _ f; have m := i.cur (fl f); split; exact (Qt.of i rfl).grow
    generalize (if E.rounds _ then _ else _) = rd; split
    · rename_i y _; have z := fun a => Qt.upd i (q := { q with sigs := y :: q.sigs, nay := false }) m (t := State.upd { s with asked := a } _) (o := [.save]) rfl rfl (fun _ => .inl) rfl
      refine ((z _).then ?_).grow; dsimp only; split; exact form_own (z _).1 ((z _).2.1 ▸ m); exact .of (z _).1 rfl
    · repeat' split
      all_goals first | exact (Qt.of i rfl).grow | exact (((fun a => poll_qt (s := { s with asked := a }) ⟨i.1, i.2, i.3⟩ m) _).to rfl rfl).grow | exact ((fun n a => Qt.upd i (q := { q with nay := n }) m (t := State.upd { s with asked := a } _) (o := [.note "refused"]) rfl rfl (fun _ => .inl) rfl) _ _).grow
  all_goals simp only [act]; repeat' (first | split | dsimp only)
  all_goals first | exact (Qt.of i rfl).grow | exact (Qt.of i (no_pack fun _ => rfl)).grow | exact (side_qt i).grow | exact (Qt.of i (by simp only [bal]; cases s.core <;> rfl)).grow
variable (Φ γ vf) in
def Fall (s : State E) (r : R E) : Prop := r.1.pl ⊆ s.pl ∧ Iv Φ (aft γ vf (packs r.2)) r.1 ∧ Outs Φ vf r.1.pl γ (packs r.2)
theorem tend_fall (i : Iv Φ γ s) {k} (v : s.synced = true → k.v = vf) : Fall Φ γ vf s (tend c s k) ∧ (tend c s k).1.vs = (some k.v, s.synced) ∧
    (tend c s k).1.pl = (s.pend.filter fun q => s.pend.any fun y => y.aid = q.aid && k.v.keep E.fin y).map idOf := by
  unfold tend; extract_lets p u t; have sb : t.pl ⊆ s.pl := map_subset _ filter_sublist.subset
  have j : Iv Φ γ t := ⟨fun a m b n => i.inj a (sb m) b (sb n), fun q m => i.fil q (mem_filter.1 m).1, fun h m => by
    have a := i.hld h (mem_filter.1 m).1; obtain ⟨y, n, e⟩ := any_eq_true.1 (mem_filter.1 m).2; exact ⟨i.inj _ (sb (mem_map_of_mem n)) _ a.1 (.inl (by simpa using e)) ▸ mem_map_of_mem n, a.2⟩⟩
  have h1 := (side_qt (c := c) (m := none) j).res (vf := vf)
  have h2 := h1.then (f := fun s => each s.held s (fire c)) (fires_res h1.1 (by unfold Hv; rw [h1.2.2.1]; exact fun _ e z => by cases e; exact v z))
  have h3 := h2.then (f := fun s => each s.pend s (care c)) (cares_qt h2.1).res; have h4 := h3.then (f := bal c) (Qt.of h3.1 rfl).res
  exact ⟨⟨h4.2.1 ▸ sb, h4.1, h4.2.1 ▸ h4.2.2.2⟩, h4.2.2.1, h4.2.1⟩
theorem fires_vs (vf : View E.sys) (i : Iv Φ γ s) : (each s.held s (fire c)).1.vs = s.vs := by
  cases o : s.core; exact (fires_res (vf := vf) i (by simp [Hv, State.vs, o])).2.2.1; exact (fires_res i (by simp [Hv, State.vs, o]; exact fun _ => rfl)).2.2.1
theorem feed_off (i : Iv Φ γ s) {f h b} : (act c s (.feed f h b false)).1.synced = false := by
  simp only [act]; split; rfl; exact congrArg Prod.snd ((fun a n => tend_fall (c := c) (s := { s with synced := a, top := n }) ⟨i.1, i.2, i.3⟩ fun _ => rfl) _ _).2.1
theorem act_fall (i : Iv Φ γ s) {x} (l : In.tm x = true) (v : Hv vf (act c s x).1) : Fall Φ γ vf s (act c s x) := by
  cases x <;> (try cases l) <;> simp only [act] at v ⊢
  · split at v; exact ⟨fun _ => id, i, trivial⟩
    rename_i k _; have z := (tend_fall (c := c) (k := k) (vf := vf) i fun y => v _ (by erw [(tend_fall i fun _ => rfl).2.1]; rfl) (by erw [(tend_fall i fun _ => rfl).2.1]; exact y)).1
    simp only [Fall, R.then, pa]; rw [show packs (_ :: _) = [] by split <;> rfl]; exact z
  · split at v; exact ⟨fun _ => id, ⟨i.1, i.2, i.3⟩, trivial⟩
    rename_i k _; generalize ht : State.mk .. = t at v; have j : Iv Φ γ t := ht ▸ ⟨i.1, i.2, i.3⟩
    have z := (tend_fall (c := c) (k := k) (vf := vf) j fun y => v _ (by erw [(tend_fall j fun _ => rfl).2.1]; rfl) (by erw [(tend_fall j fun _ => rfl).2.1]; exact y)).1
    simp only [Fall, R.then, pa]; erw [append_nil]; exact ⟨by have := z.1; subst ht; exact this, z.2⟩
  · have e := fires_vs (c := c) vf i
    have z := fires_res (c := c) i (show Hv vf s by unfold Hv at *; exact e ▸ v); exact ⟨z.2.1 ▸ fun _ => id, z.1, z.2.1 ▸ z.2.2.2⟩
theorem step_sg (x) : let r := act c (wakeUp c s) x; let y := step c s x; y.1.pend = r.1.pend ∧ y.1.held = r.1.held ∧ y.1.vs = r.1.vs ∧ packs y.2 = packs r.2 ∧ y.1.load = r.1.load := by
  unfold step wakeUp; generalize act c _ x = r; simp only [R.then, pa]; split <;> exact ⟨rfl, rfl, rfl, append_nil _, rfl⟩
theorem shut_fil (q : E.Q) : idOf (shut q) = idOf q ∧ (Fil Φ γ q → Fil Φ γ (shut q)) := by unfold shut; split <;> exact ⟨rfl, id⟩
theorem wake_iv (i : Iv Φ γ s) (m : s.seen ≤ c.now) : Iv Φ γ (wakeUp c s) ∧ (wakeUp c s).pl = s.pl ∧ (wakeUp c s).vs = s.vs ∧ (wakeUp c s).core.map (·.k) = s.core.map (·.k) := by
  unfold wakeUp; split; rotate_left; exact ⟨⟨i.1, i.2, i.3⟩, rfl, rfl, rfl⟩
  refine ⟨(i.map shut_fil rfl (nil_subset _)).1, (i.map shut_fil rfl (nil_subset _)).2, ?_⟩; simp only [State.vs, Nat.not_lt.2 m, ite_false]; cases s.core <;> exact ⟨rfl, rfl⟩
theorem act_bare {x} (o : s.core = none) (p : s.pend = []) (h : s.held = []) : let r := act c s x; packs r.2 = [] ∧ r.1.held = [] ∧
    (r.1.core = none ∧ r.1.pend = [] ∧ r.1.load = s.load ∨ r.1.core ≠ none ∧ (∃ m d, x = .card m d) ∧ ∃ k, r.1.pend = (((s.load k).map (·.2.1)).getD []).map shut) := by
  have on (c) : s.on c = none := by simp [State.on, o]
  cases x
  case card m d =>
    simp only [act]; repeat' (first | split | dsimp only)
    all_goals first | exact ⟨rfl, h, .inl ⟨o, p, rfl⟩⟩ | skip
    · cases Option.filter _ _; exact ⟨rfl, h, .inl ⟨o, p, rfl⟩⟩; simp only [Option.elim, keys, o]; exact ⟨rfl, h, .inr ⟨nofun, ⟨_, _, rfl⟩, _, rfl⟩⟩
    rename_i y _; cases y; exact ⟨rfl, h, .inl ⟨o, p, rfl⟩⟩; simp only [R.then, Option.elim, keys, o]; exact ⟨rfl, h, .inr ⟨nofun, ⟨_, _, rfl⟩, _, rfl⟩⟩
  case user u => cases u <;> simp only [act, user, on, o, p, State.file, side, Option.filter_none] <;> (repeat' split) <;> simp [bal, packs, toAll, o, p, h]
  all_goals (simp only [act, o, h, each, side, Option.filter_none, Option.bind_none, lookup_nil]; repeat' split) <;> simp [R.then, bal, packs, toAll, o, p, h]
end LedgerRules.ConsentProgram
