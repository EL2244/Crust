import WalletProgram.RunUniverse
/-! Records, acts, chains: what every play keeps, for any program. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {U : Univ P} {E : Env N} {w v : World P}
abbrev Rec.ess (r : Rec P) := (r.who, r.q, r.scr, r.id, r.ans)
/-- a step that answers nothing and mines nothing -/
structure Fr (w v : World P) : Prop where
  (ch : v.chains = w.chains) (ac : v.acts = w.acts) (al : .loss ∈ v.alarm → .loss ∈ w.alarm)
  (dn : ∀ r ∈ v.recs, r.ans = none ∨ r.ess ∈ w.recs.map (·.ess)) (up : w.recs.map (·.ess) ⊆ v.recs.map (·.ess))
theorem Fr.of (a : v.chains = w.chains := by rfl) (b : v.acts = w.acts := by rfl) (c : v.alarm = w.alarm := by rfl) (d : v.recs.map (·.ess) = w.recs.map (·.ess) := by rfl) : Fr w v :=
  ⟨a, b, c ▸ id, fun _ m => .inr (d ▸ mem_map_of_mem m), d ▸ fun _ => id⟩
theorem fr0 : Fr w w := .of
theorem Fr.trans {u} (a : Fr w v) (b : Fr v u) : Fr w u := ⟨b.ch.trans a.ch, b.ac.trans a.ac, a.al ∘ b.al, fun r m => (b.dn r m).elim .inl fun h => by
  obtain ⟨s, x, e⟩ := mem_map.1 h; exact (a.dn s x).imp (fun z => (congrArg (·.2.2.2.2) e).symm.trans z) (e ▸ ·), a.up.trans b.up⟩
theorem Fr.ring {g ok} (a : Fr w v) (n : g ≠ .loss := by decide) : Fr w (v.ring g ok) := by
  unfold World.ring; split; exact a; exact ⟨a.ch, a.ac, fun h => a.al ((mem_cons.1 h).resolve_left n.symm), a.dn, a.up⟩
theorem Fr.to {u} (a : Fr w v) (b : u.chains = v.chains := by rfl) (c : u.acts = v.acts := by rfl) (d : u.alarm = v.alarm := by rfl) (e : u.recs.map (·.ess) = v.recs.map (·.ess) := by rfl) : Fr w u := a.trans (.of b c d e)
theorem Fr.add {r : Rec P} (a : Fr w v) (n : r.ans = none) : Fr w { v with recs := v.recs ++ [r] } :=
  a.trans ⟨rfl, rfl, id, fun s m => (mem_append.1 m).symm.imp (fun h => by rw [mem_singleton.1 h]; exact n) mem_map_of_mem, by simp⟩
theorem ring_eq {g ok} : (w.ring g ok).chains = w.chains ∧ (w.ring g ok).acts = w.acts ∧ (w.ring g ok).recs = w.recs ∧ (.loss ∈ (w.ring g ok).alarm ↔ .loss ∈ w.alarm ∨ g = .loss ∧ ok = false) := by
  unfold World.ring; split <;> simp_all [or_comm, eq_comm]
theorem Fr.mk' {u} (a : Fr w v) (h : u.chains = v.chains ∧ u.acts = v.acts ∧ u.recs = v.recs ∧ (.loss ∈ u.alarm ↔ .loss ∈ v.alarm)) : Fr w u :=
  a.trans ⟨h.1, h.2.1, h.2.2.2.1, fun _ m => .inr (mem_map_of_mem (h.2.2.1 ▸ m)), h.2.2.1 ▸ fun _ => id⟩
macro "fr" : term => `(by simp only [World.at, ring_eq, reduceCtorEq, false_and, or_false, and_self])
theorem fr_emit {i co} (o) : Fr w (emit E i co w o) := by
  unfold emit; split; exact fr0; dsimp only; split
  case h_2 => unfold onAsk; dsimp only; refine Fr.add ?_ rfl; split <;> exact (fr0).mk' fr
  case h_3 => unfold onSend; exact (fr0).mk' fr
  case h_4 => unfold onShow; exact (fr0).mk' fr
  all_goals exact (fr0).mk' fr
theorem fr_fold {α} {f : World P → α → World P} (h : ∀ w a, Fr w (f w a)) : ∀ (l : List α) w, Fr w (l.foldl f w) | [], _ => .of | a :: l, w => (h w a).trans (fr_fold h l _)
theorem fr_close {i co h old tok os} : Fr w (close E w i co h old tok os) := by
  unfold close; dsimp only; generalize e : foldl (emit E i co) _ os = u; have : Fr w u := e ▸ Fr.trans ((fr0).mk' fr) (fr_fold (fun _ => fr_emit) _ _); exact this.to
theorem fr_feed {i co x} : Fr w (feed E i co w x) := by unfold feed; split; exact .of; exact fr_close
theorem fr_put {i h} : Fr w (put w i h) := .of (d := by simp only [put, map_map]; exact map_congr_left fun r _ => by simp only [Function.comp]; split <;> rfl)
variable (U E w)
def RQ : Prop := ∀ r ∈ w.recs.map (·.ess), ∀ p ∈ r.1, U.rq p r.2.1
/-- p approved pages s of q -/
def Ap (p : Nat) (q : P.Req) (s : Scr N.I) (y : P.Rep × Sigs N.I) : Prop := ∃ id, (some p, q, some s, id, some (some y)) ∈ w.recs.map (·.ess)
def Named (p : Nat) (a : N.I) : Bool × N.I → Prop
  | (true, l) => ∃ sd i, E.seeds[p]? = some sd ∧ i < N.accts ∧ N.avk (N.one sd i) = a ∧ N.nm i = l | (false, l) => a = l
def Many : Prop := ∀ {p q l a t n y}, Drew U E p q (.enrol l a t n) y → ∃ R, P.ros q = some R ∧ N.avk (N.many R) = a
/-- all honest members approved a -/
def Full (g : Grp N) (a : N.I) : Prop := ∀ p ∈ g.hon, ∃ q t n y, Ap w p q (.enrol g.label a t n) y
def Root (p : Nat) (q : P.Req) : Prop := ∀ x ∈ P.tags q, ∀ sd ∈ E.seeds[p]?, x.2 = N.mac sd x.1 → ∃ q s y, Ap w p q s y ∧ x.2 ∉ (P.tags q).map (·.2) ∧ x.2 ∈ P.gave y.1
structure WInv : Prop where
  rc : ∀ r ∈ w.recs.map (·.ess), ∀ y, r.2.2.2.2 = some (some y) → ∃ p s, r.1 = some p ∧ r.2.2.1 = some s ∧ Drew U E p r.2.1 s y ∧ Yes E p s ∧ Root E w p r.2.1 ∧
    ∀ z n, s = .pay z n → n = 0 ∧ ∃ x ∈ w.pay r.2.2.2.1, Pay.fits { z with src := x.src } x = true ∧ ∃ l ∈ z.lab, Named E p x.src l
  un : Many U E → ∀ g ∈ E.grps, g.hon ≠ [] → ∀ {a b}, Full w g a → Full w g b → a = b
  ac : ∀ a ∈ w.acts, (∀ s ∈ a.src, ∃ k, Hon U E k ∧ N.avk k = s) ∧ ∀ x l g v, a = .pay x l g v → (x.to.all fun t => t.2.1 == 0 || x.strs.any (N.fpOf · == t.1)) = true
  ch : ∀ c ∈ w.chains, U.ch c
  wf : E.wf = true
def St (v : World P) : Prop := RQ U v → RQ U w ∧ (WInv U E w → WInv U E v) ∧ (.loss ∈ v.alarm → .loss ∈ w.alarm)
variable {U E w}
theorem nodup_inj {α β} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b
  | x :: l, n, a, u, b, v, e => by
    have n := nodup_cons.1 n; rcases mem_cons.1 u with rfl | u' <;> rcases mem_cons.1 v with rfl | v'
    · rfl
    · exact absurd (e ▸ mem_map_of_mem v') n.1
    · exact absurd (e ▸ mem_map_of_mem u') n.1
    · exact nodup_inj n.2 a u' b v' e
theorem St.trans {u} (a : St U E w v) (b : St U E v u) : St U E w u := fun h => let ⟨x, y, z⟩ := b h; ⟨(a x).1, y ∘ (a x).2.1, (a x).2.2 ∘ z⟩
theorem Full.up (h : ∀ {p q s y}, Ap w p q s y → Ap v p q s y) {g a} (f : Full w g a) : Full v g a := fun p m => let ⟨q, t, n, y, x⟩ := f p m; ⟨q, t, n, y, h x⟩
theorem Root.up (h : ∀ {p q s y}, Ap w p q s y → Ap v p q s y) {p q} (r : Root E w p q) : Root E v p q := fun x a s b c => let ⟨q, s, y, d, e⟩ := r x a s b c; ⟨q, s, y, h d, e⟩
theorem WInv.old (i : WInv U E w) (h : ∀ {p q s y}, Ap w p q s y → Ap v p q s y) (g : ∀ j, ∀ x ∈ w.pay j, x ∈ v.pay j) : ∀ r ∈ w.recs.map (·.ess), ∀ y, r.2.2.2.2 = some (some y) → ∃ p s, r.1 = some p ∧ r.2.2.1 = some s ∧ Drew U E p r.2.1 s y ∧ Yes E p s ∧ Root E v p r.2.1 ∧
    ∀ z n, s = .pay z n → n = 0 ∧ ∃ x ∈ v.pay r.2.2.2.1, Pay.fits { z with src := x.src } x = true ∧ ∃ l ∈ z.lab, Named E p x.src l := fun r m y e =>
  let ⟨p, s, a, b, c, d, o, f⟩ := i.rc r m y e; ⟨p, s, a, b, c, d, o.up h, fun z n u => (f z n u).imp_right fun ⟨x, k, j, l, t, n⟩ => ⟨x, g _ x k, j, l, t, n⟩⟩
theorem Fr.back (a : Fr w v) {r y} (m : r ∈ v.recs.map (·.ess)) (e : r.2.2.2.2 = some y) : r ∈ w.recs.map (·.ess) := by
  obtain ⟨r, m', rfl⟩ := mem_map.1 m; exact (a.dn r m').resolve_left fun z => by simp [z] at e
theorem Fr.st (a : Fr w v) : St U E w v := fun h => ⟨fun r m => h r (a.up m), fun i => ⟨fun r m y e => i.old (·.imp fun _ x => a.up x) (by simp [World.pay, a.ac]) r (a.back m e) y e,
  fun M g m n _ _ x y => i.un M g m n (x.up (·.imp fun _ => (a.back · rfl))) (y.up (·.imp fun _ => (a.back · rfl))), a.ac ▸ i.ac, a.ch ▸ i.ch, i.wf⟩, a.al⟩
theorem WInv.ap (i : WInv U E w) {p q s y} : Ap w p q s y → Drew U E p q s y ∧ Yes E p s := fun ⟨_, m⟩ => by obtain ⟨_, _, ⟨⟩, ⟨⟩, d, ys, -⟩ := i.rc _ m y rfl; exact ⟨d, ys⟩
theorem WInv.drew (i : WInv U E w) {p q co y} (r : U.rq p q) (c : U.word co) (h : devB E w p q co = some y) : Drew U E p q y.1 y.2 ∧ Root E w p q := by
  simp only [devB, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.map_eq_some_iff, all_eq_true] at h; obtain ⟨sd, a, t, z, b, s, e, rfl⟩ := h
  suffices R : Root E w p q from ⟨⟨⟨r, sd, a, co, z.1, c, b, e⟩, fun x m s a n => let ⟨q, s, y, d, e⟩ := R x m s a n; ⟨q, s, y, (i.ap d).1.1, (i.ap d).2, e⟩⟩, R⟩
  intro x m sd' a' n; cases a.symm.trans a'
  have := t x m; simp only [← n, bne_self_eq_false, Bool.false_or, any_eq_true, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true, Option.join_eq_some_iff, contains_iff_mem, all_eq_true, bne_iff_ne] at this
  obtain ⟨u, m, ⟨o, nr⟩, g, k, j⟩ := this; obtain ⟨p', s', -, sc, -⟩ := i.rc _ (mem_map_of_mem m) g k; exact ⟨u.q, s', g, ⟨u.id, mem_map.2 ⟨u, m, by simp_all [Rec.ess]⟩⟩, fun h => let ⟨t, a, b⟩ := mem_map.1 h; nr t a b, j⟩
theorem joined_iff {p l x} : x ∈ w.joined p l ↔ ∃ q t n y, Ap w p q (.enrol l x.1 t n) y ∧ x.2 = (P.ros q).map N.many := by
  refine mem_filterMap.trans ⟨fun ⟨r, m', e⟩ => ?_, fun ⟨q, t, n, y, ⟨_, m⟩, e⟩ => ?_⟩
  · split at e; rotate_left; cases e
    rw [Option.ite_none_right_eq_some] at e; simp only [Bool.and_eq_true, beq_iff_eq, Option.some.injEq, Rec.yes, Option.any_eq_true, Option.isSome_iff_exists] at e
    obtain ⟨⟨⟨⟨_, a, y, rfl⟩, o⟩, rfl⟩, rfl⟩ := e; rename_i t n z _; exact ⟨r.q, t, n, y, ⟨r.id, mem_map.2 ⟨r, m', by simp only [Rec.ess, a, o, z]⟩⟩, rfl⟩
  · obtain ⟨r, m', z⟩ := mem_map.1 m; simp only [Rec.ess, Prod.mk.injEq] at z; exact ⟨r, m', by simp [z, Rec.yes, ← e]⟩
theorem WInv.joined (i : WInv U E w) {p l x} (m : x ∈ w.joined p l) : ∃ q t n y, Drew U E p q (.enrol l x.1 t n) y ∧ Yes E p (.enrol l x.1 t n) ∧ x.2 = (P.ros q).map N.many :=
  let ⟨q, t, n, y, a, e⟩ := joined_iff.1 m; ⟨q, t, n, y, (i.ap a).1, (i.ap a).2, e⟩
theorem key_inv {g : Grp N} {k} (h : g.key w = some k) : ∃ p ∈ g.hon, ∃ a, (a, some k) ∈ w.joined p g.label ∧ ∀ p ∈ g.hon, ∃ x ∈ w.joined p g.label, x.1 = a := by
  simp only [Grp.key, Option.bind_eq_some_iff] at h; obtain ⟨y, ⟨p, a, b⟩, e⟩ := h
  exact ⟨p, mem_of_mem_head? a, y.1, e ▸ mem_of_find?_eq_some b, by simpa only [all_eq_true, any_eq_true, beq_iff_eq] using find?_some b⟩
theorem full_iff {g : Grp N} {a} : Full w g a ↔ ∀ p ∈ g.hon, ∃ x ∈ w.joined p g.label, x.1 = a := forall₂_congr fun _ _ =>
  ⟨fun ⟨_, _, _, _, x⟩ => ⟨(a, _), joined_iff.2 ⟨_, _, _, _, x, rfl⟩, rfl⟩, fun ⟨_, m, e⟩ => let ⟨q, t, n, y, x, _⟩ := joined_iff.1 m; ⟨q, t, n, y, e ▸ x⟩⟩
theorem WInv.key_full (i : WInv U E w) (M : Many U E) {g : Grp N} {k} (h : g.key w = some k) : g.hon ≠ [] ∧ Full w g (N.avk k) := by
  obtain ⟨p, m, a, c, f⟩ := key_inv h; obtain ⟨_, _, _, _, d, -, e⟩ := i.joined c; obtain ⟨R, r, v⟩ := M d; rw [r] at e; exact ⟨ne_nil_of_mem m, ((congrArg _ (Option.some.inj e)).trans v).symm ▸ full_iff.2 f⟩
theorem WInv.full_key (i : WInv U E w) (M : Many U E) {g : Grp N} (mg : g ∈ E.grps) (n : g.hon ≠ []) {a} (f : Full w g a) : ∃ k, g.key w = some k ∧ N.avk k = a := by
  obtain ⟨p, l, e⟩ := exists_cons_of_ne_nil n; obtain ⟨x, m, rfl⟩ := full_iff.1 f p (e ▸ mem_cons_self)
  obtain ⟨y, z⟩ := Option.isSome_iff_exists.1 ((find?_isSome (p := fun y => g.hon.all fun p => (w.joined p g.label).any (·.1 == y.1))).2 ⟨x, m, by simpa only [all_eq_true, any_eq_true, beq_iff_eq] using full_iff.1 f⟩)
  obtain ⟨_, _, _, _, d, -, u⟩ := i.joined (mem_of_find?_eq_some z); obtain ⟨R, r, -⟩ := M d
  have k : g.key w = some (N.many R) := by unfold Grp.key; rw [show g.hon.head? = some p by rw [e]; rfl, Option.bind_some, z, Option.bind_some, u, r]; rfl
  exact ⟨_, k, i.un M g mg n (i.key_full M k).2 f⟩
theorem named_inv {p a} : ∀ {l}, named E w p a l = true → Named E p a l
  | (true, l), h => by
    simp only [named, ite_true, any_eq_true, Bool.and_eq_true, beq_iff_eq, ones] at h; obtain ⟨⟨k, j⟩, m, x, y⟩ := h
    cases e : E.seeds[p]? <;> simp [e, mem_zipIdx_iff_getElem?, getElem?_eq_some_iff] at m; obtain ⟨_, ⟨l, rfl⟩, rfl⟩ := m; exact ⟨_, _, e, l, x, y⟩
  | (false, l), h => beq_iff_eq.1 (Bool.and_eq_true_iff.1 h).1
theorem st_answer {k co no} (c : U.word co) : St U E w (answer E w k co no) := by
  unfold answer; split; exact (fr0).st; split; exact (fr0).st; rename_i r a _ p b; extract_lets d y sd out use w0 w2 w1 hs
  have e : w1.recs = w.recs ∧ w1.acts = w.acts ∧ w1.chains = w.chains := by simp only [w1, w2, w0, ring_eq, and_self]
  have f : Fr w w1 := (fr0).ring.ring.ring; obtain ⟨o, na⟩ := Option.filter_eq_some_iff.1 b; obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 a
  generalize hv : World.mk .. = v; intro h
  have er := (congrArg World.recs hv).symm; dsimp only at er; rw [e.1] at er
  have ea : v.acts = w.acts := by rw [← hv]; exact e.2.1
  have m1 := mem_of_getElem? (show v.recs[k]? = some _ by rw [er]; exact getElem?_set_self l); have m0 := h _ (mem_map_of_mem m1) p o
  have kp (x) (m : x ∈ w.recs) : x = w.recs[k] ∨ x ∈ v.recs := by
    obtain ⟨j, l', rfl⟩ := mem_iff_getElem.1 m; by_cases g : k = j; exact .inl (by subst g; rfl); exact .inr (mem_iff_getElem?.2 ⟨j, by simp [er, g, l']⟩)
  have up {p q s y} (x : Ap w p q s y) : Ap v p q s y := x.imp fun _ m => by
    obtain ⟨x, m', z⟩ := mem_map.1 m; rcases kp x m' with rfl | g; simp_all [Rec.ess]; exact z ▸ mem_map_of_mem g
  have dn {x z} (m : x ∈ v.recs.map (·.ess)) (u : x.2.2.2.2 = some (some z)) : x ∈ w.recs.map (·.ess) ∨ ∃ s, x = (some p, w.recs[k].q, some s, w.recs[k].id, some (some z)) ∧ d = some (s, z) ∧ approves E w p w.recs[k].id s = true := by
    obtain ⟨x, m', rfl⟩ := mem_map.1 m; rcases mem_or_eq_of_mem_set (er ▸ m') with m | rfl; exact .inl (mem_map_of_mem m)
    obtain ⟨t, g0, rfl⟩ := Option.map_eq_some_iff.1 (Option.some.inj u); obtain ⟨g, ap⟩ := Option.filter_eq_some_iff.1 g0
    exact .inr ⟨t.1, by simp only [Rec.ess, o, g, g0, Option.map], g, (Bool.and_eq_true_iff.1 ap).2⟩
  refine ⟨fun x m => ?_, fun i => ?_, hv ▸ f.al⟩
  · obtain ⟨x, m', rfl⟩ := mem_map.1 m; rcases kp x m' with rfl | g; (intro p' o'; cases o.symm.trans o'; exact m0); exact h _ (mem_map_of_mem g)
  have nw {g a} (x : Full v g a) : Full w g a ∨ ∃ t n z, d = some (.enrol g.label a t n, z) ∧ approves E w p w.recs[k].id (.enrol g.label a t n) = true := Classical.or_iff_not_imp_right.2 fun c u m =>
    let ⟨q, t, n, y, j, x⟩ := x u m; ⟨q, t, n, y, j, (dn x rfl).resolve_right fun ⟨_, e, h⟩ => by cases e; exact c ⟨_, _, _, h⟩⟩
  have ol (M : Many U E) {g} (mg : g ∈ E.grps) (n : g.hon ≠ []) {a b t m} (x : Full w g a) (ap : approves E w p w.recs[k].id (.enrol g.label b t m) = true) : a = b := by
    simp only [approves, Bool.and_eq_true, any_eq_true, beq_iff_eq] at ap; obtain ⟨g', mg', ⟨⟨⟨gl, al⟩, -⟩, -⟩, -⟩ := ap; obtain ⟨_, e, rfl⟩ := i.full_key M mg n x
    have f := i.wf; simp only [Env.wf, Bool.and_eq_true, decide_eq_true_eq] at f; cases nodup_inj (by grind) _ mg' _ mg gl; simpa [e] using al
  refine ⟨fun x m z u => (dn m u).elim (i.old up (by simp [World.pay, ea]) x · z u) ?_, fun M g mg n a b x z => ?_, ea ▸ i.ac, hv ▸ e.2.2 ▸ i.ch, i.wf⟩
  · rintro ⟨s, rfl, g, ap⟩; refine ⟨p, s, rfl, rfl, (i.drew m0 c g).1, ?_, (i.drew m0 c g).2.up up, fun z n s => ?_⟩
    · revert ap; cases s <;> simp [approves, Yes, and_assoc]; exact fun g a b _ c d e => ⟨g, a, b, c, d, e⟩
    · simp only [s, approves, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at ap; obtain ⟨⟨⟨a1, -⟩, x, a2, a3, l, a4, a5⟩, -⟩ := ap
      exact ⟨a1, x, by simpa [World.pay, ea] using a2, a3, l, a4, named_inv a5⟩
  · rcases nw x with x | ⟨_, _, _, e, ap⟩ <;> rcases nw z with z | ⟨_, _, _, e', ap'⟩
    exact i.un M g mg n x z; exact ol M mg n x ap'; exact (ol M mg n z ap).symm; cases e.symm.trans e'; rfl
theorem accs_inv {k} (m : k ∈ accs E w) : (∃ p sd i, E.seeds[p]? = some sd ∧ i < N.accts ∧ k = (N.one sd i, [p], 1)) ∨ ∃ g ∈ E.grps, g.key w = some k.1 ∧ k.2 = (g.hon, g.t - g.bad) := by
  simp only [accs, ones, shared, mem_append, mem_flatMap, mem_map, Option.mem_toList, mem_range] at m
  exact m.imp (fun ⟨p, _, s, a, i, b, e⟩ => ⟨p, s, i, a, b, e.symm⟩) fun ⟨g, a, _, b, e⟩ => ⟨g, a, e ▸ b, e ▸ rfl⟩
theorem WInv.hon (i : WInv U E w) {k} (m : k ∈ accs E w) : Hon U E k.1 := by
  rcases accs_inv m with ⟨p, sd, j, a, b, rfl⟩ | ⟨g, -, b, -⟩; exact .one (mem_of_getElem? a) b
  obtain ⟨p, -, a, c, -⟩ := key_inv b; obtain ⟨q, t, n, y, d, ys, e⟩ := i.joined c; obtain ⟨R, r, e⟩ := Option.map_eq_some_iff.1 e.symm; exact e ▸ .many d ys r
theorem st_new {l : List (Act N.I)} (h : ∀ a ∈ l, sayable E w a = true) : St U E w { w with acts := w.acts ++ l } := fun q => ⟨q, fun i => ⟨i.old id fun j x g => by
  simp only [World.pay, Option.mem_def] at g ⊢; split at g <;> cases g; rename_i g; rw [getElem?_append_left (List.getElem?_eq_some_iff.1 g).1, g], i.un,
  fun a m => (mem_append.1 m).elim (i.ac a) fun m => have z := Bool.and_eq_true_iff.1 (h a m); ⟨fun s u => by
    have := z.1; rw [u] at this; obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 this
    exact ⟨k.1, i.hon (mem_of_find?_eq_some e), by simpa using find?_some e⟩, fun _ _ _ _ e => by subst e; exact z.2⟩, i.ch, i.wf⟩, id⟩
theorem st_fold {α} {f : World P → α → World P} (h : ∀ w a, St U E w (f w a)) : ∀ (l : List α) w, St U E w (l.foldl f w) | [], _ => (fr0).to.st | a :: l, w => (h w a).trans (st_fold h l _)
theorem st_pass {i h slow co} (c : U.word co) : St U E w (pass E w i h slow co) := by
  unfold pass; extract_lets w1 nw net w2 w3 w5 w4
  have n (w y) : Fr w (net w y) := by unfold net; split; exact fr_feed; exact .of
  have a0 : Fr w w1 := by unfold w1; split <;> exact .of
  have a : Fr w w2 := (a0.to.trans (n _ _)).trans (fr_fold n _ _)
  have b : St U E w2 w3 := st_fold (fun w x => by
    dsimp only; split; exact (fr0).to.st; split; exact (fr0).to.st
    refine (st_answer c).trans (Fr.trans (.of (d := ?_)) fr_feed).st; apply List.ext_getElem?; intro j; simp only [getElem?_map, getElem?_modify]; cases (answer ..).recs[j]? <;> simp; split <;> simp) _ _
  have e : Fr w3 w4 := by unfold w4; split; exact fr_feed; exact fr_feed.trans fr_feed
  exact (a.st.trans b).trans (e.trans (fr_fold (fun _ _ => fr_feed) _ _)).to.st
theorem grd {p : Prop} [Decidable p] {u} : (guard p : Option Unit) = some u ↔ p := by unfold guard; split <;> simp [*, failure]
theorem st_move {m} (c : U.word m.co) (h : move E w m = some v) : St U E w v ∨ ∃ p b t c s, m = .mine p b t ∧ w.chain p = some c ∧ N.ok c b t = some s ∧ sigOk E w s = true ∧ v = mine E w c b := by
  cases m <;> simp only [move, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.pure_def, Option.some.injEq, Option.ite_none_right_eq_some, grd, Bool.and_eq_true] at h
  case mine => obtain ⟨c, a, s, b, _, g, rfl⟩ := h; exact .inr ⟨_, _, _, c, s, rfl, a, b, g.1.1.1.1, rfl⟩
  all_goals left
  case boot => obtain ⟨_, _, rfl⟩ := h; exact (fr_put.trans fr_close).st
  case image => obtain ⟨_, _, rfl⟩ := h; exact fr_put.st
  case act a _ _ =>
    obtain ⟨_, _, x, e, _, g, _, _, rfl⟩ := h; split; exact fr_feed.st
    refine (st_new fun y m => ?_).trans ((fr0).to.trans fr_feed).st
    cases a <;> simp at m; cases e; exact m ▸ g.1.2
  case new => obtain ⟨g, rfl⟩ := h; exact st_new fun _ m => mem_singleton.1 m ▸ g
  case lie => subst h; exact ((fr0).add rfl).st
  case press => subst h; exact st_answer c
  case reply => obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h; exact fr_feed.st
  case forge => obtain ⟨_, _, _, _, rfl⟩ := h; exact fr_feed.st
  case pass => obtain ⟨_, _, rfl⟩ := h; exact st_pass c
  case drop => obtain ⟨_, _, rfl⟩ := h; exact ((fr0).to.trans fr_feed).st
  case mean => obtain ⟨_, _, rfl⟩ := h; exact (fr0).to.st
  case net | lose => obtain ⟨_, rfl⟩ := h; first | exact fr_feed.st | exact (fr0).to.st
  all_goals subst h; first | exact fr_feed.st | exact (fr0).to.st
theorem mine_eq {c b} : let v := mine E w c b; v.recs = w.recs ∧ v.acts = w.acts ∧ v.chains = w.chains ++ [b :: c] ∧
    (.loss ∈ v.alarm → .loss ∈ w.alarm ∨ ¬∀ k ∈ accs E w, ∀ y ∈ walk k.1 0 c b, lossOk w c b k y = true) := by
  simp only [mine, World.ring]; repeat' split
  all_goals simp_all
theorem Play.acts (p : Play U E w) : ∀ i, ∀ a ∈ w.acts[i]?, U.act i a := by cases p with | nil => nofun | cons _ _ h => exact h.act
theorem Play.rq (p : Play U E w) : RQ U w := by cases p with | nil => nofun | cons _ _ h => exact fun r m => by obtain ⟨r, m', rfl⟩ := mem_map.1 m; exact h.rq r m'
theorem step_inv {m} (s : step E w m = some v) : ∃ u ok, move E w m = some u ∧ v = u.ring .live ok := by
  obtain ⟨u, m, rfl⟩ := Option.map_eq_some_iff.1 s; exact ⟨u, _, (Option.filter_eq_some_iff.1 m).1, rfl⟩
theorem Play.winv (f : E.wf = true) (p : Play U E w) : WInv U E w := by
  induction p with
  | nil => exact ⟨nofun, fun _ _ _ n _ _ x => let ⟨p, m⟩ := exists_mem_of_ne_nil _ n; (nomatch x p m), nofun, fun c m => mem_singleton.1 m ▸ trivial, f⟩
  | @cons w _ _ p s h i =>
    have q := (Play.cons p s h).rq; obtain ⟨u, _, m, rfl⟩ := step_inv s; have f := (Fr.st (E := E) (fr0).ring) q; refine f.2.1 ?_
    rcases st_move h.co m with a | ⟨_, b, t, c, sg, rfl, a, o, -, rfl⟩; exact (a f.1).2.1 i
    obtain ⟨x, y, z, -⟩ := mine_eq (E := E) (w := w) (c := c) (b := b); refine ⟨x ▸ i.old (by simp [Ap, x]) (by simp [World.pay, y]), by simpa only [Full, Ap, x] using i.un, y ▸ i.ac, fun d m => ?_, i.wf⟩
    rcases mem_append.1 (z ▸ m) with m | m; exact i.ch d m; rw [mem_singleton.1 m]; exact ⟨⟨t, sg, h.blk _ _ _ rfl c a, o⟩, i.ch c (mem_of_find?_eq_some a)⟩
end LedgerRules.HushGames
