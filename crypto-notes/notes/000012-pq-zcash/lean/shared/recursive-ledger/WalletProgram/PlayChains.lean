import WalletProgram.PlayInduction
/-! Chains and answers in a play, for any program. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {U : Univ P} {E : Env N} {w v : World P}
def Univ.Uq (U : Univ P) : Prop := ∀ a b, U.ch a → U.ch b → tipOf a = tipOf b → a = b
theorem Univ.ch_drop : ∀ n {c}, U.ch c → U.ch (c.drop n) | 0, _, h => h | _ + 1, [], h => h | n + 1, _ :: _, h => ch_drop n h.2
theorem under_sfx (u : U.Uq) {a c} (x : U.ch a) (y : U.ch c) (h : under a c = true) : a <:+ c := by
  simp only [under, Bool.and_eq_true, beq_iff_eq] at h; exact u _ _ (U.ch_drop _ y) x h.2 ▸ drop_suffix ..
theorem chain_eq (u : U.Uq) (i : ∀ c ∈ w.chains, U.ch c) {c} (m : c ∈ w.chains) : w.chain (tipOf c) = some c := by
  cases e : w.chain (tipOf c) with
  | none => simpa using find?_eq_none.1 e c m
  | some d => rw [u d c (i d (mem_of_find?_eq_some e)) (i c m) (by simpa using find?_some e)]
structure CI (w : World P) : Prop where
  sfx : ∀ e ∈ w.chains, ∀ d, d <:+ e → d ∈ w.chains
  best : w.best ∈ w.chains
  deep : ∀ e ∈ w.chains, e.drop N.fin <:+ w.best
theorem CI.nil : CI ({} : World P) := ⟨by simp, mem_cons_self, by simp⟩
theorem CI.of (i : CI w) (a : v.chains = w.chains) (b : v.best = w.best) : CI v := ⟨a ▸ i.sfx, a ▸ b ▸ i.best, a ▸ b ▸ i.deep⟩
theorem Prim.ci (p : Prim U E w v) (u : U.Uq) (j : ∀ c ∈ w.chains, U.ch c) (i : CI w) : CI v := by
  cases p with
  | soft a => exact i.of a.same.1 a.same.2.1 | feed => exact i.of (feed_fm ..).same.2.1 (feed_fm ..).same.2.2.1 | answer => exact i.of answer_eq.1.2.1 answer_eq.1.2.2.1
  | @boot _ j _ _ _ _ _ _ _ _ co h => obtain ⟨g, o, k, os, l, e⟩ := boot_inv h; have := (close_fm (E := E) (h := g) (co := co) (old := o) (tok := k) (os := os) (put_at (E := E) (h := g) l).1 rfl).same; rw [← e] at this; exact i.of this.2.1 this.2.2.1
  | @mine c b t s m x o _ y z =>
    obtain ⟨⟨-, e, f, -⟩, -⟩ := mine_e (E := E) (w := w) (c := c) (b := b); have d : U.ch (b :: c) := ⟨⟨t, s, x, o⟩, j c m⟩
    refine ⟨fun a n g k => ?_, ?_, fun a n => ?_⟩ <;> rw [e] at * <;> try rw [f]
    · rcases mem_append.1 n with n | n; exact mem_append_left _ (i.sfx a n g k)
      rcases suffix_cons_iff.1 (mem_singleton.1 n ▸ k) with rfl | k; simp; exact mem_append_left _ (i.sfx c m g k)
    · split; simp; exact mem_append_left _ i.best
    · rcases mem_append.1 n with n | n <;> split
      · exact (under_sfx u (U.ch_drop _ (j a n)) (j c m) (y a n)).trans (suffix_cons ..)
      · exact i.deep a n
      · exact mem_singleton.1 n ▸ drop_suffix ..
      · exact mem_singleton.1 n ▸ under_sfx u (U.ch_drop _ d) (j _ i.best) (z.resolve_left ‹_›)
/-! Answers come from answer alone. -/
structure Apd (w v : World P) : Prop where
  told : v.told = w.told
  recs : ∃ l, v.recs = w.recs ++ l ∧ ∀ r ∈ l, r.ans = none
theorem Apd.of (a : v.told = w.told ∧ v.recs = w.recs) : Apd w v := ⟨a.1, [], by simp [a.2], nofun⟩
theorem Apd.trans {u} (a : Apd w v) (b : Apd v u) : Apd w u := let ⟨x, l, e, p⟩ := a; let ⟨y, l', e', p'⟩ := b; ⟨y.trans x, l ++ l', by simp [e', e], fun r m => (mem_append.1 m).elim (p r) (p' r)⟩
theorem ap_emit {i co} (o) : Apd w (emit E i co w o) := by
  unfold emit; split; exact .of ⟨rfl, rfl⟩; dsimp only; split
  case h_2 => unfold onAsk; dsimp only; refine ⟨?_, [_], congrArg (· ++ _) ?_, fun r m => mem_singleton.1 m ▸ rfl⟩ <;> split <;> simp only [World.at, ring_def]
  case h_3 => unfold onSend; exact .of (by simp only [World.at, ring_def, and_self])
  case h_4 => unfold onShow; exact .of (by simp only [World.at, ring_def, and_self])
  all_goals exact .of (by simp only [World.at, ring_def, and_self])
theorem ap_emits {i co} : ∀ (l : List _) (w : World P), Apd w (l.foldl (emit E i co) w) | [], _ => .of ⟨rfl, rfl⟩ | a :: l, _ => (ap_emit a).trans (ap_emits l _)
theorem ap_close {i co h old tok os} : Apd w (close E w i co h old tok os) := by
  unfold close; dsimp only; generalize e : foldl (emit E i co) _ os = u; have : Apd w u := e ▸ Apd.trans (.of (by simp only [ring_def, and_self])) (ap_emits _ _); exact ⟨this.1, this.2⟩
theorem ap_feed {i co x} : Apd w (feed E i co w x) := by unfold feed; split; exact .of ⟨rfl, rfl⟩; exact ap_close
/-- an approved record of v is one of w, or the one that was just answered -/
theorem Prim.yes (p : Prim U E w v) : ∃ x : Option (Rec P), (∀ r ∈ v.recs, r.yes = true → r.e ∈ w.recs.map (·.e) ∨ x = some r) ∧
    ∀ r ∈ x, r.round = w.told.count r.id ∧ ∃ q ∈ r.who, ∃ s ∈ r.scr, approves E w q r.id s = true := by
  have ap {w v : World P} (a : Apd w v) : ∀ r ∈ v.recs, r.yes = true → r.e ∈ w.recs.map (·.e) := fun r m y => by
    obtain ⟨-, l, e, p⟩ := a; exact mem_map_of_mem ((mem_append.1 (e ▸ m)).resolve_right fun m => by simp [Rec.yes, p r m] at y)
  cases p with
  | soft a => obtain ⟨l, e, p⟩ := a.recs; exact ⟨none, fun r m y => .inl ((mem_append.1 (e ▸ mem_map_of_mem m)).resolve_right fun m => by simp [Rec.yes, show r.ans = none from (p _ m).2.2.1] at y), fun _ z => absurd z (Option.not_mem_none _)⟩
  | @feed i co x => have a := ap (ap_feed (E := E) (w := w) (i := i) (co := co) (x := x)); exact ⟨none, fun r m y => .inl (a r m y), fun _ z => absurd z (Option.not_mem_none _)⟩
  | @boot _ j _ _ _ _ _ _ _ _ _ h =>
    obtain ⟨g, _, _, _, l, e⟩ := boot_inv h; have a : Apd (put w j g) v := by rw [e]; exact ap_close
    exact ⟨none, fun r m y => .inl (by rw [← put_e (i := j) (h := g)]; exact ap a r m y), fun _ z => absurd z (Option.not_mem_none _)⟩
  | @mine c b => rw [(mine_eq (E := E) (w := w) (c := c) (b := b)).1]; exact ⟨none, fun r m _ => .inl (mem_map_of_mem m), fun _ z => absurd z (Option.not_mem_none _)⟩
  | @answer k co no =>
    unfold HushGames.answer; split; exact ⟨none, fun r m _ => .inl (mem_map_of_mem m), fun _ z => absurd z (Option.not_mem_none _)⟩
    split; exact ⟨none, fun r m _ => .inl (mem_map_of_mem m), fun _ z => absurd z (Option.not_mem_none _)⟩
    rename_i r a _ p b; extract_lets d y sd out use w0 w2 w1 hs; have e : w1.recs = w.recs ∧ w1.told = w.told := by simp only [w1, w2, w0, ring_def, and_self]
    clear_value w1; dsimp only; rw [e.1, e.2]
    generalize g : ({ r with scr := _, ans := _, no := _, round := _ } : Rec P) = z
    refine ⟨(some z).filter (·.yes), fun x m u => (mem_or_eq_of_mem_set m).imp mem_map_of_mem fun e => by subst e; simp [u], fun x m => ?_⟩
    obtain ⟨m, u⟩ := Option.filter_eq_some_iff.1 m; cases m; subst g; simp only [Rec.yes, Option.any_some, Option.isSome_map, Option.isSome_iff_exists] at u; obtain ⟨t, u⟩ := u
    obtain ⟨u, c⟩ := Option.filter_eq_some_iff.1 u; exact ⟨rfl, p, (Option.filter_eq_some_iff.1 b).1, t.1, congrArg (Option.map _) u, (Bool.and_eq_true_iff.1 c).2⟩
/-- one name each time an act is said -/
def RN (w : World P) : Prop := ∀ a ∈ w.recs, ∀ b ∈ w.recs, a.yes = true → b.yes = true → a.id = b.id → a.round = b.round → ∀ x ∈ a.pay, ∀ y ∈ b.pay, x.name = y.name
theorem Prim.rn (p : Prim U E w v) (i : RN w) : RN v := by
  obtain ⟨z, h, k⟩ := p.yes
  have old {a : Rec P} (m : a.e ∈ w.recs.map (·.e)) : ∃ r ∈ w.recs, r.yes = a.yes ∧ r.id = a.id ∧ r.round = a.round ∧ r.pay = a.pay := by
    obtain ⟨r, m, e⟩ := mem_map.1 m; exact ⟨r, m, (congrArg Rec.yes e :), (congrArg Rec.id e :), (congrArg Rec.round e :), (congrArg Rec.pay e :)⟩
  have mix {a b : Rec P} (m : a.e ∈ w.recs.map (·.e)) (n : z = some b) (y : a.yes = true) (e : a.id = b.id) (f : a.round = b.round) : ∀ x ∈ a.pay, ∀ y ∈ b.pay, x.name = y.name := fun x u t s => by
    obtain ⟨r, m, r1, r2, r3, r4⟩ := old m; obtain ⟨g, q, -, sc, c, ap⟩ := k b n; unfold Rec.pay at s; rw [c] at s; cases sc <;> cases s
    have := all_eq_true.1 (Bool.and_eq_true_iff.1 ap).2 r m; simpa [r1, r2, r3, r4, y, e, f, g, show a.pay = some x from u] using this
  intro a m b n x y e f; rcases h a m x with s | s <;> rcases h b n y with t | t
  · obtain ⟨r, m, r1, r2, r3, r4⟩ := old s; obtain ⟨q, n, q1, q2, q3, q4⟩ := old t; rw [← r4, ← q4]; exact i r m q n (r1 ▸ x) (q1 ▸ y) (by omega) (by omega)
  · exact mix s t x e f
  · exact fun c u d o => (mix t s y e.symm f.symm d o c u).symm
  · cases s.symm.trans t; exact fun c u d o => by cases u.symm.trans o; rfl
variable (U E) in
/-- law: pages that show one name are not mined under two txids -/
def LawN : Prop := ∀ {p p' q q' z z' y y' c}, Drew U E p q (.pay z 0) y → Drew U E p' q' (.pay z' 0) y' → z.name = z'.name → U.ch c → P.about q ∈ mined c → P.about q' ∈ mined c → P.about q = P.about q'
theorem WInv.pressed (i : WInv U E w) {x a} (m : a ∈ w.pressed x) : a.1 ∈ w.recs ∧ a.1.yes = true ∧ P.about a.1.q = x ∧ ∃ p y, ∃ z ∈ a.1.pay, Drew U E p a.1.q (.pay z 0) y := by
  obtain ⟨r, m', e⟩ := mem_filterMap.1 m; simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff, Bool.and_eq_true, beq_iff_eq] at e; obtain ⟨⟨⟨y, s⟩, t⟩, _, -, rfl⟩ := e
  refine ⟨m', y, t, ?_⟩; simp only [Rec.yes, Option.any_eq_true, Option.isSome_iff_exists] at y; obtain ⟨_, y, g, rfl⟩ := y
  obtain ⟨p, sc, -, b, d, -, -, f⟩ := i.rc _ (mem_map_of_mem m') g y; unfold Rec.pay at s ⊢; dsimp only at b ⊢; rw [b] at s ⊢; cases sc <;> cases s
  cases (f _ _ rfl).1; exact ⟨p, g, _, rfl, d⟩
/-- ONCE, the round clause -/
theorem once_round (l : LawN U E) (i : WInv U E w) (r : RN w) {c x y} (h : U.ch c) (a : x ∈ mined c) (b : y ∈ mined c) (n : x ≠ y) :
    ((w.pressed x).all fun a => (w.pressed y).all fun b => a.1.id != b.1.id || a.1.round != b.1.round) = true := by
  simp only [all_eq_true, Bool.or_eq_true, bne_iff_ne]; intro s u t o; obtain ⟨s1, s2, rfl, _, _, z, s3, s4⟩ := i.pressed u; obtain ⟨t1, t2, rfl, _, _, z', t3, t4⟩ := i.pressed o
  exact Classical.byContradiction fun k => n (l s4 t4 (r _ s1 _ t1 s2 t2 (by omega) (by omega) _ s3 _ t3) h a b)
/-! Names of blocks are apart in a run. -/
theorem ch_fold {α} {f : World P → α → World P} (h : ∀ w a, (f w a).chains = w.chains) : ∀ (l : List α) w, (l.foldl f w).chains = w.chains | [], _ => rfl | a :: l, w => (ch_fold h l _).trans (h w a)
theorem ch_pass {i h slow co} : (pass E w i h slow co).chains = w.chains := by
  unfold pass; extract_lets w1 nw net w2 w3 w5 w4
  have n (w y) : (net w y).chains = w.chains := by unfold net; split; exact fr_feed.ch; rfl
  have z : w1.chains = w.chains := by unfold w1; split <;> rfl
  have b : w3.chains = w2.chains := ch_fold (fun w x => by dsimp only; split; rfl; split; rfl; exact fr_feed.ch.trans answer_eq.1.2.1) _ _
  have e : w4.chains = w3.chains := by unfold w4; split; exact fr_feed.ch; exact fr_feed.ch.trans fr_feed.ch
  exact (ch_fold (fun _ _ => fr_feed.ch) _ _).trans (e.trans (b.trans ((ch_fold n _ _).trans ((n _ _).trans z))))
theorem ch_step {m} (h : step E w m = some v) : v.chains = w.chains ∧ (∀ p b t, m ≠ .mine p b t) ∨ ∃ p b t c, m = .mine p b t ∧ w.chain p = some c ∧ w.chain (N.id b) = none ∧ v.chains = w.chains ++ [b :: c] := by
  obtain ⟨u, ok, h', rfl⟩ := step_inv h; clear h; have h := h'; clear h'; rw [ring_eq.1]
  cases m <;> simp only [move, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.pure_def, Option.some.injEq, Option.ite_none_right_eq_some, grd, Bool.and_eq_true] at h
  case mine => obtain ⟨c, a, s, b, _, g, rfl⟩ := h; exact .inr ⟨_, _, _, c, rfl, a, by simpa using g.1.1.1.2, mine_eq.2.2.1⟩
  all_goals refine .inl ⟨?_, nofun⟩
  case boot => obtain ⟨_, _, rfl⟩ := h; exact fr_close.ch
  case act => obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h; refine fr_feed.ch.trans ?_; split <;> rfl
  case press => subst h; exact answer_eq.1.2.1
  case reply => obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h; exact fr_feed.ch
  case forge => obtain ⟨_, _, _, _, rfl⟩ := h; exact fr_feed.ch
  case pass => obtain ⟨_, _, rfl⟩ := h; exact ch_pass
  case drop => obtain ⟨_, _, rfl⟩ := h; exact fr_feed.ch
  case net => obtain ⟨_, rfl⟩ := h; exact fr_feed.ch
  case image | mean => obtain ⟨_, _, rfl⟩ := h; rfl
  case new | lose => obtain ⟨_, rfl⟩ := h; rfl
  case wait | lie => subst h; rfl
  all_goals subst h; exact fr_feed.ch
theorem run_snoc {a m} (h : run E (a ++ [m]) = some v) : ∃ w, run E a = some w ∧ step E w m = some v := by simpa [run, foldlM_append, Option.bind_eq_some_iff] using h
theorem run_ch : ∀ (a : List (Move P)) {v}, run E a.reverse = some v → [] ∈ v.chains ∧ (∀ x ∈ v.chains, ∀ y ∈ v.chains, tipOf x = tipOf y → x = y) ∧
    (∀ l w, l <+: a.reverse → run E l = some w → w.chains ⊆ v.chains) ∧ ∀ p b t, .mine p b t ∈ a → ∃ c ∈ v.chains, tipOf c = p ∧ b :: c ∈ v.chains
  | [], _, h => by cases h; exact ⟨mem_cons_self, by simp, fun l w p e => by cases prefix_nil.1 p; cases e; exact fun _ => id, nofun⟩
  | m :: a, v, h => by
    rw [reverse_cons] at h ⊢; obtain ⟨w, x, y⟩ := run_snoc h; obtain ⟨i0, i1, i2, i3⟩ := run_ch a x; have s := ch_step y
    have up : w.chains ⊆ v.chains := by rcases s with ⟨e, -⟩ | ⟨_, _, _, _, -, -, -, e⟩ <;> simp [e]
    refine ⟨up i0, ?_, fun l u p e => ?_, fun p b t n => ?_⟩
    · rcases s with ⟨e, -⟩ | ⟨_, b, _, c, -, -, f, e⟩ <;> rw [e]; exact i1
      have f := find?_eq_none.1 f; intro x u y z k; rcases mem_append.1 u with u | u <;> rcases mem_append.1 z with z | z
      · exact i1 x u y z k
      · cases mem_singleton.1 z; exact absurd (beq_iff_eq.2 k) (f x u)
      · cases mem_singleton.1 u; exact absurd (beq_iff_eq.2 k.symm) (f y z)
      · rw [mem_singleton.1 u, mem_singleton.1 z]
    · rcases prefix_concat_iff.1 p with rfl | p; cases h.symm.trans e; exact fun _ => id; exact (i2 l u p e).trans up
    · rcases mem_cons.1 n with rfl | n; rotate_left; exact let ⟨c, x, y, z⟩ := i3 p b t n; ⟨c, up x, y, up z⟩
      rcases s with ⟨-, e⟩ | ⟨_, _, _, c, ⟨⟩, f, -, e⟩; exact absurd rfl (e _ _ _); exact ⟨c, up (mem_of_find?_eq_some f), by simpa using find?_some f, by simp [e]⟩
theorem uq_of {ms : List (Move P)} (h : run E ms = some v) : (Univ.of E ms).Uq := by
  obtain ⟨i0, i1, i2, i3⟩ := run_ch ms.reverse (by simpa using h); rw [reverse_reverse] at i2
  have m : ∀ c, (Univ.of E ms).ch c → c ∈ v.chains
    | [], _ => i0
    | b :: c, ⟨⟨t, _, ⟨w, p, ⟨l, a, r⟩, n, f⟩, _⟩, _⟩ => by
      obtain ⟨d, x, y, z⟩ := i3 p b t (mem_reverse.2 n); rwa [i1 c (i2 l w a r (mem_of_find?_eq_some f)) d x (by simpa [y] using find?_some f)]
  exact fun a b x y => i1 a (m a x) b (m b y)
theorem meets_uq {calls g} {Law : Env N → Univ P → Prop} (a : ∀ E U w, E.wf → U.Uq → Law E U → Play U E w → g ∉ w.alarm)
    (b : ∀ E ms w, E.wf → ms.length < 2 ^ 32 → run E ms = some w → w.now < 2 ^ 32 → ¬N.clash (calls E ms) → Law E (.of E ms)) : Meets P calls g :=
  meets_of (Law := fun E U => U.Uq ∧ Law E U) (fun E U w f l => a E U w f l.1 l.2) fun E ms w f l r t n => ⟨uq_of r, b E ms w f l r t n⟩
end LedgerRules.HushGames
#print axioms LedgerRules.HushGames.meets_uq
#print axioms LedgerRules.HushGames.Prim.ci
#print axioms LedgerRules.HushGames.once_round
