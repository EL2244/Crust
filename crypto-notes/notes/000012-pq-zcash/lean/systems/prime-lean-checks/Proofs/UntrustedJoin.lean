import Proofs.FrontierEpoch
import Proofs.ArchiveHostLaws
import Proofs.ProductCommutes
/-! Joining from untrusted data. -/
set_option linter.deprecated false
namespace PrimeDesign.PrunedValidator
variable {c : Cfg} {E : Env} {C : Ev → Prop} {F F' : List Ent}
def Ep (c : Cfg) (E : Env) (C : Ev → Prop) (F : List Ent) (y : Nat) (lo a : W) (p : List W) : Prop :=
  ∃ b, Ch c E C lo a p (wd c F y) b ∧ a ∈ b ∧ ∀ x, (y, x) ∈ F.flatMap (·.2.2) ↔ x ∈ b
def Eqv (c : Cfg) (F F' : List Ent) (y : Nat) : Prop := wd c F y = wd c F' y ∧ ∀ x, (y, x) ∈ F.flatMap (·.2.2) ↔ (y, x) ∈ F'.flatMap (·.2.2)
theorem Ep.inj (G : Good E C) (hc : c.Ok) {y lo lo' a p p' m m'} (he : Hs E C .ep m lo) (he' : Hs E C .ep m' lo') (h1 : Ep c E C F y lo a p) (h2 : Ep c E C F' y lo' a p') :
    lo = lo' ∧ p = p' ∧ Eqv c F F' y :=
  let ⟨_, a, _, b⟩ := h1; let ⟨_, a', _, b'⟩ := h2; let ⟨e1, e2, e3, e4⟩ := a.inj G hc he he' a'; ⟨e1, e2, e3, fun x => (b x).trans (e4 ▸ (b' x).symm)⟩
/-- A run from entry g at height t, at height n. -/
structure Two (c : Cfg) (E : Env) (C : Ev → Prop) (t : Nat) (g : W) (n : Nat) (s : FileHist.St) (F : List Ent) : Prop where
  old : Old c F n
  seen : s.seen = F.flatMap (·.2.2)
  ws : s.words = wd c F (c.ep n)
  low : c.ep t ≤ c.ep n ∧ ∀ x ∈ s.seen, c.ep t ≤ x.1
  cur : ∃ p, s.pos = p ++ [s.a] ∧ p.length ≤ n % 2 ^ c.lgE * 2 ^ (c.dj - c.lgE) ∧ Ep c E C F (c.ep n) s.lo s.a p
  prev : c.ep n = c.ep t ∧ s.lo = g ∨ ∃ y lo a p f z, c.ep n = y + 1 ∧ c.ep t ≤ y ∧ Ep c E C F y lo a p ∧ Hs E C .ez [a, num y, f, lo] z ∧
    Hs E C .ep [z, num (y + 1)] s.lo ∧ (lo = g ∨ ∃ m, Hs E C .ep m lo)
theorem two_one {t g} : Two c E C t g t ⟨g, g, [g], [], [(c.ep t, g)]⟩ [(t, [], [(c.ep t, g)])] :=
  ⟨old_one, rfl, by simp [wd], ⟨Nat.le_refl _, by simp⟩, ⟨[], rfl, Nat.zero_le _, [g], by simpa [wd] using Ch.ent, by simp, by simp⟩, .inl ⟨rfl, rfl⟩⟩
theorem Old.seen {n} (h1 : Old c F n) : ∀ x ∈ F.flatMap (·.2.2), x.1 ≤ c.ep n := fun x hx =>
  let ⟨e, a, b⟩ := List.mem_flatMap.mp hx; let ⟨_, k1, _, k⟩ := h1 0 e a; Nat.le_trans (k x b) (BuilderHist.ep_mono k1)
theorem Two.step (hc : c.Ok) {t g n s z l} (I : Two c E C t g n s F) (h1 : Ok E C (FileHist.tick c s n l) z) (h2 : ∀ x ∈ l, Ok E C (name c .tg x.2) x.1)
    (h3 : (l.length + 2) * 2 ^ c.lgE ≤ 2 ^ c.dj) : ∃ nw, z.seen = nw ++ s.seen ∧ Two c E C t g (n + 1) z ((n, l.flatMap (·.2), nw) :: F) ∧
      (c.ep n < c.ep (n + 1) → z.lo = z.a ∧ z.pos = [z.a] ∧ z.words = []) := by
  simp only [FileHist.tick, FileHist.shut, ok_bind, ok_pure, ok_ite, ok_h] at h1
  obtain ⟨u, a1, ⟨a, ps⟩, a2, a3⟩ := h1
  obtain ⟨p, e1, e2, b, e3, e4, e5⟩ := I.cur
  obtain ⟨q, f1, f2, f3⟩ := e3.sts h2 (e1 ▸ a1)
  have hE := Nat.two_pow_pos c.lgE
  have k0 : 2 ^ c.dj = 2 ^ (c.dj - c.lgE) * 2 ^ c.lgE := by rw [← Nat.pow_add, Nat.sub_add_cancel (by have := hc.2.2.2.2.2.2.2.1; omega)]
  have k1 := Nat.le_of_mul_le_mul_right (k0 ▸ h3) hE
  have k2 := Nat.mul_le_mul_right (2 ^ (c.dj - c.lgE)) (Nat.mod_lt n hE)
  rw [Nat.succ_mul, Nat.mul_comm (2 ^ c.lgE), ← k0] at k2
  obtain ⟨r, b', g1, g2, g3, g4, g5⟩ : ∃ r b', ps = r ++ [a] ∧ r.length ≤ p.length + l.length + 1 ∧ Ch c E C s.lo a r (wd c F (c.ep n) ++ l.flatMap (·.2)) b' ∧ a ∈ b' ∧
      ∀ x, x = a ∨ x ∈ b ↔ x ∈ b' := by
    rcases a2 with ⟨rfl, rfl⟩ | ⟨_, r, j1, d, j2, j3⟩
    · cases ok_foldlM_nil.mp a1; exact ⟨q, b, f1, by omega, f3, e4, fun x => ⟨fun h => h.elim (· ▸ e4) id, .inr⟩⟩
    · cases j3; rw [f1] at j1 ⊢
      exact ⟨_, _, rfl, by simp; omega, f3.zb (by simp; omega) j1 j2, List.mem_cons_self, fun _ => List.mem_cons.symm⟩
  have e6 : c.ep (n + 1) ≤ c.ep n + 1 := BuilderHist.ep_step (c := c) (n + 1)
  have e7 : c.ep n ≤ c.ep (n + 1) := BuilderHist.ep_mono (Nat.le_succ _)
  have lw := I.low
  have sn := I.old.seen
  have ws := fun nw => I.old.ws (w := l.flatMap (·.2)) (s := nw)
  rcases a3 with ⟨sm, f, _, w, ⟨_, _, j1⟩, a', j2, rfl⟩ | ⟨sm, rfl⟩
  · simp only [if_pos sm] at ws
    refine ⟨[(c.ep n + 1, a'), (c.ep n, a)], rfl, ⟨I.old.step (by simp; omega), congrArg (_ :: _ :: ·) I.seen, ws _, ⟨by omega, by simpa using ⟨by omega, lw.1, fun a b => lw.2 (a, b)⟩⟩,
      ⟨[], rfl, Nat.zero_le _, [a'], ws _ ▸ .ent, List.mem_cons_self, fun x => ?_⟩, .inr ⟨c.ep n, s.lo, a, r, f, w, by omega, lw.1,
        ⟨b', by rwa [wd_cons, if_pos rfl], g4, fun x => by simp [← g5, ← e5]⟩, j1, j2, I.prev.imp (·.2) fun ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ => ⟨_, h⟩⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩
    rw [show c.ep (n + 1) = c.ep n + 1 by omega, List.flatMap_cons]
    simp only [List.mem_append, List.mem_cons, Prod.mk.injEq, true_and, List.not_mem_nil, or_false]
    exact ⟨fun h => h.elim (·.resolve_right fun h => by omega) fun h => by have := sn _ h; dsimp only at this; omega, fun h => .inl (.inl h)⟩
  · simp only [if_neg sm] at ws
    have e8 : c.ep (n + 1) = c.ep n := by omega
    have e9 : (n + 1) % 2 ^ c.lgE = n % 2 ^ c.lgE + 1 := by
      have := Nat.div_add_mod n (2 ^ c.lgE); have := Nat.div_add_mod (n + 1) (2 ^ c.lgE)
      rw [show (n + 1) / 2 ^ c.lgE = n / 2 ^ c.lgE from e8] at this; omega
    refine ⟨[(c.ep n, a)], rfl, ⟨I.old.step (by simp; omega), congrArg (_ :: ·) I.seen, I.ws ▸ ws _, ⟨by omega, by simpa using ⟨lw.1, fun a b => lw.2 (a, b)⟩⟩,
      ⟨r, g1, by rw [e9, Nat.succ_mul]; omega, b', ws _ ▸ g3, g4, fun x => by simp [e8, ← g5, ← e5]⟩, I.prev.imp (fun h => ⟨e8.trans h.1, h.2⟩) fun ⟨y, lo, a, p, f, z, h1, h2, ⟨b, h3, h4, h5⟩, h6⟩ =>
        ⟨y, lo, a, p, f, z, e8.trans h1, h2, ⟨b, by rwa [wd_cons, if_neg (by omega)], h4, fun x => by simp [h1, ← h5]⟩, h6⟩⟩, fun h => absurd h sm⟩
theorem mem_wd {y x} : x ∈ wd c F y ↔ ∃ e ∈ F, c.ep e.1 = y ∧ x ∈ e.2.1 := by
  simp only [wd, List.mem_flatMap, List.mem_filter, List.mem_reverse, decide_eq_true_eq, and_assoc]
theorem ep0 : c.ep 0 = 0 := by simp [Cfg.ep]
variable (c) (pool : Int) in
def jst : Nd → List (List W) → Pg Nd := (fun n l => do
    need ((l.length + 2) * 2 ^ c.lgE ≤ 2 ^ c.dj); let s ← tick c (n.view c).st n.now.len (← l.mapM fun w => do pure (← name c .tg w, w))
    pure ⟨⟨n.now.len + 1, s.a, s.lo, s.fr, pool⟩, [], (n.now.len, s.words, s.seen) :: n.log⟩)
/-- The node n follows the state s. -/
def Jn (c : Cfg) (E : Env) (C : Ev → Prop) (n : Nd) (s : FileHist.St) : Prop := n.now.a = s.a ∧ n.now.lo = s.lo ∧ Rep E C c.dj s.pos n.now.fr ∧ s.words = wd c n.log (c.ep n.now.len)
theorem Jn.view {n s} (J : Jn c E C n s) : (n.view c).st = ⟨s.a, s.lo, n.now.fr, s.words, n.log.flatMap (·.2.2)⟩ := by rw [← J.1, ← J.2.1, J.2.2.2]; rfl
variable {pool : Int}
theorem join_two (hc : c.Ok) {t g} : ∀ {ls : List (List (List W))} {n n' s}, Two c E C t g n.now.len s n.log → Jn c E C n s → (∀ u, u < n.now.len + ls.length → c.ep u ≤ c.emax) →
    n.now.pool = pool ∧ n.undo = [] → Ok E C (ls.foldlM (jst c pool) n) n' → n'.now.len = n.now.len + ls.length ∧
    n'.log.length = n.log.length + ls.length ∧ (n'.now.pool = pool ∧ n'.undo = []) ∧ ∃ s, Two c E C t g n'.now.len s n'.log ∧ Jn c E C n' s
  | [], _, _, s, I, J, _, k, h => by cases ok_foldlM_nil.mp h; exact ⟨rfl, rfl, k, s, I, J⟩
  | l :: ls, n, _, s, I, J, he, _, h => by
    simp only [ok_foldlM_cons, jst, ok_bind, ok_need, ok_pure, ok_mapM, J.view] at h
    obtain ⟨_, ⟨_, a1, b, a2, p, a3, rfl⟩, h⟩ := h
    obtain ⟨z, b1, b2⟩ := tick_c J.2.2.1 a3
    obtain ⟨_, _, d1, d2, q1, q2, _, q4, q5, _⟩ := (tick_ok (sn := n.log.flatMap (·.2.2)) b J.2.2.1.top).1 (he n.now.len (by simp))
    cases d1.fn b1; cases d2.fn a3
    obtain ⟨nw, e, I', _⟩ := I.step hc b1 (fun x hx => by obtain ⟨_, _, ⟨_, k, rfl⟩, _⟩ := a2.right x hx; exact k) (a2.len ▸ a1)
    rw [← q4, List.append_cancel_right (e.symm.trans q5)] at I'
    have := join_two hc (ls := ls) (n := ⟨⟨n.now.len + 1, p.a, p.lo, p.fr, pool⟩, [], (n.now.len, p.words, p.seen) :: n.log⟩) I' ⟨q1, q2, b2, I'.ws⟩
      (fun u hu => he u (by simp only [List.length_cons] at *; omega)) ⟨rfl, rfl⟩ h
    exact ⟨this.1.trans (by simp only [List.length_cons]; omega), this.2.1.trans (by simp only [List.length_cons]; omega), this.2.2⟩
theorem run_two (hc : c.Ok) {B} {s : (histFile c).St} {k : Nat} (r : Run c (histFile c) E C B s) : (∀ u, u < B.length → c.ep u ≤ c.emax) → (∀ b ∈ B, (b.length + 2) * 2 ^ c.lgE ≤ 2 ^ c.dj) →
    (∃ g F, Hs E C .ep [0, num 0] g ∧ Two c E C 0 g B.length s F ∧ ∀ t x, Filed B t x ↔ ∃ e ∈ F, e.1 = t ∧ x ∈ e.2.1) ∧ let t := k * 2 ^ c.lgE
    (t ≤ B.length → ∃ g f n, (t ≠ 0 ∨ g = E.H (.ep, [0, num 0])) ∧ Ok E A (add c g (.inl [])) (g, f) ∧ Ok E A (((B.drop t).map (·.map (·.2))).foldlM (jst c pool)
      ⟨⟨t, g, g, f, pool⟩, [], [(t, [], [(c.ep t, g)])]⟩) n ∧ n.now.len = B.length ∧ Old c n.log B.length ∧ Jn c E A n s) := by
  have base := fun g => add_ok (c := c) (E := E) (x := g) (l := []) (f := .inl []) (by rw [Rep, Rp])
  induction r with
  | nil h1 =>
    obtain ⟨a, h0, h2⟩ := (ok_bind (β := FileHist.St)).mp h1
    cases ok_pure.mp h2
    obtain ⟨f, b1, b2⟩ := base a
    refine fun _ _ => ⟨⟨a, [(0, [], [(0, a)])], ok_h.mp h0, by have := @two_one c E C 0 a; rwa [ep0] at this, by simp [Filed]⟩, fun h => ?_⟩
    rw [Nat.le_zero.mp h]
    exact ⟨a, f, _, .inr (ok_h.mp h0).2.symm, b1, ok_pure.mpr rfl, rfl, old_one, rfl, rfl, b2, by simp [wd]⟩
  | @snoc B s b z _ _ h0 h1 ih =>
    intro he cap
    rw [List.length_append, List.length_singleton] at he ⊢
    obtain ⟨⟨g, F, a1, I, a2⟩, ih⟩ := ih (fun u hu => he u (by omega)) fun b hb => cap b (List.mem_append_left _ hb)
    have cb := cap b (by simp)
    obtain ⟨nw, _, I', sm⟩ := I.step hc h1 (fun x hx => (h0 x hx).1) cb
    refine ⟨⟨g, _, a1, I', fun t x => ?_⟩, fun ht => ?_⟩
    · rw [filed_snoc, a2]; simp only [List.mem_cons, exists_eq_or_imp, eq_comm (a := t)]; exact Or.comm
    rcases Nat.lt_or_ge B.length (k * 2 ^ c.lgE) with h | h
    · have e : k * 2 ^ c.lgE = B.length + 1 := by omega
      obtain ⟨s1, s2, s3⟩ := sm (by
        have := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos c.lgE)).mpr h
        simp only [Cfg.ep, ← e, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]; omega)
      obtain ⟨f, b1, b2⟩ := base z.a
      rw [e, List.drop_of_length_le (by simp)]
      exact ⟨z.a, f, _, .inl (Nat.succ_ne_zero _), b1, ok_pure.mpr rfl, rfl, old_one, rfl, s1.symm, s2 ▸ b2, by simp [wd, s3]⟩
    · obtain ⟨g, f, n, b1, b2, b3, b4, b5, J⟩ := ih h
      obtain ⟨_, p, d1, d2, q1, q2, q3, _, _, q6, _, q8⟩ := (tick_ok (sn := n.log.flatMap (·.2.2)) b J.2.2.1).1 (he B.length (by omega))
      cases d1.fn h1
      rw [List.drop_append_of_le_length h, List.map_append]
      refine ⟨g, f, _, b1, b2, ok_foldlM_append.mpr ⟨n, b3, ok_foldlM_cons.mpr ⟨_, ok_bind.mpr ⟨(), ok_need.mpr (by rwa [List.length_map]), ok_bind.mpr ⟨b, ?_,
        ok_bind.mpr ⟨p, by rw [J.view, b4]; exact d2, ok_pure.mpr rfl⟩⟩⟩, ok_pure.mpr rfl⟩⟩, congrArg (· + 1) b4, b4 ▸ (b4 ▸ b5).step (b4 ▸ q6), q1, q2, q3,
        q8.trans (by rw [J.2.2.2, b4]; exact b5.ws)⟩
      clear * - h0
      induction b with
      | nil => exact ok_mapM.mpr .nil
      | cons x b ih => exact ok_mapM.mpr (.cons (ok_bind.mpr ⟨_, ok_true.mpr (h0 x List.mem_cons_self).1.1, ok_pure.mpr rfl⟩) (ok_mapM.mp (ih fun x m => h0 x (List.mem_cons_of_mem _ m))))
theorem Rel.later {acc d Z} : ∀ (ss : List Str) {bs k n v}, Rel c E Z acc d bs k n v →
    ((ss.foldlM (fun (x : Nd × List (W × W)) s => do let y ← x.1.on c acc d s; pure (y.1, x.2 ++ y.2)) (n, v.owed)).run E).map
    (fun x : Nd × List (W × W) => (x.1.now.pool, x.2)) = ((ss.foldlM (onto c _ acc) v).run E).map fun u => (u.ch.pool, u.owed)
  | [], _, _, _, _, ⟨_, _, _, t, _⟩ => by obtain ⟨_, _, _, _, e, I⟩ := t.all; cases e; exact congrArg (fun x => some (x, _)) I.core.2.2.2
  | s :: ss, _, _, n, v, R => by
    rw [List.foldlM_cons, List.foldlM_cons, bind_assoc]
    cases h1 : (onto c _ acc v s).run E with
    | some v' => obtain ⟨y, a, b, R'⟩ := R.fwd (ok_true.mpr h1); rw [run_ok a.1, run_ok h1, pure_bind, ← b]; exact R'.later ss
    | none =>
      cases h2 : (n.on c acc d s).run E with
      | some y => obtain ⟨_, a⟩ := R.back (ok_true.mpr h2); cases a.1.symm.trans h1
      | none => show ((Pg.bind _ _).run E).map _ = ((Pg.bind _ _).run E).map _; rw [run_bind, run_bind, h1, h2]; rfl
theorem joins : Joins := fun c acc d E bs v hc hv => by
  have hE := Nat.two_pow_pos c.lgE
  have l1 := Nat.div_add_mod v.ch.len (2 ^ c.lgE)
  have l2 := Nat.mod_lt v.ch.len hE
  have l3 := Nat.sub_mul (v.ch.len / 2 ^ c.lgE) 1 (2 ^ c.lgE)
  have l4 : c.ep ((v.ch.len / 2 ^ c.lgE - 1) * 2 ^ c.lgE) = v.ch.len / 2 ^ c.lgE - 1 := by simp only [Cfg.ep, Nat.mul_div_cancel _ hE]
  have l5 : c.ep v.ch.len = v.ch.len / 2 ^ c.lgE := rfl
  rw [Nat.mul_comm] at l1
  refine ⟨?_, fun g ls n hj ha => Classical.or_iff_not_imp_left.mpr fun np ss => ?_⟩
  · obtain ⟨Ac, a1, a2⟩ := forget_ok (ok_true.mpr hv)
    have := Ac.2.1
    obtain ⟨g, f, n, b1, b2, b3, _, _, J⟩ := (run_two (k := v.ch.len / 2 ^ c.lgE - 1) hc Ac.1 a1 fun b m => (a2 b m).2).2 (by omega)
    exact ⟨g, n, ok_true.mp (ok_bind.mpr ⟨_, okh, ok_bind.mpr ⟨(), ok_need.mpr ⟨by rw [List.length_map, List.length_drop]; omega, b1⟩, ok_bind.mpr ⟨_, b2, b3⟩⟩⟩), J.1⟩
  obtain ⟨C, G, i0, i1⟩ : ∃ C, Fine E C ∧ Ok E C (forget c (histFile c) acc bs) v ∧ Ok E C (join c v.ch.len v.ch.pool g ls) n :=
    ⟨_, fine_of comm np, ok_of hv ((liveFile c hc E).1.1.1.bind fun _ => .foldlM fun _ _ => q_block (liveFile c hc E).1.1.2 _ _) (List.subset_append_left _ _), ok_of hj q_join (List.subset_append_right _ _)⟩
  clear np hj
  obtain ⟨Ac, a1, a2⟩ := forget_ok i0
  obtain ⟨_, _, La⟩ := (liveFile c hc E).2 _ G _ _ Ac.1 a1 fun b m => Nat.le_trans (a2 b m).1 (cap_ok hc).2
  obtain ⟨g0, F, b1, I, b2⟩ := (run_two (k := 0) (pool := 0) hc Ac.1 a1 fun b m => (a2 b m).2).1
  rw [Ac.2.1] at I a1
  obtain ⟨_, j0, i2⟩ := ok_bind.mp i1
  obtain ⟨_, j4, i3⟩ := ok_bind.mp i2
  obtain ⟨u, j2, hj⟩ := ok_bind.mp i3
  obtain ⟨j1, j3⟩ := ok_need.mp j4
  cases (ok_h.mp j0).fn b1
  have j5 := (add_c (l := []) (f := .inl []) (by rw [Rep, Rp]) j2).2
  obtain ⟨m1, m2, ⟨m3, m5⟩, s, I', J⟩ := join_two hc (n := ⟨⟨_, g, g, u.2, _⟩, [], [(_, [], [(_, g)])]⟩) two_one
    ⟨rfl, rfl, j5, (two_one (E := E) (C := A)).ws⟩
    (fun u hu => a1 u (j1 ▸ hu)) ⟨rfl, rfl⟩ hj
  replace m1 : n.now.len = v.ch.len := m1.trans j1
  rw [m1] at I'; dsimp only at I'
  obtain ⟨p, e1, _, k1⟩ := I.cur
  obtain ⟨p', e2, _, k2⟩ := I'.cur
  rw [← J.1, ha] at k2 e2
  have z0 := ep0 (c := c)
  have := Nat.zero_le (v.ch.len / 2 ^ c.lgE)
  have key : (v.st.lo = s.lo ∧ p = p' ∧ Eqv c F n.log (c.ep v.ch.len)) ∧ ∀ y, c.ep v.ch.len = y + 1 → Eqv c F n.log y := by
    rcases I.prev with ⟨x1, x2⟩ | ⟨y, lo, a, q, f, z, x1, x2, x3, x4, x5, x6⟩ <;> rcases I'.prev with ⟨w1, w2⟩ | ⟨y', lo', a', q', f', z', w1, w2, w3, w4, w5, _⟩ <;> try omega
    · cases j3.resolve_left (by rw [show v.ch.len / 2 ^ c.lgE = 0 by omega]; simp)
      exact ⟨k1.inj G.toGood hc (x2 ▸ b1) (w2 ▸ b1) k2, fun y hy => by omega⟩
    · have k := k1.inj G.toGood hc x5 w5 k2
      cases (show y = y' by omega)
      cases (List.cons.inj (G.toGood.hs x5 (k.1 ▸ w5)).2).1
      cases (G.toGood.hs x4 w4).2
      obtain ⟨_, x7⟩ : ∃ m, Hs E _ .ep m lo := x6.elim (fun e => ⟨_, e ▸ b1⟩) id
      exact ⟨k, fun y2 h => (show y = y2 by omega) ▸ (x3.inj G.toGood hc x7 x7 w3).2.2⟩
  have eq : ∀ y, c.ep v.ch.len ≤ y + 1 → Eqv c F n.log y := fun y hy => by
    rcases Nat.lt_trichotomy y (c.ep v.ch.len) with h | rfl | h
    · exact key.2 y (by omega)
    · exact key.1.2.2
    · exact ⟨(I.old.late h).trans (I'.old.late h).symm, fun x => ⟨fun m => absurd (I.old.seen _ m) (Nat.not_le.mpr h), fun m => absurd (I'.old.seen _ m) (Nat.not_le.mpr h)⟩⟩
  have mem : ∀ x : Nat × W, c.ep v.ch.len ≤ x.1 + 1 → (x ∈ v.st.seen ↔ x ∈ n.log.flatMap (·.2.2)) := fun x h => I.seen ▸ (eq x.1 h).2 x.2
  refine Rel.later (Z := False) (bs := bs) (k := 0) ss ⟨n.log, [], 2 * 2 ^ c.lgE, .nil (ok_true.mpr hv) ⟨⟨m1, ha, J.2.1.trans key.1.1.symm, m3⟩,
    by rw [e1, key.1.2.1, ← e2]; exact J.2.2.1.top, fun ⟨e, x⟩ hx => ⟨mem _ hx, fun a => ⟨fun k => ?_, fun k => ?_⟩⟩, I'.old, I.ws.trans key.1.2.2.1, fun y x hy => ?_, nofun⟩ nofun,
    m5, Nat.le_refl _, Nat.zero_le _, (List.take_of_length_le (by simp only [List.length_singleton] at m2; omega)).symm, Nat.le_refl _, by omega⟩
  · obtain rfl : x = a := of_decide_eq_true (List.find?_some (p := fun y : Nat × W => decide (y.2 = a)) k)
    refine find_uniq ((mem _ hx).mp (List.mem_of_find?_eq_some k)) fun f m => ?_
    have := I'.low.2 _ (I'.seen ▸ m)
    exact (Prod.mk.inj (Option.some.inj ((La.uniq f x ((mem _ (by dsimp only at this ⊢; omega)).mpr m)).symm.trans k))).1
  · obtain rfl : x = a := of_decide_eq_true (List.find?_some (p := fun y : Nat × W => decide (y.2 = a)) k)
    exact La.uniq e x ((mem _ hx).mpr (List.mem_of_find?_eq_some k))
  · rw [← mem_wd, ← (eq y hy).1, mem_wd]; simp only [b2]
    exact ⟨fun ⟨_, a, e, b, q, m⟩ => ⟨e, b, q ▸ a, m⟩, fun ⟨e, b, a, m⟩ => ⟨_, a, e, b, rfl, m⟩⟩
end PrimeDesign.PrunedValidator
#print axioms PrimeDesign.PrunedValidator.joins
