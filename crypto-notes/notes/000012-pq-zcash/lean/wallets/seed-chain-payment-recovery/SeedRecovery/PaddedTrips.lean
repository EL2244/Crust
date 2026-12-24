import SeedRecovery.LeafTrueServer
import SeedRecovery.DistinctTags
/-! Cut and padded trips; answers kept in the cache (paths); Bits.Law on words. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.SeedWallet.Rdr
open List Ver
variable {W κ φ α : Type} [DecidableEq W] [DecidableEq κ] (o : Ops W) (P : Par) (Hs : Hist) (X : Ver W) (au vr : W) (I : Rdr W κ φ α)
/-- trips until no need is left, then the replay; pick: the classes of the next trip, pad: its pads (not held afterwards) -/
def loop (fs : List φ) (srv : Nat × κ → List α) (pick : Cache W κ → List (Nat × κ)) (pad : Cache W κ → List (Nat × κ × α)) : Nat → Cache W κ → Option (Cache W κ)
  | 0, _ => none
  | n + 1, s => if I.plan s fs (I.need (I.keys o P X au vr s fs)) = [] then I.close o P Hs X au vr s fs
    else (I.trip s fs ((pick s).map fun q => (q.1, q.2, srv q)) (pad s)).bind (loop fs srv pick pad n)
/-- own answers of a trip, with unit and feed -/
def own (k : Nat) (fs : List φ) (qs : List (Nat × κ × List α)) : List (Nat × W × φ × α) → Prop := fun kp =>
  ∀ q ∈ qs, ∀ a ∈ q.2.2, ∀ f ρ, fs[q.1]? = some f → I.opn (k + q.1) f a = some ρ → X.oOk o vr ρ = true → ∀ R, I.test (k + q.1) R f = true → ∃ R', I.test (k + q.1) R' f = true ∧ (k + q.1, R', f, a) ∈ kp
/-- Reach, the cache also keeping kp: feed and answer of each row that passes o -/
inductive ReachK (okF : φ → Prop) (okA : φ → α → Prop) (k0 : Nat) (R0 : W) : Cache W κ → List (Nat × W × φ × α) → Prop
  | init : ReachK okF okA k0 R0 ⟨k0, R0, [], [], []⟩ []
  | trip {s fs qs ps s' kp kp'} : ReachK okF okA k0 R0 s kp → (∀ f ∈ fs, okF f ∧ ∀ q ∈ qs, ∀ a ∈ q.2.2, okA f a) → I.trip s fs qs ps = some s' → kp ⊆ kp' →
      I.own o X vr s.k fs qs kp' → ReachK okF okA k0 R0 s' kp'
  | close {s fs s' kp} : ReachK okF okA k0 R0 s kp → (∀ f ∈ fs, okF f) → I.close o P Hs X au vr s fs = some s' → ReachK okF okA k0 R0 s' kp
  | back {s y kp} : ReachK okF okA k0 R0 s kp → y ∈ s.old → ReachK okF okA k0 R0 (I.back s y) kp
  | drop {s old held kp} : ReachK okF okA k0 R0 s kp → old ⊆ s.old → held ⊆ s.held → ReachK okF okA k0 R0 { s with old, held } kp
variable (ch : List (List (Body W))) (rt : Nat → W) (okF : φ → Prop) (okA : φ → α → Prop)
/-- row ρ has a kept answer under root R -/
def Has (kp : List (Nat × W × φ × α)) (R : W) (ρ : Rw W) : Prop := ∃ y ∈ kp, okF y.2.2.1 ∧ okA y.2.2.1 y.2.2.2 ∧ I.test y.1 y.2.1 y.2.2.1 = true ∧
  I.root y.2.2.1 = R ∧ I.opn y.1 y.2.2.1 y.2.2.2 = some ρ
structure InvK (k0 : Nat) (s : Cache W κ) (kp : List (Nat × W × φ × α)) : Prop where
  held : ∀ h ∈ s.held, ∀ ρ ∈ h.rows, X.oOk o vr ρ = true → I.Has okF okA kp h.R ρ
  ok : ∀ y ∈ (s.k, s.R) :: s.old, (∃ h, y.2 = rt h) → ∀ ρ ∈ X.rows o ch, k0 * I.u ≤ ρ.t → ρ.t < y.1 * I.u → X.oOk o vr ρ = true → ∃ n, I.Has okF okA kp (rt n) ρ
variable {o P Hs X au vr I ch rt okF okA} {cut : Nat → Rw W → κ} {s s' : Cache W κ} {fs : List φ} {ans : Rw W → α} {kp : List (Nat × W × φ × α)} {k0 : Nat} {R0 : W}
theorem ReachK.reach (r : I.ReachK o P Hs X au vr okF okA k0 R0 s kp) : I.Reach o P Hs X au vr okF okA k0 R0 s := by
  induction r with
  | init => exact .init | trip _ a e _ _ v => exact .trip v a e | close _ a e v => exact .close v a e | back _ m v => exact .back v m | drop _ a b v => exact .drop v a b
theorem Reach.loop {srv pick pad} (ok : ∀ f ∈ fs, okF f ∧ ∀ q, ∀ a ∈ srv q, okA f a) : ∀ {n s}, I.Reach o P Hs X au vr okF okA k0 R0 s →
    I.loop o P Hs X au vr fs srv pick pad n s = some s' → I.Reach o P Hs X au vr okF okA k0 R0 s'
  | n + 1, s, r, e => by
    rw [Rdr.loop] at e; split at e
    · exact .close r (fun f m => (ok f m).1) e
    · obtain ⟨_, a, b⟩ := Option.bind_eq_some_iff.1 e
      exact Reach.loop ok (.trip r (fun f m => ⟨(ok f m).1, forall_mem_map.2 fun q _ => (ok f m).2 q⟩) a) b
theorem mem_plan {sel q} : q ∈ I.plan s fs sel ↔ ∃ f, fs[q.1]? = some f ∧ q.2 ∈ I.list f ∧ sel f q.2 = true ∧ I.has s.held (f, s.k + q.1) q.2 = false := by
  simp only [plan, mem_dedup, mem_flatMap, mem_map, mem_filter, mem_zipIdx_iff_getElem?, Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨fun ⟨y, a, _, b, e⟩ => by subst e; exact ⟨_, a, b⟩, fun ⟨f, a, b⟩ => ⟨(f, _), a, _, b, rfl⟩⟩
variable (J : I.Index o X vr ch rt cut okF okA)
include J
theorem InvK.fold (v : I.Inv o P Hs X au vr ch rt cut s) (ok : ∀ f ∈ fs, okF f) : ∀ {t : Cache W κ}, t.held = s.held → I.InvK o X vr ch rt okF okA k0 t kp → I.chain t.k t.R fs = true →
    (∀ y ∈ fs.zipIdx t.k, ∀ c ∈ I.list y.1, I.po y.1 c = true → I.has s.held y c = true) → I.InvK o X vr ch rt okF okA k0 (fs.foldl (I.adv o P Hs X au vr) t) kp := by
  induction fs with
  | nil => exact fun _ w _ _ => w
  | cons f r ih =>
    intro t e w c n; simp only [chain, Bool.and_eq_true] at c; rw [zipIdx_cons] at n
    refine ih (fun f m => ok f (.tail _ m)) (t := I.adv o P Hs X au vr t f) e ⟨w.held, forall_mem_cons.2 ⟨fun ⟨h, r⟩ ρ m l1 l2 p => ?_, w.ok⟩⟩ c.2 fun y m => n y (.tail _ m)
    obtain ⟨_, b, T⟩ := J.test _ _ _ _ (ok f (.head _)) c.1 r
    rcases Nat.lt_or_ge ρ.t (t.k * I.u) with l | l; · exact w.ok _ (.head _) b ρ m l1 l p
    have u := mem_unit.2 ⟨m, l, l2⟩
    obtain ⟨x, a, d⟩ := mem_flatMap.1 ((v.live J (y := (f, t.k)) r).2 ⟨u, n _ (.head _) _ (T.list.symm.subset (mem_map_of_mem u)) ((T.pass ρ u).2.1 p)⟩)
    obtain ⟨a1, _, a3⟩ := (mem_on J).1 a
    exact ⟨h, (a3.trans r) ▸ w.held x (e ▸ a1) ρ d p⟩
theorem ReachK.inv (q : X.Rec o P Hs au vr (ch.take (k0 * I.u)) = []) (r : I.ReachK o P Hs X au vr okF okA k0 R0 s kp) : I.InvK o X vr ch rt okF okA k0 s kp := by
  induction r with
  | init => exact ⟨nofun, fun y m _ ρ _ a b => by cases mem_singleton.1 m; exact absurd b (Nat.not_lt.2 a)⟩
  | @trip s fs qs ps s' kp kp' _ ok e sub ow v =>
    have up : ∀ {R ρ}, I.Has okF okA kp R ρ → I.Has okF okA kp' R ρ := fun ⟨y, m, g⟩ => ⟨y, sub m, g⟩
    simp only [Rdr.trip, J.on, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.guard_eq_some', Option.pure_def, Option.some.injEq, Bool.false_or, Bool.and_eq_true] at e
    obtain ⟨hs, a, _, _, _, ⟨c, _⟩, rfl⟩ := e
    refine ⟨forall_mem_append.2 ⟨fun h m ρ u p => ?_, fun h m ρ u p => up (v.held h m ρ u p)⟩, fun y m g ρ u a b p => (v.ok y m g ρ u a b p).imp fun _ => up⟩
    obtain ⟨q, mq, a⟩ := mapM_mem a h m
    simp only [ask, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at a
    obtain ⟨y, my, rs, b, _, _, rfl⟩ := a
    obtain ⟨R, t⟩ := chain_test c y (mem_of_getElem? my)
    rw [getElem?_zipIdx, Option.map_eq_some_iff] at my; obtain ⟨f, ef, rfl⟩ := my
    obtain ⟨a, ma, g⟩ := mapM_mem b ρ u; have g := (Option.filter_eq_some_iff.1 g).1; have ok := ok f (mem_of_getElem? ef)
    obtain ⟨R', t', m'⟩ := ow q mq a ma f ρ ef g p R t
    exact ⟨_, m', ok.1, ok.2 q mq a ma, t', rfl, g⟩
  | close r ok e v =>
    simp only [Rdr.close, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, all_eq_true] at e
    obtain ⟨⟨c, n⟩, rfl⟩ := e
    exact InvK.fold J (r.reach.inv' J q) ok rfl v c fun y m c l p => by simpa [need, p] using n y m c l
  | back _ m v => exact ⟨v.held, forall_mem_cons.2 ⟨v.ok _ (.tail _ m), fun z u => v.ok z (.tail _ (mem_filter.1 u).1)⟩⟩
  | drop _ a c v => exact ⟨fun h m => v.held h (c m), fun y m => v.ok y (cons_subset_cons _ a m)⟩
/-- With trips cut and padded at will (or all classes at once, the clear read): no alarm, and the pass ends -/
theorem Srv.loop {k R pick} {pad : Cache W κ → List (Nat × Rw W)} (S : I.Srv o X ch rt okF okA k R fs ans)
    (pk : ∀ s, I.plan s fs (fun _ _ => true) ≠ [] → pick s ≠ [] ∧ (pick s).Nodup ∧ pick s ⊆ I.plan s fs (fun _ _ => true) ∧ (pad s).Nodup ∧ ∀ p ∈ pad s, ∃ f, fs[p.1]? = some f ∧
      p.2 ∈ I.unit o X ch (k + p.1) ∧ (p.1, cut (k + p.1) p.2) ∉ pick s ∧ I.has s.held (f, k + p.1) (cut (k + p.1) p.2) = false) :
    ∀ n (s : Cache W κ), s.k = k → s.R = R → I.Inv o P Hs X au vr ch rt cut s → (I.plan s fs fun _ _ => true).length < n → ∃ s',
      I.loop o P Hs X au vr fs (fun q => (I.cls o X ch cut k q).map ans) pick (fun s => (pad s).map fun p => (p.1, cut (k + p.1) p.2, ans p.2)) n s = some s' ∧
      s'.k = k + fs.length ∧ ((∃ h, R = rt h) → s'.log = X.Rec o P Hs au vr (ch.take (s'.k * I.u))) := by
  intro n; induction n with
  | zero => nofun
  | succ n ih =>
    rintro s rfl rfl v l; rw [Rdr.loop]; split
    · next z =>
      have e : I.close o P Hs X au vr s fs = some (fs.foldl (I.adv o P Hs X au vr) s) := by
        refine ite_eq_left ?_
        simp only [S.chain, Bool.true_and, all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
        refine fun ⟨f, _⟩ m c l => (Bool.eq_false_or_eq_true _).symm.imp_right fun q => (Bool.eq_false_or_eq_true _).resolve_right fun h => ?_
        obtain ⟨j, a, rfl⟩ := mem_us.1 m; cases z ▸ (mem_plan (q := (j, c))).2 ⟨f, a, l, q, h⟩
      have v3 := v.close J (fun f m => (S.ok f m).1) e
      exact ⟨_, e, fold_k, fun r => (fold_R r fun f m => (S.ok f m).2.1).elim fun h r => (cut_self v3.lt).symm.trans ((v3.ok _ (.head _)).2 h r)⟩
    · next z =>
      obtain ⟨x, mx⟩ := exists_mem_of_ne_nil _ z
      obtain ⟨p1, p2, p3, p4, p5⟩ := pk s (ne_nil_of_mem (mem_plan.2 (let ⟨f, a, b, _, c⟩ := mem_plan.1 mx; ⟨f, a, b, rfl, c⟩)))
      have e := S.trip J v p2 (fun q m => let ⟨f, a, b, _, c⟩ := mem_plan.1 (p3 m); ⟨f, a, b, c⟩) p4 p5
      rw [e, Option.bind_some]
      refine ih _ rfl rfl (v.trip J (fun f m => ⟨(S.ok f m).1, forall_mem_map.2 fun q _ => forall_mem_map.2 fun ρ u => (S.ok f m).2.2 ρ (mem_unit.1 (mem_filter.1 u).1).1⟩) e) ?_
      obtain ⟨y, my⟩ := exists_mem_of_ne_nil _ p1
      refine Nat.lt_of_lt_of_le (subperm_of_subset (l₁ := y :: I.plan _ fs fun _ _ => true) (nodup_cons.2 ⟨fun m => ?_, nodup_dedup _⟩) (cons_subset.2 ⟨p3 my, fun q m => ?_⟩)).length_le (Nat.le_of_lt_succ l)
      all_goals obtain ⟨f, a, b, c, d⟩ := mem_plan.1 m; simp only [has, any_eq_false, mem_on J, mem_append, beq_iff_eq] at d
      · exact d _ ⟨.inl (mem_map_of_mem my), rfl, by simp [a]⟩ rfl
      · exact mem_plan.2 ⟨f, a, b, c, by simp only [has, any_eq_false, mem_on J, beq_iff_eq]; exact fun h x => d h ⟨.inr x.1, x.2⟩⟩
end Rdr
open List Ver LedgerRules.Safe LedgerRules.Safe.SeedWalletLaws Fam Rdr
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {X : Ver W} {Z : Bits W} {D : List (Call W)} {Hs : Hist} {F : Fam o P Hs} {Sg : W × W → Prop}
variable (o P) in
/-- the climb from two kept answers, their feed and the block roots rs -/
def clOf (f : Fd W) (a b : Ans W) (rs : List W) : Cl W := ⟨a.cell, b.cell, (a.wIn o).take 4, a.nw, a.nm, a.nl, a.p, ixOf o f.list, f.ln, f.hs, a.kb,
  f.q.take P.dI ++ LedgerRules.AppendTrees.path (Safe.nd o DomainTagNumber.nd) (zero o) P.dH rs (AppendTrees.idx (f.q.drop P.dI))⟩
variable {lv vs ZB M u ix ln bk fl lg} {au vr : W} (c : Cx o P D) (I : IXAll D F Sg lv vs ZB M u ix ln bk)
include c I
theorem kept_climb {kp n n' ρ ρ' h x y off} (a : (leaf o P X Z vr u).Has (fdC o · ⊆ D) (fun _ a => ansC o a ⊆ D) kp (rtOf o P lv n) ρ)
    (b : (leaf o P X Z vr u).Has (fdC o · ⊆ D) (fun _ a => ansC o a ⊆ D) kp (rtOf o P lv n') ρ') (e : ρ'.t = ρ.t ∧ ρ'.i = ρ.i) (g : h % u = 0) (l : ρ.t < h)
    (mx : x ∈ ρ.prs.map (·.1)) (my : y ∈ ρ'.prs.map (·.1)) : ∃ p ∈ kp, ∃ q ∈ kp, q.2.2.2.x = ρ'.x ∧
      showsX o P off u (clOf o P p.2.2.1 p.2.2.2 q.2.2.2 ((lv.take h).map (AppendTrees.root (Safe.nd o DomainTagNumber.nd) (zero o) P.dI))) (rtOf o P lv h) x y = some ρ.t := by
  obtain ⟨⟨k, R, f, a⟩, m, a1, a2, a3, a4, a5⟩ := a; obtain ⟨⟨k', R', f', b⟩, m', b1, b2, b3, b4, b5⟩ := b
  dsimp only at a1 a2 a3 a4 a5 b1 b2 b3 b4 b5
  obtain ⟨i, t, ln', lb, _, hs, ei, _⟩ := I.feed c a1 a3 a4; obtain ⟨_, t', _, _, _, hs', _⟩ := I.feed c b1 b3 b4
  obtain ⟨r1, _, z, z1, z2, _⟩ := I.body c t hs a2 a5; obtain ⟨r2, _, z', y1, y2, _⟩ := I.body c t' hs' b2 b5
  refine ⟨_, m, _, m', (congrArg Rw.x r2).symm, ?_⟩
  rw [e.1, e.2] at y1; rw [e.1, ← z1.uniq y1] at y2
  have rr : Cl.rt o b.cell = Cl.rt o a.cell := by simp only [Ans.wIn, Body.wtxIn, cons.injEq] at z2 y2; exact y2.2.2.2.2.1.trans z2.2.2.2.2.1.symm
  simp only [leaf, Ans.opn, Option.ite_none_right_eq_some, Bool.and_eq_true, Fd.test, beq_iff_eq] at a5 a3 a4
  have kb : a.kb < u := by
    obtain ⟨_, w, _⟩ := (Option.any_eq_true ..).1 a5.1.1; have := (unit_get (hs ▸ w)).1; rw [Nat.succ_mul] at t; have := I.u0; omega
  have et : ρ.t = k * u + a.kb := congrArg Rw.t r1
  have ih : i < h := by
    obtain ⟨d, rfl⟩ := Nat.dvd_of_mod_eq_zero g
    have := Nat.mul_le_mul_right u (show k + 1 ≤ d from Nat.lt_of_mul_lt_mul_left (a := u) (by rw [Nat.mul_comm u k]; omega)); rw [Nat.mul_comm d] at this; omega
  have lv' : i < lv.length := I.len ▸ lb
  have c2 : climbC o DomainTagNumber.nd (f.lx o) f.q ⊆ D := fun _ m => a1 (.tail _ (.tail _ (mem_append_left _ m)))
  have cl := a3.1.2.trans a4
  rw [← take_append_drop P.dI f.q] at c2 cl; rw [climb_app, climb_val] at cl
  simp only [climbC, calls_append, ndC, map_append, append_subset] at c2
  have md := c.nc.climb (by rw [climb_val]; exact c2.2) (append_subset.1 (I.ok.tree n)).2 (by simp [a3.1.1.1]) cl
  have tl : (f.q.take P.dI).length = P.dI := by simp [a3.1.1.1]
  have up := AppendTrees.climb_path (Safe.nd o DomainTagNumber.nd) (zero o) P.dH ((lv.take h).map (AppendTrees.root (Safe.nd o DomainTagNumber.nd) (zero o) P.dI)) i (by simp; omega) (Nat.lt_trans lv' I.room.1)
  rw [ei] at md; simp only [getD_eq_getElem?_getD, getElem?_map, getElem?_take_of_lt ln', getElem?_take_of_lt ih] at md up
  simp only [showsX, clOf, ei, drop_left' tl, ofBits_idx, AppendTrees.idx_path _ _ _ _ _ (Nat.lt_trans lv' I.room.1), climb_app]
  rw [ite_eq_left, t, et, Nat.succ_mul]; · congr 1; omega
  simp only [Bool.and_eq_true, Bool.or_eq_true, contains_iff_mem, beq_iff_eq]
  exact ⟨⟨⟨⟨.inr (by rw [r1] at mx; exact mx), .inr (by rw [r2] at my; exact my)⟩, .inr rr⟩, .inr a5.1.1⟩, .inr ⟨by simp [tl], by rw [← Fd.lx, md, climb_val, up]; rfl⟩⟩
/-- From the cache: a parent in the view passes the device's test on a climb made of two kept answers and block roots, under any later grid root -/
theorem cache_parent {β} {opn : β → SReq W → W → Bool} (LX : Safe.SeedWalletLaws.Law o P X) (L : Z.Law o X) (C : ∀ t, (F.at' t).C = X.C) (ls : Lists o X Z D (chOf ZB) u ix fl lg)
    {k0 R0 s kp k n h z} (q : X.Rec o P Hs au vr ((chOf ZB).take (k0 * u)) = [])
    (r : (leaf o P X Z vr u).ReachK o P Hs X au vr (fdC o · ⊆ D) (fun _ a => ansC o a ⊆ D) k0 R0 s kp) (m : (k, rtOf o P lv n) ∈ (s.k, s.R) :: s.old)
    (mz : z ∈ parents (cutTo (k * u) s.log)) (g : h % u = 0) (l : k * u ≤ h) : ∃ p ∈ kp, ∃ p' ∈ kp, ∃ x ∈ crs s.log, ∀ rq, ends P rq (z.t + X.Lam) = true →
      X.parent o P Hs ⟨opn, showsX o P X.off u⟩ au vr rq (rtOf o P lv h) z.nt.pk (X.fp o z.nt.pk z.hr) z.ch ⟨z.nt.psi, X.ht o z.text, z.nt.v, x.j, x.nt.rcm, x.nt.psi, p'.2.2.2.x,
        clOf o P p.2.2.1 p.2.2.2 p'.2.2.2 ((lv.take h).map (AppendTrees.root (Safe.nd o DomainTagNumber.nd) (zero o) P.dI))⟩ = true := by
  have J := leaf_index c I L C ls (vr := vr)
  have e := (true_any J q r.reach m rfl (Nat.le_refl _)).2; replace e : cutTo (k * u) s.log = X.Rec o P Hs au vr ((chOf ZB).take (k * u)) := e
  have K := (r.inv J q).ok _ m ⟨n, rfl⟩
  have src : ∀ {v ρ w}, v ∈ X.Rec o P Hs au vr ((chOf ZB).take (k * u)) → ρ ∈ X.rows o ((chOf ZB).take (k * u)) → v ∈ X.evs o P Hs au vr w ρ → X.oOk o vr ρ = true →
      ρ.t < h ∧ ∃ n, (leaf o P X Z vr u).Has (fdC o · ⊆ D) (fun _ a => ansC o a ⊆ D) kp (rtOf o P lv n) ρ := fun {v ρ _} a b d p => by
    rw [rows_take] at b; obtain ⟨b, t⟩ := mem_filter.1 b; have t := of_decide_eq_true t
    refine ⟨by omega, K ρ b (Nat.le_of_not_lt fun n => ?_) t p⟩
    have : v ∈ cutTo (k0 * u) (X.Rec o P Hs au vr (chOf ZB)) := mem_filter.2 ⟨(Rec_prefix _).1.subset a, decide_eq_true (evs_t d ▸ n)⟩
    rw [(Rec_prefix _).2, q] at this; cases this
  rw [e] at mz
  obtain ⟨nt, sp⟩ := parent_sp mz; have ou := mem_outs.1 (mem_filter.1 mz).1
  obtain ⟨ρ', m2, w2, s2, e2⟩ := (run_src sp).resolve_left nofun; obtain ⟨ρ, m1, w1, _, e1⟩ := (run_src ou).resolve_left nofun
  obtain ⟨o2, x, mx, t2, i2, rfl⟩ := sp_evs.1 e2; obtain ⟨x1, x2⟩ := mem_filter.1 mx
  obtain ⟨o1, rd⟩ : X.oOk o vr ρ = true ∧ z ∈ X.reads o vr w1 ρ := by simpa [Ver.evs, Ver.own, own1] using e1
  obtain ⟨kk, _, rd⟩ := mem_flatMap.1 (mem_eraseDups.1 rd); obtain ⟨y, r2, ez⟩ := mem_map.1 rd; obtain ⟨gg, mg, eg⟩ := mem_filterMap.1 r2
  have zc : z.nt.cm o ∈ ρ.prs.map (·.1) := mem_map.2 ⟨gg, mg, by rw [← ez, ← (opn_some LX eg).2.1]⟩
  have zt : ρ.t = z.t ∧ ρ.i = z.i := ⟨congrArg Out.t ez, congrArg Out.i ez⟩
  obtain ⟨lt, _, h1⟩ := src ou m1 e1 o1; obtain ⟨_, _, h2⟩ := src sp m2 e2 o2
  obtain ⟨p, u1, p', u2, ex, sh⟩ := kept_climb (off := X.off) c I h1 h2 ⟨t2.trans zt.1.symm, i2.trans zt.2.symm⟩ g lt zc
    (contains_iff_mem.1 (Bool.and_eq_true_iff.1 x2).2)
  refine ⟨p, u1, p', u2, x, Ver.mem_crs.2 (mem_filter.1 (show _ ∈ cutTo (k * u) s.log from e ▸ s2 (mem_append_left _ (Ver.mem_crs.1 x1)))).1, fun rq w => ?_⟩
  simp only [parent, ← (out_sound LX ou).1, ex]; erw [sh]; simp [zt.1, w]
omit c I
variable (o) in
/-- tags as 64-bit numbers: 40 bits above 24 -/
def bitsN (un : W → Nat) : Bits W := ⟨fun k x => o.num (un x % 2 ^ 64 / 2 ^ (64 - k) * 2 ^ (64 - k) : Nat), fun x => o.num (un x % 2 ^ 24 : Nat)⟩
variable (o X) in
def numV : Ver W := { X with join := fun a b => o.num (X.un a % 2 ^ 40 * 2 ^ 24 + X.un b % 2 ^ 24 : Nat), top := fun x => o.num (X.un x % 2 ^ 64 / 2 ^ 48 : Nat) }
theorem bits_law (L : Safe.SeedWalletLaws.Law o P X) : Safe.SeedWalletLaws.Law o P (numV o X) ∧ (bitsN o X.un).Law o (numV o X) := by
  refine ⟨⟨L.1, L.2, L.3, L.4, L.5, L.6⟩, fun k l a b => ?_, fun k l n => ?_⟩ <;> simp only [bitsN, numV]
  · rw [L.un _ (by omega), L.un _ (by omega), show 64 - k = 24 + (40 - k) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    congr 4; omega
  · have := Nat.div_mul_le_self (X.un n % 2 ^ 64) (2 ^ (64 - k))
    rw [L.un _ (by omega), Nat.mod_eq_of_lt (by omega), show 48 = 64 - k + (48 - (64 - k)) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
theorem bits_words {o : Ops W4} (e : o.num = numW) (X : Ver W4) (l : ∀ ek m, X.ok ek = true → (X.enc ek m).1.length = X.len) (f : X.flag X.par = true) (K : PS W4) :
    (bitsN o W4.toNat).Law o (numV o { X with xor := W4.xr, un := W4.toNat, off := fun _ => false }) := (bits_law (law_words e X l f K)).2
end LedgerRules.ChainCircuits.SeedWallet
#print axioms LedgerRules.ChainCircuits.SeedWallet.Rdr.Srv.loop
#print axioms LedgerRules.ChainCircuits.SeedWallet.cache_parent
#print axioms LedgerRules.ChainCircuits.SeedWallet.bits_words
