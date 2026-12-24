import WalletProgram.MoveStages
/-! Worlds inside a move; the stages of a pass; induction move by move. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {U : Univ P} {E : Env N} {w v z : World P}
attribute [local irreducible] close feed emit answer
variable (U E) in
/-- v lies inside the move that ends in z -/
structure Mid (z v : World P) : Prop where (src : ∃ w, Play U E w ∧ Prims U E w v) (who : Who E v) (le : Le v z) (fin : Fin U E z)
theorem Play.who (p : Play U E w) : Who E w := by
  induction p with
  | nil => nofun
  | cons _ t h i => obtain ⟨u, x, rfl⟩ := Option.map_eq_some_iff.1 t; rw [ring_def]; exact (prims_move ⟨h.co, h.blk⟩ i (Option.filter_eq_some_iff.1 x).1).2
/-- what Play.ind proves holds inside moves -/
theorem Mid.ind {I : World P → Prop} (f : E.wf = true) (n : I {}) (s : ∀ w v z, I w → WInv U E w → Prim U E w v → Le v z → Fin U E z → I v) (m : Mid U E z v) : I v ∧ WInv U E v := by
  obtain ⟨⟨w, p, a⟩, -, l, g⟩ := m; induction a with
  | refl => exact ⟨p.ind f n s, p.winv f⟩
  | snoc _ q j => have j := j (q.le.trans l); exact ⟨s _ _ z j.1 j.2 q l g, q.winv (g.ins.le l) j.2⟩
theorem Mid.go (m : Mid U E z w) (g : Go U E w v) (l : Le v z) : Mid U E z v := let ⟨u, p, a⟩ := m.src; ⟨⟨u, p, a.trans g.1⟩, g.2.2 m.who, l, m.fin⟩
theorem Mid.cx (f : E.wf = true) (q : U.Uq) (wt : ∀ {a b}, U.ch a → U.ch b → (weight a ≤ weight b ↔ a.length ≤ b.length)) (m : Mid U E z v) : Cx U v.chains v.best := by
  obtain ⟨⟨a, b⟩, i⟩ := m.ind (I := fun w => CI w ∧ ∀ e ∈ w.chains, weight e ≤ weight w.best) f ⟨.nil, by simp⟩ fun w v _ i j p _ _ => ⟨p.ci q j.ch i.1, by
    cases p with
    | soft a => exact a.same.1 ▸ a.same.2.1 ▸ i.2 | feed => rw [(feed_fm ..).same.2.1, (feed_fm ..).same.2.2.1]; exact i.2 | answer => rw [answer_eq.1.2.1, answer_eq.1.2.2.1]; exact i.2
    | @boot _ j _ _ _ _ _ _ _ _ co h => obtain ⟨g, o, k, os, l, e⟩ := boot_inv h; have := (close_fm (E := E) (h := g) (co := co) (old := o) (tok := k) (os := os) (put_at (E := E) (h := g) l).1 rfl).same; rw [← e] at this; rw [this.2.1, this.2.2.1]; exact i.2
    | mine => rw [mine_e.1.2.1, mine_e.1.2.2.1]; intro e m; rcases mem_append.1 m with m | m; have := i.2 e m; split <;> omega; cases mem_singleton.1 m; split <;> omega⟩
  exact ⟨i.ch, q, a.sfx, a.best, a.deep, fun e u => (wt (i.ch e u) (i.ch _ a.best)).1 (b e u)⟩
/-- INDUCTION move by move; I does not read the alarm -/
theorem Play.mv {I : World P → Prop} (n : I {}) (al : ∀ w a, I w → I { w with alarm := a }) (s : ∀ w m v z, Play U E w → I w → U.word m.co → move E w m = some v → Mid U E z w → Mid U E z v → (∃ a, z = { v with alarm := a }) → I v) (p : Play U E w) : I w := by
  induction p with
  | nil => exact n
  | @cons w m v p t h i =>
    have pv := p.cons t h; obtain ⟨u, x, rfl⟩ := Option.map_eq_some_iff.1 t; obtain ⟨x, bo⟩ := Option.filter_eq_some_iff.1 x; obtain ⟨a, b⟩ := prims_move ⟨h.co, h.blk⟩ p.who x
    have g : Fin U E _ := ⟨pv, ⟨h.gen, h.rq, h.act, h.st⟩, by rw [ring_def]; exact all_eq_true.1 bo⟩; rw [ring_def] at g ⊢
    have l (a) : Le u { u with alarm := a } := ⟨Nat.le_refl _, prefix_rfl, fun _ => id, prefix_rfl, fun _ r h => ⟨r, h, .refl r⟩⟩
    exact al _ _ (s w m u _ p i h.co x ⟨⟨w, p, .refl⟩, p.who, a.le.trans (l _), g⟩ ⟨⟨w, p, a⟩, b, l _, g⟩ ⟨_, rfl⟩)
variable (E) (i : Nat) (h : Host P) (slow : Bool) (co : N.I)
def pBeg (w : World P) : World P := (if w.now ≤ h.beat + 7 then w else w.at i fun h => { h.arms fun a => { a with t0 := w.best.length, owe := a.owe.filter fun _ => w.now ≤ h.beat + N.gap } with passes := 0 }).at i ({ · with gets := [] })
def pNet (w : World P) (y : List N.Hdr × List N.Pf × P.Msg) := if heardOk w y.1 y.2.1 then feed E i co w (netIn y) else w
def pBack (w : World P) (k : Nat) : World P := let w := answer E w k co false; { w with recs := w.recs.modify k ({ · with back := true }) }
def pRep (w : World P) (x : Rec P × Nat) : World P := if x.1.h != i || x.1.lie || x.1.back || !h.on.contains x.1.m || x.1.who.isNone then w else
  if slow && x.1.pay.isSome then w.at i (·.arms fun a => if a.id == x.1.id then { a with t0 := w.best.length } else a) else feed E i co (pBack E co w x.2) (.rep x.1.m x.1.q ((answer E w x.2 co false).recs[x.2]?.bind (·.ans.join)))
def pOld (w : World P) : World P := if w.hosts[i]?.any (fun h => Host.fresh w { h with ok := none } w.best && h.shown.any (·.2.1 == w.now)) then w else feed E i co w .stale
def pEnd (w : World P) : World P := w.at i fun h => if w.now < h.beat + 7 then h else { h with passes := h.passes + 1, beat := w.now }
variable {E i h slow co}
theorem pBeg_best : (pBeg i h w).best = w.best := by unfold pBeg; split <;> rfl
theorem pass_eq : pass E w i h slow co = let w2 := h.gets.foldl (fun v g => pNet E i co v (P.serve w.best g)) (pNet E i co (pBeg i h w) ((P.news w.best).1, [], (P.news w.best).2))
    pEnd i (feed E i co (feed E i co (pOld E i co (feed E i co (w2.recs.zipIdx.foldl (pRep E i h slow co) w2) .look)) .look) .tick) := by
  have e (v : World P) : (([.look, .tick].foldl (feed E i co) v).at i fun h => if v.now < h.beat + 7 then h else { h with passes := h.passes + 1, beat := v.now }) = pEnd i (feed E i co (feed E i co v .look) .tick) := by
    unfold pEnd; rw [(feed_fm ..).same.1, (feed_fm ..).same.1]; rfl
  dsimp only; rw [← e, ← foldl_map (f := P.serve w.best), ← pBeg_best (i := i) (h := h)]; rfl
theorem go_net {u y} (g : Go U E u v) (c : U.word co := by assumption) : Go U E u (pNet E i co v y) := by unfold pNet; split; exact g.feed fun _ _ => ‹_›; exact g
theorem go_back {u k} (c : U.word co) (g : Go U E u v) : Go U E u (pBack E co v k) := (g.answer (k := k) (no := false) c).soft _ (Fr.st (.of (d := map_modify' (by exact fun _ => rfl) ..))) (r := map_modify' (by exact fun _ => rfl) ..) (b := fun x u y => by
  obtain ⟨j, u⟩ := mem_iff_getElem?.1 u; simp only [pBack, getElem?_modify] at u; obtain ⟨s, u', rfl⟩ := Option.map_eq_some_iff.1 u; split at y; cases y; rw [if_neg ‹_›]; exact mem_of_getElem? u')
theorem go_rep {u x} (c : U.word co) (a : Who E u) (m : u.recs[x.2]? = some x.1) (g : Go U E u v) : Go U E u (pRep E i h slow co v x) := by
  obtain ⟨r, k⟩ := x; unfold pRep; dsimp only at m ⊢; split; exact g; split; exact g.at fun _ => arms_e fun _ => by split <;> rfl
  rename_i z _; simp only [Bool.or_eq_true, not_or, bne_iff_ne, Decidable.not_not, Bool.not_eq_true] at z; have g' := g.answer (k := k) (no := false) c
  refine (go_back c g).feed fun t u => .inl ?_
  obtain ⟨s, s1, s2⟩ := g'.1.le.recs k r m; obtain ⟨t0, t1, t2⟩ := (a r (mem_of_getElem? m)).2 z.1.1.1.2 z.1.1.2; obtain ⟨t', t3, t4⟩ := who_og (E := E) g'.2.1 u
  cases (z.1.1.1.1 ▸ t1 : _ = _).symm.trans t3; have sw : s.who = r.who := congrArg (·.who) s2.1
  have : s.ans ≠ none := by
    rcases (answer_eq (E := E) (w := v) (k := k) (co := co) (no := false)).2.2.2 with ⟨b, d⟩ | ⟨_, _, _, _, _, y, _, b⟩ <;> rw [b] at s1; exact d s s1 (by rw [sw]; intro x; simp [x] at z)
    rw [getElem?_set_self (List.getElem?_eq_some_iff.1 y).1] at s1; cases s1; nofun
  exact ⟨{ s with back := true }, mem_iff_getElem?.2 ⟨k, by simp [pBack, s1]⟩, congrArg (·.q) s2.1, by cases y : s.ans <;> simp_all, sw.trans (t4 ▸ t2)⟩
theorem go_old {u} (g : Go U E u v) (c : U.word co := by assumption) : Go U E u (pOld E i co v) := by unfold pOld; split; exact g; exact g.feed
theorem le_rep {x} (c : U.word co) : Le v (pRep E i h slow co v x) ∧ (pRep E i h slow co v x = feed E i co (pBack E co v x.2) (.rep x.1.m x.1.q ((answer E v x.2 co false).recs[x.2]?.bind (·.ans.join))) → Le (pBack E co v x.2) (pRep E i h slow co v x)) := by
  refine ⟨?_, fun e => e ▸ (feed_fm ..).le⟩; unfold pRep; split; exact .refl _; split; exact ((Fm.refl (E := E) (i := i) v).at).le; exact (go_back c .refl).1.le.trans (feed_fm ..).le
theorem fold_mid {α} {f : World P → α → World P} {Q : List α → World P → Prop} {u} (m : Mid U E z u) (le : ∀ v a, Le v (f v a)) : ∀ {l : List α} {w}, (∀ v, ∀ a ∈ l, Go U E u v → Go U E u (f v a)) →
    (∀ v r, ∀ a ∈ l, Mid U E z v → Mid U E z (f v a) → Q (a :: r) v → Q r (f v a)) → Go U E u w → Le (l.foldl f w) z → Le w z ∧ (Q l w → Q [] (l.foldl f w))
  | [], _, _, _, _, b => ⟨b, id⟩
  | a :: l, w, g, s, x, b => have y := g w a mem_cons_self x; have ⟨c, d⟩ := fold_mid m le (fun v a u => g v a (mem_cons_of_mem _ u)) (fun v r a u => s v r a (mem_cons_of_mem _ u)) y b
    ⟨(le w a).trans c, fun q => d (s w l a mem_cons_self (m.go x ((le w a).trans c)) (m.go y c) q)⟩
/-- The pass, stage by stage -/
theorem pass_rule {Q1 : List P.Get → World P → Prop} {Q2 : List (Rec P × Nat) → World P → Prop} {Q0 Q3 Q4 Q5 Q6 Q7 : World P → Prop} (c : U.word co) (m : Mid U E z w) (l : Le (pass E w i h slow co) z)
    (s0 : Q0 (pBeg i h w)) (s1 : ∀ v, let y := pNet E i co v ((P.news w.best).1, [], (P.news w.best).2); Mid U E z v → Mid U E z y → Q0 v → Q1 h.gets y)
    (s2 : ∀ v r g, let y := pNet E i co v (P.serve w.best g); Mid U E z v → Mid U E z y → Q1 (g :: r) v → Q1 r y) (s3 : ∀ v, Mid U E z v → Q1 [] v → Q2 v.recs.zipIdx v)
    (s4 : ∀ v r x, let y := pRep E i h slow co v x; Mid U E z v → Mid U E z y → Q2 (x :: r) v → Q2 r y)
    (s5 : ∀ v, Mid U E z v → Mid U E z (feed E i co v .look) → Q2 [] v → Q3 (feed E i co v .look)) (s6 : ∀ v, Mid U E z v → Mid U E z (pOld E i co v) → Q3 v → Q4 (pOld E i co v))
    (s7 : ∀ v, Mid U E z v → Mid U E z (feed E i co v .look) → Q4 v → Q5 (feed E i co v .look)) (s8 : ∀ v, Mid U E z v → Mid U E z (feed E i co v .tick) → Q5 v → Q6 (feed E i co v .tick))
    (s9 : ∀ v, Mid U E z v → Q6 v → Q7 (pEnd i v)) : Q7 (pass E w i h slow co) := by
  rw [pass_eq] at l ⊢; dsimp only at l ⊢
  have g0 : Go U E w (pBeg i h w) := by unfold pBeg; refine Go.at ?_ fun _ => rfl; split; exact .refl; exact Go.refl.at fun x => arms_e (h := x) fun _ => rfl
  have f1 := fold_mid (Q := Q1) (l := h.gets) m (fun v g => (go_net (U := U) (E := E) (i := i) (co := co) (y := P.serve w.best g) .refl).1.le) (fun _ _ _ g => go_net g) (fun v r g _ => s2 v r g) (go_net (i := i) (co := co) (y := ((P.news w.best).1, [], (P.news w.best).2)) g0)
  have g2 := go_fold (l := h.gets) (f := fun v g => pNet E i co v (P.serve w.best g)) (fun _ _ _ g => go_net g) (go_net (i := i) (co := co) (y := ((P.news w.best).1, [], (P.news w.best).2)) g0)
  generalize foldl (fun v g => pNet E i co v (P.serve w.best g)) _ _ = w2 at *
  have r2 (v) (x) (u : x ∈ w2.recs.zipIdx) : Go U E w2 v → Go U E w2 (pRep E i h slow co v x) := go_rep c (g2.2.2 m.who) (mem_zipIdx_iff_getElem?.1 u)
  have g3 := go_fold r2 .refl; have f2 (a) := fold_mid (Q := Q2) (z := z) a (fun _ _ => (le_rep c).1) r2 (fun v r x _ => s4 v r x) .refl
  generalize foldl (pRep E i h slow co) _ _ = w3 at *
  have l7 := ((Fm.refl (E := E) (i := i) _).at (by intro; split <;> rfl)).le.trans l; have l6 := (feed_fm ..).le.trans l7; have l5 := (feed_fm ..).le.trans l6
  have l4 := (go_old (U := U) .refl).1.le.trans l5; have l3 := (feed_fm ..).le.trans l4; have m2 := m.go g2 (g3.1.le.trans l3); have m3 := m2.go g3 l3
  have m4 := m3.go Go.refl.feed l4; have m5 := m4.go (go_old .refl) l5; have m6 := m5.go Go.refl.feed l6; have m7 := m6.go Go.refl.feed l7
  have ⟨l1, q1⟩ := f1 m2.le; have m1 := m.go (go_net g0) l1
  exact s9 _ m7 (s8 _ m6 m7 (s7 _ m5 m6 (s6 _ m4 m5 (s5 _ m3 m4 ((f2 m2 l3).2 (s3 _ m2 (q1 (s1 _ (m.go g0 ((go_net (U := U) .refl).1.le.trans l1)) m1 s0))))))))
end LedgerRules.HushGames
