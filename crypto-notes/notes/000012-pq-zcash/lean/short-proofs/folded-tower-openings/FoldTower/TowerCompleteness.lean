import FoldTower.TowerKnowledge
open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldTowerTests
open PolyMultLevels
variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype F]

namespace Code
variable (c : Code B F) {τ : ℕ} {ε e : ℝ≥0}
lemma run_honest {h : ℕ} (π : Inner F c.Row τ h) : ∀ (z : c.Pts τ h) v f, c.Honest π z f → c.Has z v f →
    (π.run ε (fun p => (z p).1) v).Complete fun o => o.ok ∧ o.w (foldAll c.lag o.y f) = o.cl ∧
      ∀ p, c.ext (z p).2 (foldAll c.lag o.y f) = o.vals p := by
  induction π with
  | done ok w cl => exact fun z v f h hv => ⟨h.1, h.2, hv⟩
  | send _ _ ih => exact fun z v f ⟨m, h⟩ hv => ⟨m, ih m z v f h hv⟩
  | coin _ _ _ ih => exact fun z v f h hv m => ih m z v f (h m) hv
  | fold e s next ih =>
    intro z v f h hv y
    refine (Proto.complete_bind _ _).2 ((ih y (c.rest z) (c.move z v s y) _ (h.2 y) fun p => ?_).mono
      fun o ho => by simp only [Proto.Complete, foldAll_cons]; exact ho)
    rw [move, ← hv p, val_succ, val_fold, val_fold, h.1 p]; ring

lemma honest_times {L h : ℕ} (π : Inner F c.Row τ h) : ∀ z f, c.Honest π z f → c.Honest (π.times L) z f := by
  induction π with
  | done ok w cl => exact fun _ _ => id
  | send _ _ ih => exact fun z f ⟨m, h⟩ => ⟨m, ih m z f h⟩
  | coin _ _ _ ih => exact fun z f h m => ih m z f (h m)
  | fold e s next ih => exact fun z f h => ⟨h.1, fun y => ih y _ _ (h.2 y)⟩

lemma round_honest {h : ℕ} {K : Dual F (Tab h c.Row) → F → Inner F c.Row τ h}
    (hK : ∀ w z f, c.Honest (K w (w f)) z f) (w : Dual F (Tab (h + 1) c.Row)) (z : c.Pts τ (h + 1)) (f) :
    c.Honest (Inner.round c.lag e (fun p => c.val (c.rest z p) (slope c.lag f)) w (w f) K) z f := by
  obtain ⟨m, hm⟩ := Inner.true_round (lag := c.lag) w f
  refine ⟨m, fun _ => rfl, fun y => ?_⟩
  dsimp only
  rw [← hm]; exact hK _ _ _

lemma rounds_honest {n : ℕ} : ∀ (h : ℕ) (w : Dual F (Tab h c.Row)) (z : c.Pts τ h) f,
    c.Honest (Inner.rounds c.lag e n h w (w f)) z f
  | 0, w, _, f => ⟨trivial, congrArg w (funext fun b => congrArg f (Subsingleton.elim _ _))⟩
  | h + 1, w, z, f => ⟨_, c.round_honest (rounds_honest h) w z f⟩
end Code

lemma rounds_complete {V : Type} [AddCommGroup V] [Module F V] {τ n : ℕ} {lag : Bool} {e ε : ℝ≥0} :
    ∀ (h : ℕ) (w : Dual F (Tab h V)) (f : Tab h V) z v,
      ((Inner.rounds (τ := τ) lag e n h w (w f)).run ε z v).Complete fun o => o.w (foldAll lag o.y f) = o.cl
  | 0, w, f, _, _ => congrArg w (funext fun b => congrArg f (Subsingleton.elim _ _))
  | h + 1, w, f, z, v => by
    obtain ⟨m, hm⟩ := Inner.true_round (lag := lag) w f
    refine ⟨0, m, fun y => (Proto.complete_bind _ _).2 ?_⟩
    dsimp only
    rw [← hm]
    exact (rounds_complete h _ _ _ _).mono fun o ho => by
      simpa only [Proto.Complete, foldAll_cons] using ho

namespace Level
variable {lv : Level B F}
theorem level_complete {St : Type} {π : lv.Commit → St → Inner F lv.Row lv.τ (lv.r + 1)}
    {next : lv.Hand → Proto (Outcome Unit lv.Row)} {f : lv.Table} (hf : lv.InFormat lv.W f) (st : St)
    (hπ : ∀ cm : lv.Commit, (∀ x, cm.U x = lv.col f x) → lv.Has (lv.z cm.ξ) cm.v f →
      (cm.s = fun p => lv.val (lv.rest (lv.z cm.ξ) p) (slope lv.lag f)) → lv.Honest (π cm st) (lv.z cm.ξ) f)
    (hN : ∀ p g, p.Perfect g → (next p).Complete Outcome.accept) :
    (lv.proto π next).Complete fun o => o.st.2 = st ∧ o.accept := by
  refine ⟨fun x => ⟨lv.col f x, lv.col_mem hf x⟩, fun ξ => ⟨(fun p => lv.val (lv.z ξ p) f,
    fun p => lv.val (lv.rest (lv.z ξ) p) (slope lv.lag f), st), (Proto.complete_bind _ _).2 ?_⟩⟩
  refine (lv.run_honest _ (lv.z ξ) _ f (hπ ⟨_, ξ, _, _⟩ (fun _ => rfl) (fun _ => rfl) rfl)
    fun _ => rfl).mono fun o ho => (Proto.complete_bind _ _).2
      ((hN _ _ ⟨ho.2.1, ho.2.2, fun x => lv.ev_foldAll _ _ x⟩).mono fun o' ho' => ⟨rfl, ho.1, ho'⟩)

lemma merged_true {T : Type} [AddCommGroup T] [Module F T] {lay : lv.Row → T}
    {wt : lv.Side → Dual F T} (hE : Extends lay wt) {p : lv.Hand} {g : lv.Row} (hg : p.Perfect g)
    {e : ℕ} {ζ u : F} (hu : Fin e → (lv.poly g).eval ζ = u) (q : lv.Q) (cf : lv.Eqs e → F) (n : ℕ) :
    p.cl + ∑ i, cf i * p.rhs u q i = wt (n, fun g => p.w g + ∑ i, cf i * p.lhs ζ q g i) (lay g) := by
  obtain ⟨w, hw⟩ := merged_linear p ζ q cf
  rw [hw, hE, ← congrFun hw g, hg.1]
  congr 1
  refine sum_congr rfl fun i _ => congrArg _ ?_
  rcases i with i | i | i
  exacts [(hg.2.2 _).symm, (hg.2.1 i).symm, (hu i).symm]
end Level

lemma clear_complete {lv : Level B F} (M : Merger F (lv.Eqs 0)) (lag : Bool) {N : ℕ} {lay : lv.Row → Tab N F}
    {wt : lv.Side → Dual F (Tab N F)} (h : Extends lay wt) {p : lv.Hand} {g : lv.Row} (hg : p.Perfect g) :
    ((p.points 1 M 0 0 fun w cl => Inner.rounds (τ := 0) lag (2 / Fintype.card F) w.1 N (wt w) cl).run 0
      ![] ![]).Complete fun o => o.w (foldAll lag o.y (lay g)) = o.cl := by
  intro c
  dsimp only
  rw [Level.merged_true h hg (ζ := 0) (u := 0) Fin.elim0 _ _ (lv.note p.note p.y p.zc 0 c.1 0 (M.cf c.2))]
  exact rounds_complete _ _ _ _ _

lemma test_honest {lv lv' : Level B F} (M : Merger F (lv.Eqs (if 1 < lv'.L then 1 else 0)))
    {lay : lv.Row → lv'.Table} {wt : lv.Side → Dual F lv'.Table} (hE : Extends lay wt) {p : lv.Hand}
    {g : lv.Row} (hg : p.Perfect g) (cm : lv'.Commit)
    (hs : cm.s = fun p => lv'.val (lv'.rest (lv'.z cm.ξ) p) (slope lv'.lag (lay g))) :
    lv'.Honest (lv.extra lv'.L fun ζ u => p.points lv'.L M ζ u fun w cl =>
      Inner.round lv'.lag (lv'.L * (2 / Fintype.card F)) cm.s (wt w) cl
        (Inner.rounds lv'.lag (lv'.L * (2 / Fintype.card F)) w.1 lv'.r)) (lv'.z cm.ξ) (lay g) := by
  have key : ∀ ζ u, (Fin (if 1 < lv'.L then 1 else 0) → (lv.poly g).eval ζ = u) →
      lv'.Honest (p.points lv'.L M ζ u fun w cl =>
        Inner.round lv'.lag (lv'.L * (2 / Fintype.card F)) cm.s (wt w) cl
          (Inner.rounds lv'.lag (lv'.L * (2 / Fintype.card F)) w.1 lv'.r)) (lv'.z cm.ξ) (lay g) := by
    intro ζ u hu c
    dsimp only
    rw [Level.merged_true hE hg hu _ _ (lv.note p.note p.y p.zc ζ c.1 _ (M.cf c.2)), hs]
    exact lv'.round_honest (lv'.rounds_honest _) _ _ _
  unfold Level.extra
  split
  · exact fun ζ => ⟨_, key ζ _ fun _ => rfl⟩
  · next h => exact key 0 0 fun i => absurd i.2 (by simp [h])

theorem Tower.after_complete {lv : Level B F} (T : Tower lv) : T.Fits →
    ∀ p g, p.Perfect g → (T.after p).Complete Outcome.accept := by
  induction T with
  | other next => exact id
  | clear M lag N lay wt => exact fun h p g hg => ⟨g, (Proto.complete_bind _ _).2 (clear_complete M lag h hg)⟩
  | @step lv lv' M lay wt rest ih =>
    intro ⟨hW, hE, hR⟩ p g hg
    exact (Proto.complete_bind _ _).2 ((Level.level_complete (hW g) ()
      (fun cm _ _ hs => test_honest M hE hg cm hs) (ih hR)).mono fun o ho => ho.2)
end FoldTowerTests
