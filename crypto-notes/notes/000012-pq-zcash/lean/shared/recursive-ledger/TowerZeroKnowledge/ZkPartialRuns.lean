import TowerZeroKnowledge.ProductTreeListPhase
/-! Provers whose coins come exactly after empty messages; partial runs of a table that need not be honest. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV
open MkT (O2 d1 prw PR slp pinm D2 colT TTests T4' m8 fold_col)
variable {K Msg Cell S A B α β γ : Type}
inductive Alt : Bool → PT A Cell α → Prop
  | ret {a} : Alt false (.ret a)
  | abort {b} : Alt b .abort
  | send {m k} : Alt m.isEmpty k → Alt false (.send m k)
  | coin {k} : (∀ y, Alt false (k y)) → Alt true (.coin k)
theorem Alt.bind {b} {p : PT A Cell α} {f : α → PT A Cell β} (s : Alt b p) (t : ∀ a, Alt false (f a)) : Alt b (p.bind f) := by
  induction s with
  | ret => exact t _
  | abort => exact .abort
  | send _ ih => exact .send ih
  | coin _ ih => exact .coin ih
theorem Alt.map {b} {g : A → B} {p : PT A Cell α} (s : Alt b p) : Alt b (p.map g) := by
  induction s with
  | ret => exact .ret
  | abort => exact .abort
  | send _ ih => exact .send (by rwa [List.isEmpty_map])
  | coin _ ih => exact .coin ih
theorem Alt.join {b} {enc : List K → Msg} {p : PT K Cell α} (s : Alt b p) : ∀ V : IP Msg Cell β, Alt b (join enc p V) := by
  induction s with
  | ret => intro V; cases V <;> first | exact .ret | exact .abort
  | abort => intro V; cases V <;> exact .abort
  | send _ ih => intro V; cases V <;> first | exact .abort | exact .send (ih _)
  | coin _ ih => intro V; cases V <;> first | exact .abort | exact .coin fun y => ih y _
theorem Alt.chal {C} {π : Cell → Option C} {k : C → PT A Cell α} (a : ∀ c, Alt false (k c)) : Alt false (chal π k) := .send (.coin fun y => by cases π y; exacts [.abort, a _])
theorem Alt.ne {m} {k : PT A Cell α} (n : m ≠ []) (a : Alt false k) : Alt false (.send m k) := .send (by rwa [List.isEmpty_eq_false_iff.mpr n])
theorem join_fst {enc : List K → Msg} (St) (p : PT K Cell α) : ∀ (V : IP Msg Cell β) h o, play St (join enc p V) h = some o → play St p h = some (o.1, o.2.1) := by
  induction p with
  | ret a => intro V h o e; cases V <;> cases e; rfl
  | abort => intro V h o e; cases V <;> cases e
  | send m k ih => intro V h o e; cases V <;> first | exact ih _ _ _ e | cases e
  | coin k ih => intro V h o e; cases V <;> first | exact ih _ _ _ _ e | cases e
theorem join_alt {enc : List K → Msg} (St) (V : IP Msg Cell β) : ∀ b (p : PT K Cell α) (q : PT K Cell γ) h o a, Alt b p → Alt b q → play St (join enc p V) h = some o → play St q h = some (o.1, a) →
    play St (join enc q V) h = some (o.1, a, o.2.2) := by
  induction V with
  | rej => intro _ p _ _ _ _ _ _ e; cases p <;> cases e
  | ret v =>
    intro b p q h o a s t e c; cases p <;> cases e; cases s
    cases t with
    | ret => cases c; rfl
    | abort => cases c
    | @send m k _ => have := (play_pre _ k (h ++ [m]) _ c).length_le; simp at this
  | send n k ih =>
    intro b p q h o a s t e c
    obtain _ | _ | ⟨m, p⟩ | _ := p <;> try (cases e; done)
    obtain ⟨x, y⟩ := play_pre _ _ _ _ (show play St (join enc p (k (enc m))) (h ++ [m]) = some o from e)
    cases s; cases t with
    | ret => have := congrArg (·.1.length) (Option.some.inj c); simp [← y] at this
    | abort => cases c
    | @send m' q t =>
      obtain ⟨x', y'⟩ := play_pre _ _ _ _ (show play St q (h ++ [m']) = _ from c)
      obtain rfl : m = m' := by have := y.trans y'.symm; simp at this; exact this.1
      exact ih _ _ _ _ _ _ _ ‹_› t e c
  | coin n k ih =>
    intro b p q h o a s t e c
    obtain _ | _ | _ | p := p <;> try (cases e; done)
    cases s with | coin s => cases t with
      | abort => cases c
      | coin t => exact ih _ _ _ _ _ _ _ (s _) (t _) e c
variable [Field K] [Fintype K] [CharP K 2] [Fintype Cell] {s : Src K Cell}
theorem rT_alt {π : Cell → Option K} {D w ix k N T u} : Alt false (rT π D (w + 1) ix k N T u) := by
  suffices ∀ m rs, Alt false (rq π _ m rs) from this N []
  intro m; induction m with
  | zero => exact fun _ => .ret
  | succ m ih => exact fun _ => .ne (by simp [pdw]) (.chal fun _ => ih _)
theorem qtree_alt {kt kp F} : ∀ k c, Alt false (qtree s kt kp F k c)
  | 0, _ => .ret
  | k + 1, _ => rT_alt.bind fun _ => .ne (by simp [pdw]) (.chal fun _ => qtree_alt k _)
theorem qlayers_alt {Y : Sys K} {ni fi nJ W kl} : ∀ l c, Alt false (Y.qlayers s ni fi nJ W kl l c) := by
  have f : ∀ k l c, Alt false (Y.qfront s ni fi nJ W k l c) := fun _ _ _ => rT_alt.bind fun _ => .ne (by simp [pdw]) (.chal fun _ => .ret)
  have g : ∀ k l c, Alt false (Y.qslot s ni fi nJ W k l c) := fun _ _ _ => rT_alt.bind fun _ => .ret
  intro l; induction l with
  | zero => intro _; rw [Sys.qlayers]; exact (f _ _ _).bind fun _ => (g _ _ _).bind fun _ => .ret
  | succ l ih => intro _; rw [Sys.qlayers]; exact (f _ _ _).bind fun _ => .ne (by simp [pdw]) (rT_alt.bind fun _ => .ne (by simp [pdw]) ((g _ _ _).bind fun _ => (ih _).bind fun _ => .ret))
theorem Slot.preL_alt {P : Slot K} {a lb la T c0 k1 kt kp} (V) : Alt false ((P.preL a lb la T s c0 k1 kt kp).q V) :=
  .chal fun _ => .ne (by simp [pdw]) (rT_alt.bind fun _ => .ne (by simp [pdw]) ((qtree_alt _ _).bind fun _ => .ret))
theorem Slot.preS_alt {P : Slot K} {a lb la T c0 k0 p0 k1 kt kp} (V) : Alt false ((P.preS s a lb la T c0 k0 p0 k1 kt kp).q V) :=
  .chal fun _ => (qtree_alt _ _).bind fun _ => .ne (by simp [pdw]) (rT_alt.bind fun _ => .ne (by simp [pdw]) ((qtree_alt _ _).bind fun _ => .ret))
namespace MkG
variable {P : Slot K} (Z : MkG K Cell P) (N : Core K Msg Cell S) (dX : S → T3 K) (pre : S → IP Msg Cell ((ℕ → Cm K × AV K P.n) × List (AV K P.n))) (Y : Pre K Cell) (x : S) (enc : List K → Msg) (p0 : ℕ) (η : N.L0.H) (f p : ℕ → K)
structure R0 (cs : ℕ → Cell) (X1 X2 : List (List (Tg K))) (o1 : O1 K) (b1 : B1 K P.n) (o2 : O2 K) : Prop where
  a : play (fx cs) (Z.q1 N dX Y x (N.bits f)) [[], []] = some ([[], []] ++ X1, o1)
  b : play (fx cs) (join enc ((Z.q1 N dX Y x (N.bits f)).map (ap (pa P.n Z.sw (d1 (P := P) N dX x f)))) (Z.V1 N pre x)) [[], []] = some ([[], []] ++ X1.map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x f)))), o1, b1)
  c : play (fx cs) (Z.q2 N dX Y x (eqT · p0 ≠ 0) f (slp N η (PR N η f p)) o1 fun be => cf (Z.FF b1 be).1) ([[], []] ++ X1) = some ([[], []] ++ X1 ++ X2, o2)
variable {Z N dX pre Y x enc p0 η f p} {Rel : S → (ℕ → T2 K) → Prop} {Fq : Subfield K} {Mc Ac Rc : ℕ → Prop} {JR : Finset ℕ} {f' p' : ℕ → K} {cs : ℕ → Cell} {X1 X2 W1 W2 o1 b1 b1' o2 F}
theorem Run.r0 (r : Z.Run N dX pre Y x enc p0 η f p cs X1 X2 o1 b1 o2 F) : Z.R0 N dX pre Y x enc p0 η f p cs X1 X2 o1 b1 o2 := ⟨r.a, r.b, r.c⟩
theorem q1_alt (al : ∀ V, Alt false (Y.q V)) {W} : Alt false (Z.q1 N dX Y x W) := (Alt.chal fun _ => qlayers_alt _ _).bind fun _ => (al _).bind fun _ => .ret
theorem P0_alt (al : ∀ V, Alt false (Y.q V)) {T0 sl} : Alt false (Z.P0 N dX pre Y x T0 enc f p sl) := ((q1_alt al).map.join _).bind fun _ => Alt.map <|
  (Alt.ne (by simp [pdw]) (.chal fun _ => (rT_alt.bind fun _ => rT_alt.bind fun _ => by
    unfold check; split_ifs; exacts [.ne (by simp [pdw]) (.chal fun _ => rT_alt.bind fun _ => .ret), .abort]).bind fun _ =>
      (Alt.chal fun _ => rT_alt.bind fun _ => .ne (by simp [pdw]) (.chal fun _ => .ne (by simp [clw]) (.chal fun _ => .ret))).bind fun _ => .ret)).bind fun _ => rT_alt.bind fun _ => .chal fun _ => .ret
theorem R0.pl (r : Z.R0 N dX pre Y x enc p0 η f p cs X1 X2 o1 b1 o2) : play (fx cs) (Z.P0 N dX pre Y x (eqT · p0 ≠ 0) enc f p (slp N η (PR N η f p))) [[], []] =
    some ([[], []] ++ (X1.map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x f)))) ++ X2.map (·.map (ap (pa N.L0.nv Z.sq p)))), o2) := by
  rw [P0, play_bind, r.b, Option.bind_some, play_map cs _ _ ([[], []] ++ X1) _ (by simp), r.c]; simp
theorem r0_ex {o} (e : play (fx cs) (Z.JJoin N dX pre Y x enc p0 η f p) [[], []] = some o) : ∃ X1 X2 o1 b1, Z.R0 N dX pre Y x enc p0 η f p cs X1 X2 o1 b1 o.2.1 := by
  have := join_fst _ _ _ _ _ e
  rw [P0, play_bind, Option.bind_eq_some_iff] at this
  obtain ⟨⟨h1, o1, b1⟩, j, c⟩ := this
  have a := join_fst _ _ _ _ _ j
  rw [play_map cs _ _ [[], []] _ (by rfl), Option.map_eq_some_iff] at a
  obtain ⟨⟨_, _⟩, a, y⟩ := a; cases y
  obtain ⟨X1, rfl⟩ := play_pre _ _ _ _ a
  rw [play_map cs _ _ ([[], []] ++ X1) _ (by simp), Option.map_eq_some_iff] at c
  obtain ⟨⟨_, _⟩, c, y⟩ := c
  obtain ⟨X2, rfl⟩ := play_pre _ _ _ _ c
  exact ⟨X1, X2, _, b1, a, j, (congrArg (·.2) y : _ = o.2.1) ▸ c⟩
variable (z : Z.TZ N Y Fq Mc Ac Rc JR p0)
include z
theorem pairRel (hy : Z.PreOK pre Rel Y x enc) (r : Z.R0 N dX pre Y x enc p0 η f p cs X1 X2 o1 b1 o2) (r' : Z.R0 N dX pre Y x enc p0 η f' p' cs W1 W2 o1 b1' o2) :
    (X1.map List.length = W1.map List.length ∧ TS (Z.I1 N Y) (N.Y.WE Z.fi N.nJ (N.bits f) (N.bits f') ∧ Y.E (fun j => P.val (P.env (dX x) N.nJ (N.bits f) j)) fun j => P.val (P.env (dX x) N.nJ (N.bits f') j)) True X1.flatten W1.flatten) ∧
    (eqT o2.1.1 p0 ≠ 0 ∧ o2.1.1.length = P.n ∧ o2.1.2.length = P.ln ∧ o2.2.2.length = 7 ∧ ∀ i, Mc (i / 128) ∨ Ac (i / 128) → o2.2.1.1 i = 0 ∧ o2.2.1.2 i = 0) ∧ X2.map List.length = W2.map List.length ∧
    TS (List.range' 0 (Z.k4 + 14)) (b1 = b1' ∧ ∀ i, ¬ (Mc (i / 128) ∨ Ac (i / 128)) → f i = f' i) ((∀ i < 2, mle o2.1.1 (P.val (P.fenv (dX x) N.nJ (N.bits f) o2.1.2) i) = mle o2.1.1 (P.val (P.fenv (dX x) N.nJ (N.bits f') o2.1.2) i)) ∧
      (∀ c < 32, sW N.nJ o2.2.1.2 (fun i => N.cd (f i)) c = sW N.nJ o2.2.1.2 (fun i => N.cd (f' i)) c) ∧ ∀ rs, ∀ q < N.L0.np, slp N η (PR N η f p) rs q = slp N η (PR N η f' p') rs q) X2.flatten W2.flatten := by
  rcases q1_sy (N := N) (dX := dX) hy (W := N.bits f) (W' := N.bits f') cs [[], []] [[], []] rfl with y | ⟨_, _, _, _, a, a', l, l', ⟨-, so⟩, t⟩
  · cases r.a.symm.trans y.1
  cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (r.a.symm.trans a))); cases r.a.symm.trans a
  cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (r'.a.symm.trans a')))
  rcases q2_sy z so cs ([[], []] ++ X1) ([[], []] ++ W1) (by simp [l]) with y | ⟨_, _, _, _, c, c', _, k, ⟨-, u⟩, t'⟩
  · cases r.c.symm.trans y.1
  cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (r.c.symm.trans c))); cases r.c.symm.trans c
  cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (r'.c.symm.trans c')))
  exact ⟨⟨l'.2, t⟩, u, k.2, t'.mono (fun e => ⟨by rw [e.1], e.2⟩) id⟩
/-- a first phase that passed, then the second by synchrony -/
theorem r0_sync (hy : Z.PreOK pre Rel Y x enc) (r : Z.R0 N dX pre Y x enc p0 η f' p' cs X1 X2 o1 b1 o2) : ∃ W1, play (fx cs) (Z.q1 N dX Y x (N.bits f)) [[], []] = some ([[], []] ++ W1, o1) ∧
    (W1.map List.length = X1.map List.length ∧ TS (Z.I1 N Y) False True W1.flatten X1.flatten) ∧ ∀ κ sl, ∃ W2, play (fx cs) (Z.q2 N dX Y x (eqT · p0 ≠ 0) f sl o1 κ) ([[], []] ++ W1) = some ([[], []] ++ W1 ++ W2, o2) := by
  rcases q1_sy hy (W := N.bits f) cs [[], []] _ rfl with y | ⟨W1, _, _, _, a, a', l, l', ⟨rfl, so⟩, t⟩
  · cases r.a.symm.trans y.2
  cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (r.a.symm.trans a'))); cases r.a.symm.trans a'
  refine ⟨W1, a, ⟨l'.2, t.mono False.elim⟩, fun κ sl => ?_⟩
  rcases q2_sy z so cs ([[], []] ++ W1) ([[], []] ++ X1) (by simp [l]) with y | ⟨W2, _, _, _, c, c', _, _, ⟨rfl, -⟩, -⟩
  · cases r.c.symm.trans y.2
  cases congrArg (·.2) (Option.some.inj (r.c.symm.trans c'))
  exact ⟨W2, c⟩
end MkG
end TowerProofs
