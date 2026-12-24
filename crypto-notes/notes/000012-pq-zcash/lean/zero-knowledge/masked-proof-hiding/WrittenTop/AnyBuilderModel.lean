import WrittenTop.FrontLaw
/-! The model with any builder: the front is the front of MkG.prover; block uniformity for every table. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV
open MkT (O2 d1 prw PR slp pinm D2 colT TTests T4' m8 fold_col)
namespace MkG
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell]
variable {P : Slot K} {Z : MkG K Cell P} {N : Core K Msg Cell S} {dX : S → T3 K} {pre : S → IP Msg Cell ((ℕ → Cm K × AV K P.n) × List (AV K P.n))} {Rel : S → (ℕ → T2 K) → Prop} {Y : Pre K Cell} {x : S} {enc : List K → Msg}
  {Fq : Subfield K} {Mc Ac Rc : ℕ → Prop} {JR : Finset ℕ} {p0 : ℕ} {η : N.L0.H} {f p f' p' : ℕ → K} (z : Z.TZ N Y Fq Mc Ac Rc JR p0) {cs : ℕ → Cell} {X1 X2 W1 W2 o1 b1 b1' o2 F F'}
theorem q2_le {T0 sl o κ St h u} (e : play St (Z.q2 N dX Y x T0 f sl o κ) h = some u) : play St (Z.q2 N dX Y x (fun _ => True) f sl o κ) h = some u := by
  let Le := fun p q : QT K Cell (O2 K) => ∀ h, play St p h = some u → play St q h = some u
  have b : ∀ (r : QT K Cell (List K)) (k k' : List K → QT K Cell (O2 K)), (∀ a, Le (k a) (k' a)) → Le (r.bind k) (r.bind k') := fun r k k' a h e => by
    rw [play_bind, Option.bind_eq_some_iff] at e ⊢; exact e.imp fun o y => ⟨y.1, a _ _ y.2⟩
  simp only [q2, Slot.qpostG, Slot.qtail, PT.bind, chal_bind, PT.bind_assoc, check_bind] at e ⊢
  rw [play, PT.chal, play, play] at e ⊢
  generalize Z.c1 _ = c at e ⊢
  cases c; exact e
  refine b _ _ _ (fun _ => b _ _ _ fun _ h e => ?_) _ e
  unfold PT.check at e ⊢; rw [if_pos trivial]; split at e; exacts [e, by cases e]
variable {ε : ℝ} (h : Z.OK N pre Rel ε ∧ Z.PreOK pre Rel Y x enc) (hd : ∀ m, N.dK (enc m) = (m.getD · 0)) (H : ∀ g U, AL enc g (Y.q U) (pre x))
include z h hd H
/-- a view released by MkG.prover (md = none, ok = True: proverM_none) or by P* is the front's words, its last two messages joined, then D'' and the columns -/
theorem front_is {md ok v} (e : view (fx cs) (Z.proverM N dX pre Y x enc Fq Mc JR p0 f p md ok) = some v) : ∃ t a b η o y w,
    play (fx cs) (Z.front N dX pre Y x enc md f p) [] = some (t ++ [a] ++ [b], η, o) ∧
    v = t ++ [a ++ b] ++ [[]] ++ [vec N.L0.c.k (D2 f p o.2.2 y)] ++ [[]] ++ [((N.L0.ps w).map fun a => colT N f p a.1).flatten] := by
  cases k : N.L0.pin (cs 1) with | none => simp [view, proverM, play_chal, show fx cs [[]] = cs 1 from rfl, k] at e | some η => ?_
  obtain ⟨X1, X2, o1, b1, o2, F, r⟩ := run_exA (η := η) (f := f) (p := p) (cs := cs) z h hd H fun n => by
    simp only [view, proverM, play_chal, play, play_bind, show fx cs ([] ++ [[]]) = cs 1 from rfl, k, Option.bind_some, Option.map_eq_some_iff, Option.bind_eq_some_iff] at e
    obtain ⟨_, ⟨⟨_, _⟩, a, -⟩, -⟩ := e
    obtain ⟨_, rfl⟩ := play_pre _ _ _ _ a
    cases n.symm.trans (fx_hist _ _ _ [[], []] _ _ (by rfl) a)
  obtain ⟨b, m⟩ := run_mkU z h hd H r.a
  rcases q2_sy z (T0 := fun _ => True) (by
      rcases q1_sy h.2 (W := N.bits f) (W' := N.bits f) cs [[], []] _ rfl with u | ⟨_, _, _, _, a, -, -, -, ⟨-, so⟩, -⟩
      · cases r.a.symm.trans u.1
      · cases congrArg (·.2) (Option.some.inj (r.a.symm.trans a)); exact so) cs ([[], []] ++ X1) ([[], []] ++ X1) rfl with u | ⟨_, Y2, _, _, -, a', -⟩
  · cases (q2_le r.c).symm.trans u.1
  obtain ⟨G, R⟩ := (m η p).2 _ _ a'
  cases congrArg (·.2.2) (Option.some.inj (r.b.symm.trans R.b))
  cases List.append_cancel_left (congrArg (·.1) (Option.some.inj ((q2_le r.c).symm.trans a'))); cases (q2_le r.c).symm.trans a'
  obtain rfl : F = G := by
    obtain ⟨s, a, c⟩ := r.d; obtain ⟨s', a', c'⟩ := R.d
    rw [← a, ← a', show s = s' from join_det _ _ _ _ _ _ _ c c' rfl]
  rw [view_runA k r] at e
  split_ifs at e
  obtain ⟨y, -, e⟩ := Option.bind_eq_some_iff.mp e
  split_ifs at e
  obtain ⟨w, -, e⟩ := Option.bind_eq_some_iff.mp e
  split_ifs at e
  exact ⟨_, _, _, η, _, y, w.1, front_run k R, by rw [List.take_append_drop]; exact (Option.some.inj e).symm⟩
/-- On passing coins every mask ω has a run, with tagged words X1 ω (steps 1-4), X2 ω (steps 5-8); the true values of steps 1-4 do not depend on ω, and the seven blocks uTU are uniform, for ANY builder -/
theorem blocksB {D} (B : Z.BdA N dX Y x Fq p0 D) (r0 : Z.RunU N dX pre Y x enc η f p cs W1 W2 o1 b1 o2 F)
    (g0 : eqT o2.1.1 p0 ≠ 0) (g2 : TTests Fq JR o2) {y w} (gy : y ≠ 0 ∧ y ≠ 1) (g4 : T4L N Fq Mc η w) :
    let tv := fun x : List (List (Tg K)) => (((x.flatten.filter (·.1.isSome)).map (·.2)).getD · 0)
    ∃ X1 X2 : Z.Om N Y Fq → List (List (Tg K)), (∀ ω, (∃ b F, Z.RunU N dX pre Y x enc η (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω.2.2) cs (X1 ω) (X2 ω) o1 b o2 F) ∧ tv (X1 ω) = tv (X1 0)) ∧
      Unif (uTU z B η o2 y w (tv (X1 0)) fun ω => tv (X2 ω)) := by
  choose X1 X2 b F r using fun D (B : Z.BdA N dX Y x Fq p0 D) (ω : Z.Om N Y Fq) => run_syncU (f := Z.fO N Y Fq Mc Ac Rc D ω) z h hd H r0 (ex0 ω.2.2)
  obtain ⟨-, ⟨l1, l2, l3, so⟩, -⟩ := pairU z h.2 r0 r0
  let tv := fun x : List (List (Tg K)) => (((x.flatten.filter (·.1.isSome)).map (·.2)).getD · 0)
  have d1e : ∀ D ω, d1 (P := P) N dX x (Z.fO N Y Fq Mc Ac Rc D ω) = d1 (P := P) N dX x (D ω.1) := fun D ω => by unfold d1; rw [(fO_env z ω).1]
  have x1 : ∀ D B ω, tv (X1 D B ω) = tv (X1 D B 0) := fun D B ω => by
    simp only [tv, (pairU z h.2 (r D B ω) (r D B 0)).1.2.2.2.1 ⟨fun l I => by rw [(fO_env (dX := dX) (x := x) z _).2, (fO_env (dX := dX) (x := x) z _).2, (B.fix _ _).1], by
      have := (B.fix ω.1 (0 : Z.Om N Y Fq).1).2; rwa [(fO_env z _).1, (fO_env z _).1]⟩]
  have w1 : ∀ D B D' B' ω ω', (∀ j, tv (X1 D B 0) j.1 + ω.1.1 j = tv (X1 D' B' 0) j.1 + ω'.1.1 j) → (X1 D B ω).map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x (Z.fO N Y Fq Mc Ac Rc D ω))))) =
      (X1 D' B' ω').map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x (Z.fO N Y Fq Mc Ac Rc D' ω'))))) := fun D B D' B' ω ω' u => by
    have := (pairU z h.2 (r D B ω) (r D' B' ω')).1
    exact map_eq this.1 (pads_eq this.2 (this.2.2.2.2 trivial) fun j => by rw [d1e, d1e, B.pad, B'.pad]; have := u j; rwa [← x1 D B ω, ← x1 D' B' ω'] at this)
  have U : ∀ D B, Unif (uTU z B η o2 y w (tv (X1 D B 0)) fun ω => tv (X2 D B ω)) := fun D B => uniU z B g0 ⟨l1, l2, l3⟩ so g2 gy g4 fun ω ω' a c => by
    simp only [tv, (pairU z h.2 (r D B ω) (r D B ω')).2.2.2.2.2.1 ⟨join_det _ _ _ _ _ _ _ (r D B ω).b (r D B ω').b (by rw [w1 D B D B ω ω' fun j => by rw [a]]), c⟩]
  exact ⟨X1 D B, X2 D B, fun ω => ⟨⟨_, _, r D B ω⟩, x1 D B ω⟩, U D B⟩
end MkG
end TowerProofs
