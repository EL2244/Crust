import TowerZeroKnowledge.MaskedNodeIndependence
import TowerZeroKnowledge.DishonestBuilder
import TowerZeroKnowledge.MaskedTopZeroKnowledge
/-! Perfect zero knowledge of the masked node: the in-order simulator runs the prover on any table of symbols (no row, call or claim need hold) and moves the row P after the last fold coin. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV
open MkT (O2 d1 prw PR slp pinm D2 colT TTests T4' m8 fold_col)
open MkG (O1 fO fO_hon fO_env uT0 uni0 Dl sc p2 d1e dl_ex)
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell]
namespace Mk
section
variable {P : Slot K} {A : Clms K} (Z : Mk K Cell P A) (N : Core K Msg Cell S) (dX : S → T3 K) (x : S) (enc : List K → Msg) (p0 : ℕ) (η : N.L0.H) (f p : ℕ → K)
structure R0 (cs : ℕ → Cell) (X1 X2 : List (List (Tg K))) (o1 : O1 K) (b1 : B1 K P.n) (o2 : O2 K) : Prop where
  a : play (fx cs) (Z.g.q1 N dX (Z.Y N) x (N.bits f)) [[], []] = some ([[], []] ++ X1, o1)
  b : play (fx cs) (join enc ((Z.g.q1 N dX (Z.Y N) x (N.bits f)).map (ap (pa P.n Z.sw (d1 (P := P) N dX x f)))) (Z.V1 N)) [[], []] = some ([[], []] ++ X1.map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x f)))), o1, b1)
  c : play (fx cs) (Z.q2 N dX x (eqT · p0 ≠ 0) f (slp N η (PR N η f p)) o1 fun be => cf (Z.FF b1 be).1) ([[], []] ++ X1) = some ([[], []] ++ X1 ++ X2, o2)
variable {Z N dX x enc p0 η f p} {Fq : Subfield K} {Mc Ac Rc : ℕ → Prop} {JR : Finset ℕ} {f' p' : ℕ → K} {cs : ℕ → Cell} {X1 X2 W1 W2 o1 b1 b1' o2 F}
theorem Y_alt (V) : Alt false ((Z.Y N).q V) := .chal fun _ => .ne (by simp [pdw]) (rT_alt.bind fun _ => .chal fun _ => .ne (by simp [pdw]) (.chal fun _ => .ret))
theorem Run.r0 (r : Z.Run N dX x enc p0 η f p cs X1 X2 o1 b1 o2 F) : Z.R0 N dX x enc p0 η f p cs X1 X2 o1 b1 o2 := ⟨r.a, r.b, r.c⟩
theorem q1_alt {W} : Alt false (Z.g.q1 N dX (Z.Y N) x W) := (Alt.chal fun _ => qlayers_alt _ _).bind fun _ => (Y_alt _).bind fun _ => .ret
theorem P0_alt {T0 sl} : Alt false (Z.P0 N dX x T0 enc f p sl) := (q1_alt.map.join _).bind fun _ => Alt.map <|
  (Alt.ne (by simp [pdw]) (.chal fun _ => (rT_alt.bind fun _ => by
    unfold check; split_ifs; exacts [.ne (by simp [pdw]) (.chal fun _ => rT_alt.bind fun _ => .ret), .abort]).bind fun _ =>
      (Alt.chal fun _ => rT_alt.bind fun _ => .ne (by simp [pdw]) (.chal fun _ => .ne (by simp [clw]) (.chal fun _ => .ret))).bind fun _ => .ret)).bind fun _ => rT_alt.bind fun _ => .chal fun _ => .ret
theorem R0.pl (r : Z.R0 N dX x enc p0 η f p cs X1 X2 o1 b1 o2) : play (fx cs) (Z.P0 N dX x (eqT · p0 ≠ 0) enc f p (slp N η (PR N η f p))) [[], []] =
    some ([[], []] ++ (X1.map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x f)))) ++ X2.map (·.map (ap (pa N.L0.nv Z.sq p)))), o2) := by
  rw [P0, play_bind, r.b, Option.bind_some, play_map cs _ _ ([[], []] ++ X1) _ (by simp), r.c]; simp
theorem r0_ex {o} (e : play (fx cs) (Z.JJoin N dX x enc p0 η f p) [[], []] = some o) : ∃ X1 X2 o1 b1, Z.R0 N dX x enc p0 η f p cs X1 X2 o1 b1 o.2.1 := by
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
variable (z : Z.g.TZ N (Z.Y N) Fq Mc Ac Rc JR p0)
include z
theorem pairRel (hy : P.ln = 0 ∧ Z.YOK N enc) (r : Z.R0 N dX x enc p0 η f p cs X1 X2 o1 b1 o2) (r' : Z.R0 N dX x enc p0 η f' p' cs W1 W2 o1 b1' o2) :
    (X1.map List.length = W1.map List.length ∧ TS (Z.g.I1 N (Z.Y N)) (N.Y.WE Z.fi N.nJ (N.bits f) (N.bits f') ∧ (Z.Y N).E (fun j => P.val (P.env (dX x) N.nJ (N.bits f) j)) fun j => P.val (P.env (dX x) N.nJ (N.bits f') j)) True X1.flatten W1.flatten) ∧
    (eqT o2.1.1 p0 ≠ 0 ∧ o2.1.1.length = P.n ∧ o2.1.2.length = P.ln ∧ o2.2.2.length = 7 ∧ ∀ i, Mc (i / 128) ∨ Ac (i / 128) → o2.2.1.1 i = 0 ∧ o2.2.1.2 i = 0) ∧ X2.map List.length = W2.map List.length ∧
    TS (List.range' 0 (Z.k4 + 14)) (b1 = b1' ∧ ∀ i, ¬ (Mc (i / 128) ∨ Ac (i / 128)) → f i = f' i) ((∀ i < 2, mle o2.1.1 (P.val (P.fenv (dX x) N.nJ (N.bits f) o2.1.2) i) = mle o2.1.1 (P.val (P.fenv (dX x) N.nJ (N.bits f') o2.1.2) i)) ∧
      (∀ c < 32, sW N.nJ o2.2.1.2 (fun i => N.cd (f i)) c = sW N.nJ o2.2.1.2 (fun i => N.cd (f' i)) c) ∧ ∀ rs, ∀ q < N.L0.np, slp N η (PR N η f p) rs q = slp N η (PR N η f' p') rs q) X2.flatten W2.flatten := by
  rcases q1_sy (N := N) (dX := dX) hy.2 (W := N.bits f) (W' := N.bits f') cs [[], []] [[], []] rfl with y | ⟨_, _, _, _, a, a', l, l', ⟨-, so⟩, t⟩
  · cases r.a.symm.trans y.1
  cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (r.a.symm.trans a))); cases r.a.symm.trans a
  cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (r'.a.symm.trans a')))
  rcases q2_sy z hy.1 so cs ([[], []] ++ X1) ([[], []] ++ W1) (by simp [l]) with y | ⟨_, _, _, _, c, c', _, k, ⟨-, u⟩, t'⟩
  · cases r.c.symm.trans y.1
  cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (r.c.symm.trans c))); cases r.c.symm.trans c
  cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (r'.c.symm.trans c')))
  exact ⟨⟨l'.2, t⟩, u, k.2, t'.mono (fun e => ⟨by rw [e.1], e.2⟩) id⟩
/-- a first phase that passed, then the second by synchrony -/
theorem r0_sync (hy : P.ln = 0 ∧ Z.YOK N enc) (r : Z.R0 N dX x enc p0 η f' p' cs X1 X2 o1 b1 o2) : ∃ W1, play (fx cs) (Z.g.q1 N dX (Z.Y N) x (N.bits f)) [[], []] = some ([[], []] ++ W1, o1) ∧
    (W1.map List.length = X1.map List.length ∧ TS (Z.g.I1 N (Z.Y N)) False True W1.flatten X1.flatten) ∧ ∀ κ sl, ∃ W2, play (fx cs) (Z.q2 N dX x (eqT · p0 ≠ 0) f sl o1 κ) ([[], []] ++ W1) = some ([[], []] ++ W1 ++ W2, o2) := by
  rcases q1_sy hy.2 (W := N.bits f) cs [[], []] _ rfl with y | ⟨W1, _, _, _, a, a', l, l', ⟨rfl, so⟩, t⟩
  · cases r.a.symm.trans y.2
  cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (r.a.symm.trans a'))); cases r.a.symm.trans a'
  refine ⟨W1, a, ⟨l'.2, t.mono False.elim⟩, fun κ sl => ?_⟩
  rcases q2_sy z hy.1 so cs ([[], []] ++ W1) ([[], []] ++ X1) (by simp [l]) with y | ⟨W2, _, _, _, c, c', _, _, ⟨rfl, -⟩, -⟩
  · cases r.c.symm.trans y.2
  cases congrArg (·.2) (Option.some.inj (r.c.symm.trans c'))
  exact ⟨W2, c⟩
end
section
variable {P : Slot K} {A : Clms K} (Z : Mk K Cell P A) (N : Core K Msg Cell S) (dX : S → T3 K) (x : S) (enc : List K → Msg)
  (Fq : Subfield K) (Mc Ac Rc : ℕ → Prop) (JR : Finset ℕ) (p0 : ℕ) (η : N.L0.H) (f p : ℕ → K)
noncomputable def simul : PT K Cell Unit := chal N.L0.pin fun η => .send (pinm N η (PR N η f p)) <| (Z.JJoin N dX x enc p0 η f p).bind fun o => check (TTests Fq JR o.1) <|
  .send (m8 N η f p o.1 o.2.2.2.1) <| chal N.L0.fch fun z => check (z ≠ 0 ∧ z ≠ 1) <| .send (vec N.L0.c.k (D2 f (p2 N Ac η f p o.1 o.2.2.2.1 z) o.1.2.2 z)) <| chal N.L0.qch fun w => check (T4' N Fq Mc η w.1) <|
  .send ((N.L0.ps w.1).map fun a => colT N f (p2 N Ac η f p o.1 o.2.2.2.1 z) a.1).flatten (.ret ())
variable {Z N dX x enc Fq Mc Ac Rc JR p0 η f p} {cs : ℕ → Cell} {o1 : O1 K} {o2 : O2 K}
theorem j_none {β} {k : _ → PT K Cell β} {m} (n : play (fx cs) (Z.JJoin N dX x enc p0 η f p) [[], []] = none) : play (fx cs) ((Z.JJoin N dX x enc p0 η f p).bind k) ([] ++ [[]] ++ [m]) = none := by
  rw [play_bind]
  cases a : play (fx cs) _ ([] ++ [[]] ++ [m]) with | none => rfl | some u => ?_
  obtain ⟨_, _⟩ := u; obtain ⟨_, rfl⟩ := play_pre _ _ _ _ a
  cases n.symm.trans (fx_hist _ _ _ [[], []] _ _ (by rfl) a)
theorem view_sim {X1 X2 b1} (e : N.L0.pin (cs 1) = some η) (r : Z.R0 N dX x enc p0 η f p cs X1 X2 o1 b1 o2) : view (fx cs) (Z.simul N dX x enc Fq Mc Ac JR p0 f p) =
    (play (fx cs) (Z.JJoin N dX x enc p0 η f p) [[], []]).bind fun o => if TTests Fq JR o2 then (N.L0.fch (cs (X1.length + X2.length + 4))).bind fun y => if y ≠ 0 ∧ y ≠ 1 then (N.L0.qch (cs (X1.length + X2.length + 6))).bind fun w => if T4' N Fq Mc η w.1 then
      some ([[], pinm N η (PR N η f p)] ++ (X1.map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x f)))) ++ X2.map (·.map (ap (pa N.L0.nv Z.sq p)))) ++ [m8 N η f p o2 o.2.2.2.2.1] ++ [[]] ++
        [vec N.L0.c.k (D2 f (p2 N Ac η f p o2 o.2.2.2.2.1 y) o2.2.2 y)] ++ [[]] ++ [((N.L0.ps w.1).map fun a => colT N f (p2 N Ac η f p o2 o.2.2.2.2.1 y) a.1).flatten]) else none else none else none := by
  simp only [view, simul, play_chal, play, show fx cs ([] ++ [[]]) = cs 1 from rfl, e, Option.bind_some]
  cases d : play (fx cs) (Z.JJoin N dX x enc p0 η f p) [[], []] with | none => rw [j_none d]; rfl | some o => ?_
  obtain ⟨_, _, st⟩ := o; cases (join_fst _ _ _ _ _ d).symm.trans r.pl
  rw [play_bind, fx_hist _ _ _ ([] ++ [[]] ++ [pinm N η (PR N η f p)]) _ _ (by rfl) d, Option.bind_some, Option.bind_some, check]
  split_ifs; swap; rfl
  rw [play, play_chal, show fx cs _ = cs (X1.length + X2.length + 4) from congrArg cs (by simp; omega)]
  cases N.L0.fch _ with | none => rfl | some y => ?_
  simp only [Option.bind_some, check]; split_ifs; swap; rfl
  rw [play, play_chal, show fx cs _ = cs (X1.length + X2.length + 6) from congrArg cs (by simp; omega)]
  cases N.L0.qch _ with | none => rfl | some w => ?_
  simp only [Option.bind_some]; split_ifs <;> rfl
variable (z : Z.g.TZ N (Z.Y N) Fq Mc Ac Rc JR p0) (hy : P.ln = 0 ∧ Z.YOK N enc) {D D'} (B : Z.g.Bd0 N dX (Z.Y N) x Fq p0 D) (B' : Z.g.Bd0 N dX (Z.Y N) x Fq p0 D') {X1 X2 W1 W2 : Z.g.Om N (Z.Y N) Fq → List (List (Tg K))} {b b' : Z.g.Om N (Z.Y N) Fq → B1 K P.n}
  (r : ∀ ω, Z.R0 N dX x enc p0 η (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D ω) (ex0 ω.2.2) cs (X1 ω) (X2 ω) o1 (b ω) o2) (r' : ∀ ω, Z.R0 N dX x enc p0 η (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D' ω) (ex0 ω.2.2) cs (W1 ω) (W2 ω) o1 (b' ω) o2)
include z
include hy B r
theorem x1 (ω) : tv (X1 ω) = tv (X1 0) := funext fun j => by
  simp only [tv, (pairRel z hy (r ω) (r 0)).1.2.2.2.1 ⟨fun l I => by rw [(fO_env (dX := dX) (x := x) z _).2, (fO_env (dX := dX) (x := x) z _).2, (B.fix _ _).1], by
    have := (B.fix ω.1 (0 : Z.g.Om N (Z.Y N) Fq).1).2; rwa [(fO_env z _).1, (fO_env z _).1]⟩]
/-- moving the row P off the pads with zero pins changes no word up to fold 7 -/
theorem shift {δ} (d : Dl N Ac η o2 δ) (ω) (t : K) : let ω' := ω + (0, 0, t • δ); (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D ω') = (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D ω) ∧ (ex0 ω'.2.2 = fun c => ex0 ω.2.2 c + t * ex0 δ c) ∧ X1 ω' = X1 ω ∧
    (X2 ω').map (·.map (ap (pa N.L0.nv Z.sq (ex0 ω'.2.2)))) = (X2 ω).map (·.map (ap (pa N.L0.nv Z.sq (ex0 ω.2.2)))) ∧ ∀ q < N.L0.np, PR N η (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D ω) (ex0 ω'.2.2) q = PR N η (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D ω) (ex0 ω.2.2) q := by
  intro ω'
  have e : (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D ω') = (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D ω) := funext fun i => by simp [fO, ω']
  have ep : ex0 ω'.2.2 = fun c => ex0 ω.2.2 c + t * ex0 δ c := funext fun c => by unfold ex0; split_ifs <;> simp [ω']
  have pr : ∀ q < N.L0.np, PR N η (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D ω) (ex0 ω'.2.2) q = PR N η (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D ω) (ex0 ω.2.2) q := fun q l => funext fun ρ => by
    have := d.2.2 q l; unfold PR; split_ifs; rfl
    unfold prw at this ⊢; rw [ep, mle, mle_add, ← mle, ← mle, mle_cmul, this, mul_zero, add_zero]
  have R := r ω'; rw [e] at R
  have u := (pairRel z hy R (r ω)).2.2
  refine ⟨e, ep, List.append_cancel_left (congrArg (·.1) (Option.some.inj (R.a.symm.trans (r ω).a))), map_eq u.1 (pads_eq u.2 (u.2.2.2.2 ⟨fun _ _ => rfl, fun _ _ => rfl, fun rs q l => by unfold slp; rw [pr q l]⟩) fun j => ?_), pr⟩
  have l : j.1 < Z.k4 + 14 := by simpa using j.2
  rw [u.2.2.2.1 ⟨congrArg (·.2.2) (Option.some.inj (R.b.symm.trans (r ω).b)), fun _ _ => rfl⟩, ep]
  have : ex0 δ (Z.sq j) = 0 := by unfold ex0; split_ifs; exacts [by_contra fun y => d.1 _ y (z.sq j l).1, rfl]
  simp [pa, trunc, this]
include B' r'
theorem w1' {ω ω'} (u : ∀ j, tv (X1 0) j.1 + ω.1.1 j = tv (W1 0) j.1 + ω'.1.1 j) : (X1 ω).map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D ω))))) = (W1 ω').map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D' ω'))))) := by
  have := (pairRel z hy (r ω) (r' ω')).1
  exact map_eq this.1 (pads_eq this.2 (this.2.2.2.2 trivial) fun j => by rw [d1e z, d1e z, B.pad, B'.pad]; have := u j; rwa [← x1 z hy B r ω, ← x1 z hy B' r' ω'] at this)
theorem same0 {y w ω ω'} (gy : y ≠ 0 ∧ y ≠ 1) (l3 : o2.2.2.length = 7) (u : uT0 z B η o2 y w (tv (X1 0)) (fun ω => tv (X2 ω)) ω = uT0 z B' η o2 y w (tv (W1 0)) (fun ω => tv (W2 ω)) ω') :
    let f := (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D ω); let f' := (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D' ω'); let p : ℕ → K := ex0 ω.2.2; let p' : ℕ → K := ex0 ω'.2.2
    (X1 ω).map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x f)))) = (W1 ω').map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x f')))) ∧ (X2 ω).map (·.map (ap (pa N.L0.nv Z.sq p))) = (W2 ω').map (·.map (ap (pa N.L0.nv Z.sq p'))) ∧ (∀ q < N.L0.np, PR N η f p q = PR N η f' p' q) ∧ D2 f p o2.2.2 y = D2 f' p' o2.2.2 y ∧
    ip N.L0.nv (folds o2.2.2 o2.2.1.1) (folds o2.2.2 f) = ip N.L0.nv (folds o2.2.2 o2.2.1.1) (folds o2.2.2 f') ∧ ∀ a ∈ N.L0.ps w, colT N f p a.1 = colT N f' p' a.1 := by
  simp only [uT0, Prod.mk.injEq, true_and, funext_iff, Subtype.mk.injEq] at u
  obtain ⟨⟨⟨⟨⟨⟨u1, u2⟩, u3, u0⟩, u4⟩, u5⟩, u6⟩, u7⟩ := u
  have k1 := w1' z hy B B' r r' u1
  have R := r ω; have R' := r' ω'
  dsimp only
  have sp : ∀ D (B : Z.g.Bd0 N dX (Z.Y N) x Fq p0 D) ω c, ¬ c < N.L0.c.k → D2 (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D ω) (ex0 ω.2.2) o2.2.2 y c = 0 := fun D B ω c n => by
    rw [D2, folds7 l3, sum_eq_zero fun ρ m => ?_, ex0, dif_neg n]; simp
    have := mem_range.mp m
    rw [fO, (B.mem _ _).2 (by omega), if_neg fun a => by have := (z.cols _).1 a; omega]; simp
  have dd : D2 (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D ω) (ex0 ω.2.2) o2.2.2 y = D2 (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D' ω') (ex0 ω'.2.2) o2.2.2 y := funext fun c => by
    by_cases a : c < N.L0.c.k; swap; rw [sp D B _ _ a, sp D' B' _ _ a]
    by_cases k : Ac c; exacts [u5 ⟨⟨c, a⟩, k⟩, u7 ⟨⟨c, a⟩, k⟩]
  generalize Z.g.fO N (Z.Y N) Fq Mc Ac Rc D ω = f, Z.g.fO N (Z.Y N) Fq Mc Ac Rc D' ω' = f', (ex0 ω.2.2 : ℕ → K) = p, (ex0 ω'.2.2 : ℕ → K) = p' at *
  have pp : ∀ n (g : ℕ → K), (∀ ρ < 128, ∑ c ∈ range n, g c * f (ρ + 128 * c) = ∑ c ∈ range n, g c * f' (ρ + 128 * c)) → ∑ c ∈ range n, g c * p c = ∑ c ∈ range n, g c * p' c := fun n g a => by
    have k : ∀ f p : ℕ → K, ∑ c ∈ range n, g c * D2 f p o2.2.2 y c = (1 - y) * ∑ ρ ∈ range 128, eqT o2.2.2 ρ * ∑ c ∈ range n, g c * f (ρ + 128 * c) + y * ∑ c ∈ range n, g c * p c := fun f p => by
      simp only [mul_sum (range n)]; rw [sum_comm, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun c _ => by simp only [D2, folds7 l3, mul_left_comm _ (g c), ← mul_sum]; ring
    have := k f p
    rw [dd, k, sum_congr rfl fun ρ m => by rw [← a ρ (mem_range.mp m)], add_right_inj] at this
    exact (mul_left_cancel₀ gy.1 this).symm
  have pr : ∀ q < N.L0.np, PR N η f p q = PR N η f' p' q := fun q l => funext fun ρ => by
    unfold PR; split_ifs with a; exact (u6 ⟨ρ, a⟩).2 ⟨q, l⟩
    simp only [prw, mle_eq, ip] at u6 ⊢; exact pp _ _ fun ρ a => (u6 ⟨ρ, a⟩).2 ⟨q, l⟩
  have t := (pairRel z hy R R').2.2
  refine ⟨k1, map_eq t.1 (pads_eq (e := pa N.L0.nv Z.sq p) (e' := pa N.L0.nv Z.sq p') t.2 (t.2.2.2.2 ⟨fun i l => u2 ⟨i, l⟩, fun c l => u3 ⟨c, l⟩, fun rs q l => by unfold slp; rw [pr q l]⟩) fun j => by
    simpa [tv] using u4 ⟨j, by simpa using j.2⟩), pr, dd, u0, fun a m => ?_⟩
  have : ∀ ρ < 128, (N.L0.c.enc a fun I => f (ρ + 128 * I)) = N.L0.c.enc a fun I => f' (ρ + 128 * I) := fun ρ l => (u6 ⟨ρ, l⟩).1 ⟨a, m⟩
  unfold colT; rw [vec_congr this]
  simp only [Code.enc, mul_comm _ (N.L0.c.gen _ _)] at this ⊢; rw [pp _ _ this]
end
variable {P : Slot K} {A : Clms K} {Z : Mk K Cell P A} {N : Core K Msg Cell S} {dX : S → T3 K} {x : S} {enc : List K → Msg}
  {Fq : Subfield K} {Mc Ac Rc : ℕ → Prop} {JR : Finset ℕ} {p0 : ℕ} {ε : ℝ}
theorem zk (z : Z.g.TZ N (Z.Y N) Fq Mc Ac Rc JR p0) (h : Z.OK N ε ∧ Z.YOK N enc) (hd : ∀ m, N.dK (enc m) = (m.getD · 0)) {D D'}
    (B1 : Z.g.Bd N dX Z.Rel (Z.Y N) x Fq p0 D) (B' : Z.g.Bd0 N dX (Z.Y N) x Fq p0 D') (St v) :
    (pr fun ω : Z.g.Om N (Z.Y N) Fq => view St (Z.prover N dX x enc Fq Mc JR p0 (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D ω) (ex0 ω.2.2)) = some v) =
      pr fun ω : Z.g.Om N (Z.Y N) Fq => view St (Z.simul N dX x enc Fq Mc Ac JR p0 (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D' ω) (ex0 ω.2.2)) = some v := by
  have B := B1.to0; have hy := And.intro h.1.ln h.2
  simp only [view_fx St]
  generalize (fun n => St (v.take n)) = cs
  cases e : N.L0.pin (cs 1) with | none => simp [view, prover, simul, play_chal, show fx cs [[]] = cs 1 from rfl, e] | some η => ?_
  by_cases n : ∃ f p X1 X2 o1 b1 o2, Z.R0 N dX x enc p0 η f p cs X1 X2 o1 b1 o2
  swap
  · have : ∀ f p, play (fx cs) (Z.JJoin N dX x enc p0 η f p) [[], []] = none := fun f p => by
      by_contra y; obtain ⟨o, y⟩ := Option.ne_none_iff_exists'.mp y; obtain ⟨_, _, _, _, r⟩ := r0_ex y; exact n ⟨_, _, _, _, _, _, _, r⟩
    simp only [view, prover, simul, play_chal, play, show fx cs ([] ++ [[]]) = cs 1 from rfl, e, Option.bind_some, j_none (this _ _)]
  obtain ⟨f0, q0, U1, U2, o1, b0, o2, r0⟩ := n
  have : ∀ ω : Z.g.Om N (Z.Y N) Fq, ∃ X1 X2 b F, Z.Run N dX x enc p0 η (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D ω) (ex0 ω.2.2) cs X1 X2 o1 b o2 F := fun ω => by
    obtain ⟨X1, a, -, c⟩ := r0_sync z hy r0; obtain ⟨b, k⟩ := run_mk z h hd (fO_hon z B1 ω) a; obtain ⟨X2, c⟩ := c _ _; obtain ⟨F, r⟩ := (k η _).2 X2 o2 c; exact ⟨_, _, _, F, r⟩
  choose X1 X2 b F R using this
  have r := fun ω => (R ω).r0
  have : ∀ ω' : Z.g.Om N (Z.Y N) Fq, ∃ W1 W2 b', Z.R0 N dX x enc p0 η (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D' ω') (ex0 ω'.2.2) cs W1 W2 o1 b' o2 := fun ω' => by
    obtain ⟨W1, a, -⟩ := r0_sync (f := (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D' ω')) z hy r0
    let ω : Z.g.Om N (Z.Y N) Fq := ((fun j => tv W1 j + ω'.1.1 j - tv (X1 0) j, 0), 0)
    obtain ⟨_, a', t, c⟩ := r0_sync (f := (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D' ω')) z hy (r ω)
    cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (a.symm.trans a')))
    have k := map_eq t.1 (pads_eq (e := pa P.n Z.sw (d1 (P := P) N dX x (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D' ω'))) (e' := pa P.n Z.sw (d1 (P := P) N dX x (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D ω))) t.2 (t.2.2.2.2 trivial) fun j => by
      rw [d1e z, d1e z, B.pad, B'.pad]; show tv W1 j + _ = tv (X1 ω) j + _; rw [x1 z hy B r ω]; simp [ω])
    obtain ⟨W2, c⟩ := c _ _
    exact ⟨W1, W2, b ω, a, k ▸ join_alt _ _ _ _ _ _ _ _ q1_alt.map q1_alt.map (r ω).b (by rw [play_map cs _ _ [[], []] _ (by rfl), a, ← k]; rfl), c⟩
  choose W1 W2 b' r' using this
  have ln : ∀ {f p X1 X2 b}, Z.R0 N dX x enc p0 η f p cs X1 X2 o1 b o2 → X1.length + X2.length = U1.length + U2.length := fun r => by
    have := pairRel z hy r r0; have a := congrArg List.length this.1.1; have b := congrArg List.length this.2.2.1; simp at a b; omega
  simp only [view_run e (R _), view_sim e (r' _), ln (r _), ln (r' _)]
  split_ifs with g2; swap; simp
  cases N.L0.fch _ with | none => simp | some y => ?_
  simp only [Option.bind_some]; split_ifs with gy; swap; simp
  cases N.L0.qch _ with | none => simp | some w => ?_
  simp only [Option.bind_some]; split_ifs with g4; swap; simp
  obtain ⟨-, ⟨g0, l1, l2, l3, so⟩, -⟩ := pairRel z hy r0 r0
  have U : ∀ {D} {X1 X2 : Z.g.Om N (Z.Y N) Fq → _} {b : Z.g.Om N (Z.Y N) Fq → _} (B : Z.g.Bd0 N dX (Z.Y N) x Fq p0 D), (∀ ω, Z.R0 N dX x enc p0 η (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D ω) (ex0 ω.2.2) cs (X1 ω) (X2 ω) o1 (b ω) o2) → Unif (uT0 z B η o2 y w.1 (tv (X1 0)) fun ω => tv (X2 ω)) :=
    fun B r => uni0 z B g0 ⟨l1, l2, l3⟩ so g2 gy g4 fun ω ω' a c => funext fun j => by
      simp only [tv, (pairRel z hy (r ω) (r ω')).2.2.2.2.2.1 ⟨join_det _ _ _ _ _ _ _ (r ω).b (r ω').b (by rw [w1' z hy B B r r (ω := ω) (ω' := ω') fun j => by rw [a]]), c⟩]
  have pm : ∀ {f p f' p'}, (∀ q < N.L0.np, PR N η f p q = PR N η f' p' q) → pinm N η (PR N η f p) = pinm N η (PR N η f' p') ∧ vec N.L0.np (slp N η (PR N η f p) o2.2.2) = vec N.L0.np (slp N η (PR N η f' p') o2.2.2) := fun pr =>
    ⟨by unfold pinm; rw [vec_congr (f := slp N η _ []) fun q l => by unfold slp; rw [pr q l], vec_congr fun q l => by rw [pr q l]]; rfl, vec_congr fun q l => by unfold slp; rw [pr q l]⟩
  choose st sF sd using fun ω => (R ω).d
  have js : ∀ ω ω', (X1 ω).map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D ω))))) = (W1 ω').map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D' ω'))))) →
      (X2 ω).map (·.map (ap (pa N.L0.nv Z.sq (ex0 ω.2.2)))) = (W2 ω').map (·.map (ap (pa N.L0.nv Z.sq (ex0 ω'.2.2)))) → (∀ q < N.L0.np, PR N η (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D ω) (ex0 ω.2.2) q = PR N η (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D' ω') (ex0 ω'.2.2) q) →
      ∃ u, play (fx cs) (Z.JJoin N dX x enc p0 η (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D' ω') (ex0 ω'.2.2)) [[], []] = some (u, o2, st ω) := fun ω ω' k1 k2 pr => by
    have := sd ω; unfold JJoin at this ⊢; rw [(pm pr).1] at this
    exact ⟨_, join_alt _ _ _ _ _ _ _ _ P0_alt P0_alt this (by rw [(r' ω').pl, ← k1, ← k2])⟩
  have d := epsilon_spec (dl_ex z so l3 g2 g4)
  unfold p2; generalize epsilon (Dl N Ac η o2) = δ at d
  have l0 : ∀ ω, ip N.L0.nv (cf (F ω)) (ex0 δ) = 0 := fun ω => by
    obtain ⟨a, ep, k1, k2, pr⟩ := shift z hy B r d ω 1
    have c := sd (ω + (0, 0, (1 : K) • δ)); have c' := sd ω; have e1 := (R (ω + (0, 0, (1 : K) • δ))).e; have e2 := (R ω).e
    unfold JJoin at c c'; rw [a] at c e1; rw [(pm pr).1] at c
    rw [← sF, show st _ = st ω from join_det _ _ _ _ _ _ _ c c' (by rw [k1, k2]), sF, ep] at e1
    simp only [ip, mul_add, sum_add_distrib, one_mul] at e1 e2 ⊢; linear_combination e2 - e1
  choose g hg using fun ω' => (U B r).onto (uT0 z B' η o2 y w.1 (tv (W1 0)) (fun ω => tv (W2 ω)) ω')
  have jg := fun ω' => (fun t => js _ _ t.1 t.2.1 t.2.2.1) (same0 z hy B B' r r' gy l3 (hg ω'))
  have jt : ∀ ω ω' (t : K), uT0 z B η o2 y w.1 (tv (X1 0)) (fun ω => tv (X2 ω)) ω = uT0 z B' η o2 y w.1 (tv (W1 0)) (fun ω => tv (W2 ω)) (ω' + (0, 0, t • δ)) → st (g ω') = st ω := fun ω ω' t u => by
    obtain ⟨a, -, k1, k2, pr⟩ := shift z hy B' r' d ω' t
    obtain ⟨s1, s2, s3, -⟩ := same0 z hy B B' r r' gy l3 u
    rw [a] at s1 s3; rw [k1] at s1
    obtain ⟨_, c⟩ := js _ _ s1 (s2.trans k2) fun q l => (s3 q l).trans (pr q l); obtain ⟨_, c'⟩ := jg ω'
    exact congrArg (·.2.2) (Option.some.inj (c'.symm.trans c))
  let s := fun ω' => sc N (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D' ω') (ex0 ω'.2.2) o2 (F (g ω')) y
  have si : ∀ ω' (t : K), s (ω' + (0, 0, t • δ)) = s ω' := fun ω' t => by
    obtain ⟨a, ep, -⟩ := shift z hy B' r' d ω' t
    have := l0 (g ω'); simp only [s, sc, a, ep, ← sF, ← jt _ ω' t (hg _)] at this ⊢
    simp only [ip, mul_add, sum_add_distrib, mul_left_comm _ t, ← mul_sum] at this ⊢; rw [this, mul_zero, add_zero]
  refine (U B r).eq ((U B' r').comp (Φ := fun ω' => ω' + (0, 0, s ω' • δ)) fun a c u => by
    have := congrArg s u; simp only [si] at this; simp only [this] at u; exact add_right_cancel u) (fun ω ω' u => ?_) (· = some v)
  obtain ⟨_, c⟩ := jg ω'
  obtain ⟨a, ep, k1, k2, pr⟩ := shift z hy B' r' d ω' (s ω')
  obtain ⟨s1, s2, s3, dd, u0, co⟩ := same0 z hy B B' r r' gy l3 u
  have kF : F (g ω') = F ω := by rw [← sF, jt _ _ _ u, sF]
  rw [a] at s1 s3 dd u0 co; rw [ep] at dd co
  have p3 := pm fun q l => (s3 q l).trans (pr q l)
  have e2 := (R ω).e; have l1 := l0 ω; have a1 := d.2.1
  rw [c, Option.bind_some, sF, s1, k1, s2, k2, p3.1, dd, List.map_congr_left co, m8, m8, p3.2, u0]
  simp only [s, sc, kF] at dd ⊢
  generalize (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D ω) = f, (Z.g.fO N (Z.Y N) Fq Mc Ac Rc D' ω') = f', (ex0 ω.2.2 : ℕ → K) = p, (ex0 ω'.2.2 : ℕ → K) = p', cf (F ω) = lam, folds o2.2.2 o2.2.1.1 = A at *
  generalize ht : (F ω 0 - ip N.L0.nv A (folds o2.2.2 f') - ip N.L0.nv lam p') / (1 - y) = t at *
  replace ht := (div_eq_iff (sub_ne_zero.mpr gy.2.symm)).mp ht
  have k : ∀ (f p : ℕ → K) t, (y - y ^ 2) * (ip N.L0.nv (fun i => lam i - A i) fun i => p i - folds o2.2.2 f i) = (1 - y) * ip N.L0.nv A (folds o2.2.2 f) + y * ip N.L0.nv lam p +
      y * t * ((1 - y) * ip N.L0.nv A (ex0 δ) + y * ip N.L0.nv lam (ex0 δ)) - ip N.L0.nv (fun i => A i + y * (lam i - A i)) (D2 f (fun c => p c + t * ex0 δ c) o2.2.2 y) := fun f p t => by
    simp only [ip, mul_sum, mul_add, ← sum_add_distrib, ← sum_sub_distrib, D2]; exact sum_congr rfl fun _ _ => by ring
  have k0 := k f p 0; simp only [zero_mul, add_zero, mul_zero] at k0
  rw [mul_left_cancel₀ (a := y - y ^ 2) (by rw [pow_two, ← mul_one_sub]; exact mul_ne_zero gy.1 (sub_ne_zero.mpr gy.2.symm)) (k0.trans (Eq.trans (by
    rw [← dd, l1, a1]; linear_combination (1 - 2 * y) * u0 - y * e2 + y * ht) (k f' p' t).symm))]
end Mk
#print axioms Mk.zk
end TowerProofs
