import TowerZeroKnowledge.MaskedTopUniformView
/-! Perfect witness independence of the masked top (with fingerprint, any number of clients) against every strategy. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell]
theorem Unif.eq {Ω Ω' Θ V : Type} [Fintype Ω] [Fintype Ω'] [Fintype Θ] [Nonempty Ω] [Nonempty Ω'] {u : Ω → Θ} {u' : Ω' → Θ} (h : Unif u) (h' : Unif u') {a : Ω → V} {b : Ω' → V}
    (e : ∀ ω ω', u ω = u' ω' → a ω = b ω') (p : V → Prop) : (TowerProofs.pr fun ω => p (a ω)) = TowerProofs.pr fun ω => p (b ω) := by
  have s : ∀ {Ω : Type} [Fintype Ω] [Nonempty Ω] {u : Ω → Θ}, Unif u → Function.Surjective u := fun {Ω} _ _ u h τ => by
    by_contra n; push Not at n
    have := h τ; rw [filter_eq_empty_iff.mpr fun y _ => n y, card_empty, zero_mul] at this; exact Fintype.card_pos.ne this
  choose g hg using s h'
  rw [show (fun ω => p (a ω)) = fun ω => p (b (g (u ω))) from funext fun ω => by rw [e ω (g (u ω)) (hg _).symm], h.pr fun τ => p (b (g τ)), ← h'.pr]
  refine congrArg TowerProofs.pr (funext fun ω => ?_)
  obtain ⟨y, k⟩ := s h (u' ω); rw [← e y _ (k.trans (hg _).symm), e y ω k]
theorem pads_eq {e e' : ℕ → K} {x y : List (Tg K)} {L E1 E2} (t : TS L E1 E2 x y) (c : x.filter (·.1.isNone) = y.filter (·.1.isNone))
    (h : ∀ j : Fin L.length, ((x.filter (·.1.isSome)).map (·.2)).getD j 0 + e L[j] = ((y.filter (·.1.isSome)).map (·.2)).getD j 0 + e' L[j]) : x.map (ap e) = y.map (ap e') := by
  have ly : y.filterMap (·.1) = L := by rw [← t.2.1]; have := congrArg (·.filterMap id) t.1; simpa [List.filterMap_map] using this.symm
  have n : ∀ x : List (Tg K), (x.filter (·.1.isSome)).length = (x.filterMap (·.1)).length := fun x => by induction x with | nil => rfl | cons a x ih => obtain ⟨_ | _, _⟩ := a <;> simp [ih]
  have nx := n x; have ny := n y
  refine TS.eq t.1 ?_ c
  rw [pads_get, pads_get, t.2.1, ly] at *
  refine List.ext_getElem (by simp [nx, ny]) fun j a b => ?_
  have l : j < L.length := by simp at a; omega
  simpa [List.getD, nx, ny, l] using h ⟨j, l⟩
theorem map_eq {g g' : Tg K → K} {X Y : List (List (Tg K))} (l : X.map List.length = Y.map List.length) (e : X.flatten.map g = Y.flatten.map g') : X.map (·.map g) = Y.map (·.map g') :=
  List.eq_iff_flatten_eq.mpr ⟨by rw [← List.map_flatten, ← List.map_flatten, e], by simpa [Function.comp_def] using l⟩
namespace MkT
variable {P : Slot K} {Z : MkT K Cell P} {N : Core K Msg Cell S} {dX : S → T3 K} {dL : S → ℕ → K × K} {x : S} {enc : List K → Msg} {Fq : Subfield K} {Mc Ac Rc : ℕ → Prop} {JR : Finset ℕ} {p0 : ℕ}
  {η : N.L0.H} {f p f' p' : ℕ → K} (z : Z.TZ N Fq Mc Ac Rc JR p0) {cs : ℕ → Cell} {X1 X2 Y1 Y2 o1 b1 b1' o2 F F'}
theorem view_run (e : N.L0.pin (cs 1) = some η) (r : Z.Run N dX dL x enc p0 η f p cs X1 X2 o1 b1 o2 F) : view (fx cs) (Z.prover N dX dL x enc Fq Mc JR p0 f p) =
    if TTests Fq JR o2 then (N.L0.fch (cs (X1.length + X2.length + 4))).bind fun y => if y ≠ 0 ∧ y ≠ 1 then (N.L0.qch (cs (X1.length + X2.length + 6))).bind fun w => if T4' N Fq Mc η w.1 then
      some ([[], pinm N η (PR N η f p)] ++ (X1.map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x f)))) ++ X2.map (·.map (ap (pa N.L0.nv Z.sq p)))) ++ [m8 N η f p o2 F] ++ [[]] ++
        [vec N.L0.c.k (D2 f p o2.2.2 y)] ++ [[]] ++ [((N.L0.ps w.1).map fun a => colT N f p a.1).flatten]) else none else none else none := by
  obtain ⟨st, rfl, d⟩ := r.d
  simp only [view, prover, play_chal, play, play_bind, show fx cs ([] ++ [[]]) = cs 1 from rfl, e, Option.bind_some]
  rw [fx_hist _ _ _ ([] ++ [[]] ++ [pinm N η (PR N η f p)]) _ _ (by rfl) d, Option.bind_some, check]
  split_ifs; swap; rfl
  rw [play, play_chal, show fx cs _ = cs (X1.length + X2.length + 4) from congrArg cs (by simp; omega)]
  cases N.L0.fch _ with | none => rfl | some y => ?_
  simp only [Option.bind_some, check]; split_ifs; swap; rfl
  rw [play, play_chal, show fx cs _ = cs (X1.length + X2.length + 6) from congrArg cs (by simp; omega)]
  cases N.L0.qch _ with | none => rfl | some w => ?_
  simp only [Option.bind_some]; split_ifs <;> rfl
include z
theorem pair (r : Z.Run N dX dL x enc p0 η f p cs X1 X2 o1 b1 o2 F) (r' : Z.Run N dX dL x enc p0 η f' p' cs Y1 Y2 o1 b1' o2 F') :
    (X1.map List.length = Y1.map List.length ∧ TS (Z.I1 N) (N.Y.WE Z.fi N.nJ (N.bits f) (N.bits f') ∧ ∀ J < 2 ^ (P.ln + Z.lb), P.pair (dX x) N.nJ (N.bits f) Z.a Z.lb J = P.pair (dX x) N.nJ (N.bits f') Z.a Z.lb J) True X1.flatten Y1.flatten) ∧
    (eqT o2.1.1 p0 ≠ 0 ∧ o2.1.1.length = P.n ∧ o2.1.2.length = P.ln ∧ o2.2.2.length = 7 ∧ ∀ i, Mc (i / 128) ∨ Ac (i / 128) → o2.2.1.1 i = 0 ∧ o2.2.1.2 i = 0) ∧ X2.map List.length = Y2.map List.length ∧
    TS (List.range' 0 (Z.k4 + 14)) (b1 = b1' ∧ ∀ i, ¬ (Mc (i / 128) ∨ Ac (i / 128)) → f i = f' i) ((∀ i < 2, mle o2.1.1 (P.val (P.fenv (dX x) N.nJ (N.bits f) o2.1.2) i) = mle o2.1.1 (P.val (P.fenv (dX x) N.nJ (N.bits f') o2.1.2) i)) ∧
      (∀ c < 32, sW N.nJ o2.2.1.2 (fun i => N.cd (f i)) c = sW N.nJ o2.2.1.2 (fun i => N.cd (f' i)) c) ∧ ∀ rs, ∀ q < N.L0.np, slp N η (PR N η f p) rs q = slp N η (PR N η f' p') rs q) X2.flatten Y2.flatten := by
  rcases q1_sy (Z := Z) (N := N) (dX := dX) (x := x) (W := N.bits f) (W' := N.bits f') cs [[], []] [[], []] rfl with y | ⟨_, _, _, _, a, a', l, l', ⟨-, so⟩, t⟩
  · cases r.a.symm.trans y.1
  cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (r.a.symm.trans a))); cases r.a.symm.trans a
  cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (r'.a.symm.trans a')))
  rcases q2_sy z so cs ([[], []] ++ X1) ([[], []] ++ Y1) (by simp [l]) with y | ⟨_, _, _, _, c, c', _, k, ⟨-, u⟩, t'⟩
  · cases r.c.symm.trans y.1
  cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (r.c.symm.trans c))); cases r.c.symm.trans c
  cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (r'.c.symm.trans c')))
  exact ⟨⟨l'.2, t⟩, u, k.2, t'.mono (fun e => ⟨by rw [e.1], e.2⟩) id⟩
variable {ε : ℝ} (h : Z.OK N ε) (hd : ∀ m, N.dK (enc m) = (m.getD · 0))
include h hd
theorem hide {D D'} (B : Z.Bd N dX dL x Fq p0 D) (B' : Z.Bd N dX dL x Fq p0 D') (St v) :
    (pr fun ω : Z.Om N Fq => view St (Z.prover N dX dL x enc Fq Mc JR p0 (Z.fO N Fq Mc Ac Rc D ω) (ex0 ω.2.2)) = some v) =
      pr fun ω : Z.Om N Fq => view St (Z.prover N dX dL x enc Fq Mc JR p0 (Z.fO N Fq Mc Ac Rc D' ω) (ex0 ω.2.2)) = some v := by
  simp only [view_fx St]
  generalize (fun n => St (v.take n)) = cs
  cases e : N.L0.pin (cs 1) with | none => simp [view, prover, play_chal, show fx cs [[]] = cs 1 from rfl, e] | some η => ?_
  by_cases n : ∃ f p X1 X2 o1 b1 o2 F, Z.Run N dX dL x enc p0 η f p cs X1 X2 o1 b1 o2 F
  swap
  · have : ∀ f p, Z.Hon N dX dL x f → view (fx cs) (Z.prover N dX dL x enc Fq Mc JR p0 f p) ≠ some v := fun f p H y => n ⟨f, p, run_ex z h hd H fun k => by
      simp only [view, prover, play_chal, play, play_bind, show fx cs ([] ++ [[]]) = cs 1 from rfl, e, Option.bind_some, Option.map_eq_some_iff, Option.bind_eq_some_iff] at y
      obtain ⟨_, ⟨⟨_, _⟩, a, -⟩, -⟩ := y
      obtain ⟨_, rfl⟩ := play_pre _ _ _ _ a
      cases k.symm.trans (fx_hist _ _ _ [[], []] _ _ (by rfl) a)⟩
    rw [pr_false fun ω => this _ _ (fO_hon z B ω), pr_false fun ω => this _ _ (fO_hon z B' ω)]
  obtain ⟨f0, q0, U1, U2, o1, b0, o2, F0, r0⟩ := n
  choose X1 X2 b F r using fun D (B : Z.Bd N dX dL x Fq p0 D) (ω : Z.Om N Fq) => run_sync z h hd (fO_hon z B ω) r0 (ex0 ω.2.2)
  have ln : ∀ D B ω, (X1 D B ω).length + (X2 D B ω).length = U1.length + U2.length := fun D B ω => by
    have := pair z (r D B ω) r0; have a := congrArg List.length this.1.1; have b := congrArg List.length this.2.2.1; simp at a b; omega
  simp only [view_run e (r _ B _), view_run e (r _ B' _), ln]
  split_ifs with g2; swap; rfl
  cases N.L0.fch _ with | none => rfl | some y => ?_
  simp only [Option.bind_some]; split_ifs with gy; swap; rfl
  cases N.L0.qch _ with | none => rfl | some w => ?_
  simp only [Option.bind_some]; split_ifs with g4; swap; rfl
  obtain ⟨-, ⟨g0, l1, l2, l3, so⟩, -⟩ := pair z r0 r0
  let tv := fun x : List (List (Tg K)) => (((x.flatten.filter (·.1.isSome)).map (·.2)).getD · 0)
  have d1e : ∀ D ω, d1 (P := P) N dX x (Z.fO N Fq Mc Ac Rc D ω) = d1 (P := P) N dX x (D ω.1) := fun D ω => by unfold d1; rw [(fO_env z ω).1]
  have x1 : ∀ D B ω, tv (X1 D B ω) = tv (X1 D B 0) := fun D B ω => by
    simp only [tv, (pair z (r D B ω) (r D B 0)).1.2.2.2.1 ⟨fun l I => by rw [(fO_env (dX := dX) (x := x) z _).2, (fO_env (dX := dX) (x := x) z _).2, (B.fix _ _).1], by
      have := (B.fix ω.1 (0 : Z.Om N Fq).1).2; unfold Slot.pair at this ⊢; rwa [(fO_env z _).1, (fO_env z _).1]⟩]
  have w1 : ∀ D B D' B' ω ω', (∀ j, tv (X1 D B 0) j.1 + ω.1.1 j = tv (X1 D' B' 0) j.1 + ω'.1.1 j) → (X1 D B ω).map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x (Z.fO N Fq Mc Ac Rc D ω))))) =
      (X1 D' B' ω').map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x (Z.fO N Fq Mc Ac Rc D' ω'))))) := fun D B D' B' ω ω' u => by
    have := (pair z (r D B ω) (r D' B' ω')).1
    exact map_eq this.1 (pads_eq this.2 (this.2.2.2.2 trivial) fun j => by rw [d1e, d1e, B.pad, B'.pad]; have := u j; rwa [← x1 D B ω, ← x1 D' B' ω'] at this)
  have U : ∀ D B, Unif (uT z B η o2 y w.1 (tv (X1 D B 0)) fun ω => tv (X2 D B ω)) := fun D B => uni z B g0 ⟨l1, l2, l3⟩ so g2 gy g4 fun ω ω' a c => by
    simp only [tv, (pair z (r D B ω) (r D B ω')).2.2.2.2.2.1 ⟨join_det _ _ _ _ _ _ _ (r D B ω).b (r D B ω').b (by rw [w1 D B D B ω ω' fun j => by rw [a]]), c⟩]
  refine (U D B).eq (U D' B') (fun ω ω' u => ?_) (· = some v)
  simp only [uT, Prod.mk.injEq, true_and, funext_iff, Subtype.mk.injEq] at u
  obtain ⟨⟨⟨⟨⟨⟨u1, u2⟩, u3, u0⟩, u4⟩, u5⟩, u6⟩, u7⟩ := u
  have k1 := w1 D B D' B' ω ω' u1
  have R := r D B ω; have R' := r D' B' ω'
  have sp : ∀ D (B : Z.Bd N dX dL x Fq p0 D) ω c, ¬ c < N.L0.c.k → D2 (Z.fO N Fq Mc Ac Rc D ω) (ex0 ω.2.2) o2.2.2 y c = 0 := fun D B ω c n => by
    rw [D2, folds7 l3, sum_eq_zero fun ρ m => ?_, ex0, dif_neg n]; simp
    have := mem_range.mp m
    rw [fO, (B.mem _ _).2 (by omega), if_neg fun a => by have := (z.cols _).1 a; omega]; simp
  have dd : D2 (Z.fO N Fq Mc Ac Rc D ω) (ex0 ω.2.2) o2.2.2 y = D2 (Z.fO N Fq Mc Ac Rc D' ω') (ex0 ω'.2.2) o2.2.2 y := funext fun c => by
    by_cases a : c < N.L0.c.k; swap; rw [sp D B _ _ a, sp D' B' _ _ a]
    by_cases k : Ac c; exacts [u5 ⟨⟨c, a⟩, k⟩, u7 ⟨⟨c, a⟩, k⟩]
  generalize Z.fO N Fq Mc Ac Rc D ω = f, Z.fO N Fq Mc Ac Rc D' ω' = f', (ex0 ω.2.2 : ℕ → K) = p, (ex0 ω'.2.2 : ℕ → K) = p' at *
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
  have sl : ∀ rs, ∀ q < N.L0.np, slp N η (PR N η f p) rs q = slp N η (PR N η f' p') rs q := fun rs q l => by unfold slp; rw [pr q l]
  have pm : pinm N η (PR N η f p) = pinm N η (PR N η f' p') := by unfold pinm; rw [vec_congr (sl []), vec_congr fun q l => by rw [pr q l]]
  have t := (pair z R R').2.2
  have k2 := map_eq t.1 (pads_eq (e := pa N.L0.nv Z.sq p) (e' := pa N.L0.nv Z.sq p') t.2 (t.2.2.2.2 ⟨fun i l => u2 ⟨i, l⟩, fun c l => u3 ⟨c, l⟩, sl⟩) fun j => by simpa [tv] using u4 ⟨j, by simpa using j.2⟩)
  have kF : F D B ω = F D' B' ω' := by
    obtain ⟨s, a, c⟩ := R.d; obtain ⟨s', a', c'⟩ := R'.d
    unfold JJoin at c c'; rw [pm] at c
    rw [← a, ← a', show s = s' from join_det _ _ _ _ _ _ _ c c' (by rw [k1, k2])]
  have e1 := R.e; have e2 := R'.e
  rw [k1, k2, pm, dd, m8, m8, u0, vec_congr (sl _), List.map_congr_left (g := fun a : Fin N.L0.c.n => colT N f' p' a.1) fun a m => ?_]
  · rw [← kF] at e2 ⊢; generalize cf (F D B ω) = lam at *
    have k : ∀ f p : ℕ → K, (y - y ^ 2) * (ip N.L0.nv (fun i => lam i - folds o2.2.2 o2.2.1.1 i) fun i => p i - folds o2.2.2 f i) = (1 - y) * ip N.L0.nv (folds o2.2.2 o2.2.1.1) (folds o2.2.2 f) + y * ip N.L0.nv lam p -
        ip N.L0.nv (fun i => folds o2.2.2 o2.2.1.1 i + y * (lam i - folds o2.2.2 o2.2.1.1 i)) (D2 f p o2.2.2 y) := fun f p => by
      simp only [ip, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, D2]; exact sum_congr rfl fun _ _ => by ring
    rw [mul_left_cancel₀ (a := y - y ^ 2) (by rw [pow_two, ← mul_one_sub]; exact mul_ne_zero gy.1 (sub_ne_zero.mpr gy.2.symm)) ((k f p).trans (Eq.trans (by rw [dd]; linear_combination (1 - 2 * y) * u0 + y * (e2 - e1)) (k f' p').symm))]
  · have : ∀ ρ < 128, (N.L0.c.enc a fun I => f (ρ + 128 * I)) = N.L0.c.enc a fun I => f' (ρ + 128 * I) := fun ρ l => (u6 ⟨ρ, l⟩).1 ⟨a, m⟩
    unfold colT; rw [vec_congr this]
    simp only [Code.enc, mul_comm _ (N.L0.c.gen _ _)] at this ⊢; rw [pp _ _ this]
end MkT
#print axioms MkT.hide
end TowerProofs
