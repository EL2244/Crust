import WrittenTop.UntestedFrontView
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV
open MkT (O2 d1 prw PR slp pinm D2 colT TTests T4' m8 fold_col)
namespace MkG
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell]
variable {P : Slot K} {Z : MkG K Cell P} {N : Core K Msg Cell S} {dX : S → T3 K} {pre : S → IP Msg Cell ((ℕ → Cm K × AV K P.n) × List (AV K P.n))} {Rel : S → (ℕ → T2 K) → Prop} {Y : Pre K Cell} {x : S} {enc : List K → Msg}
  {Fq : Subfield K} {Mc Ac Rc : ℕ → Prop} {JR : Finset ℕ} {p0 : ℕ} {η : N.L0.H} {f p f' p' : ℕ → K} (z : Z.TZ N Y Fq Mc Ac Rc JR p0) {cs : ℕ → Cell} {X1 X2 W1 W2 o1 b1 b1' o2 F F'}
theorem front_run {md} (e : N.L0.pin (cs 1) = some η) (r : Z.RunU N dX pre Y x enc η f p cs X1 X2 o1 b1 o2 F) : play (fx cs) (Z.front N dX pre Y x enc md f p) [] =
    some ([[], pinm N η (PR N η f p)] ++ (X1.map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x f)))) ++ X2.map (·.map (ap (pa N.L0.nv Z.sq p)))) ++ [(m8M N η f p md o2 F).take (N.L0.np - 2)] ++
      [(m8M N η f p md o2 F).drop (N.L0.np - 2)], η, o2) := by
  obtain ⟨st, rfl, d⟩ := r.d
  simp only [front, play_chal, play, play_bind, show fx cs ([] ++ [[]]) = cs 1 from rfl, e, Option.bind_some]
  rw [fx_hist _ _ _ ([] ++ [[]] ++ [pinm N η (PR N η f p)]) _ _ (by rfl) d, Option.bind_some]; rfl
theorem rq_congr {A : Type} {π : Cell → Option K} {a b : List K → List A} : ∀ m rs, (∀ l : List K, l.length < rs.length + m → a l = b l) → rq π a m rs = rq π b m rs
  | 0, _, _ => rfl
  | m + 1, rs, h => by
    rw [rq, rq, h rs (by omega)]; congr 2; funext r; exact rq_congr m _ fun l k => h l (by simp at k; omega)
theorem q2_tr {T0 sl o κ} : Z.q2 N dX Y x T0 f sl o κ = Z.q2 N dX Y x T0 f (fun rs q => if rs.length < 7 then sl rs q else 0) o κ := by
  unfold q2
  exact congrArg _ (funext fun e => congrArg (PT.bind · _) (rq_congr _ _ fun l k => by simp only [if_pos (show l.length < 7 by simpa using k)]))
include z
theorem pairB (hy : Z.PreOK pre Rel Y x enc) (r : Z.RunU N dX pre Y x enc η f p cs X1 X2 o1 b1 o2 F) (r' : Z.RunU N dX pre Y x enc η f' p' cs W1 W2 o1 b1' o2 F') :
    (X1.map List.length = W1.map List.length ∧ TS (Z.I1 N Y) (N.Y.WE Z.fi N.nJ (N.bits f) (N.bits f') ∧ Y.E (fun j => P.val (P.env (dX x) N.nJ (N.bits f) j)) fun j => P.val (P.env (dX x) N.nJ (N.bits f') j)) True X1.flatten W1.flatten) ∧
    (o2.1.1.length = P.n ∧ o2.1.2.length = P.ln ∧ o2.2.2.length = 7 ∧ ∀ i, Mc (i / 128) ∨ Ac (i / 128) → o2.2.1.1 i = 0 ∧ o2.2.1.2 i = 0) ∧ X2.map List.length = W2.map List.length ∧
    TS (List.range' 0 (Z.k4 + 14)) (b1 = b1' ∧ ∀ i, ¬ (Mc (i / 128) ∨ Ac (i / 128)) → f i = f' i) ((∀ i < 2, mle o2.1.1 (P.val (P.fenv (dX x) N.nJ (N.bits f) o2.1.2) i) = mle o2.1.1 (P.val (P.fenv (dX x) N.nJ (N.bits f') o2.1.2) i)) ∧
      (∀ c < 32, sW N.nJ o2.2.1.2 (fun i => N.cd (f i)) c = sW N.nJ o2.2.1.2 (fun i => N.cd (f' i)) c) ∧ ∀ rs : List K, rs.length < 7 → ∀ q < N.L0.np, slp N η (PR N η f p) rs q = slp N η (PR N η f' p') rs q) X2.flatten W2.flatten := by
  have rc := r.c; have rc' := r'.c; rw [q2_tr] at rc rc'
  rcases q1_sy (N := N) (dX := dX) hy (W := N.bits f) (W' := N.bits f') cs [[], []] [[], []] rfl with y | ⟨_, _, _, _, a, a', l, l', ⟨-, so⟩, t⟩
  · cases r.a.symm.trans y.1
  cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (r.a.symm.trans a))); cases r.a.symm.trans a
  cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (r'.a.symm.trans a')))
  rcases q2_sy z so cs ([[], []] ++ X1) ([[], []] ++ W1) (by simp [l]) with y | ⟨_, _, _, _, c, c', _, k, ⟨-, u⟩, t'⟩
  · cases rc.symm.trans y.1
  cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (rc.symm.trans c))); cases rc.symm.trans c
  cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (rc'.symm.trans c')))
  exact ⟨⟨l'.2, t⟩, u.2, k.2, t'.mono (fun e => ⟨by rw [e.1], e.2⟩) fun e => ⟨e.1, e.2.1, fun rs q l => by split_ifs with k; exacts [e.2.2 rs k q l, rfl]⟩⟩
variable {ε : ℝ} (h : Z.OK N pre Rel ε ∧ Z.PreOK pre Rel Y x enc) (hd : ∀ m, N.dK (enc m) = (m.getD · 0)) (H : ∀ g U, AL enc g (Y.q U) (pre x))
include h hd H
theorem front_ex {md t o} (a : play (fx cs) (Z.front N dX pre Y x enc md f p) [] = some (t, η, o)) :
    N.L0.pin (cs 1) = some η ∧ ∃ X1 X2 o1 b1 F, Z.RunU N dX pre Y x enc η f p cs X1 X2 o1 b1 o F ∧ t.length = X1.length + X2.length + 4 := by
  cases e : N.L0.pin (cs 1) with | none => simp [front, play_chal, show fx cs [[]] = cs 1 from rfl, e] at a | some η' => ?_
  obtain ⟨X1, X2, o1, b1, o2, F, r⟩ := run_exU (η := η') (f := f) (p := p) (cs := cs) z h hd H fun k => by
    simp only [front, play_chal, play, play_bind, show fx cs ([] ++ [[]]) = cs 1 from rfl, e, Option.bind_some, Option.bind_eq_some_iff] at a
    obtain ⟨⟨_, _⟩, a, -⟩ := a
    obtain ⟨_, rfl⟩ := play_pre _ _ _ _ a
    cases k.symm.trans (fx_hist _ _ _ [[], []] _ _ (by rfl) a)
  rw [front_run e r] at a; cases a
  exact ⟨rfl, _, _, _, _, _, r, by simp; omega⟩
theorem core {D D'} (B : Z.BdA N dX Y x Fq p0 D) (B' : Z.BdA N dX Y x Fq p0 D') (e : N.L0.pin (cs 1) = some η) (r0 : Z.RunU N dX pre Y x enc η f p cs X1 X2 o1 b1 o2 F)
    (g0 : eqT o2.1.1 p0 ≠ 0) (g2 : TTests Fq JR o2) {y w} (gy : y ≠ 0 ∧ y ≠ 1) (g4 : T4L N Fq Mc η w) (φ : _ → Prop) :
    let tup := fun D (ω : Z.Om N Y Fq) => (play (fx cs) (Z.front N dX pre Y x enc (some y) (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω.2.2)) [], D2 (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω.2.2) o2.2.2 y,
      fun a => if a ∈ w then some (colA N Fq (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω.2.2) a) else none)
    (pr fun ω => φ (tup D ω)) = pr fun ω => φ (tup D' ω) := by
  choose X1 X2 b F r using fun D (B : Z.BdA N dX Y x Fq p0 D) (ω : Z.Om N Y Fq) => run_syncU (f := Z.fO N Y Fq Mc Ac Rc D ω) z h hd H r0 (ex0 ω.2.2)
  simp only [front_run e (r _ B _), front_run e (r _ B' _)]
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
  refine (U D B).eq (U D' B') (fun ω ω' u => ?_) φ
  simp only [uTU, Prod.mk.injEq, true_and, funext_iff, Subtype.mk.injEq] at u
  obtain ⟨⟨⟨⟨⟨⟨u1, u2⟩, u3, u0⟩, u4⟩, u5⟩, u6⟩, u7⟩ := u
  have k1 := w1 D B D' B' ω ω' u1
  have R := r D B ω; have R' := r D' B' ω'
  have sp : ∀ D (B : Z.BdA N dX Y x Fq p0 D) ω c, ¬ c < N.L0.c.k → D2 (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω.2.2) o2.2.2 y c = 0 := fun D B ω c n => by
    rw [D2, folds7 l3, sum_eq_zero fun ρ m => ?_, ex0, dif_neg n]; simp
    have := mem_range.mp m
    rw [fO, (B.mem _ _).2 (by omega), if_neg fun a => by have := (z.cols _).1 a; omega]; simp
  have dd : D2 (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω.2.2) o2.2.2 y = D2 (Z.fO N Y Fq Mc Ac Rc D' ω') (ex0 ω'.2.2) o2.2.2 y := funext fun c => by
    by_cases a : c < N.L0.c.k; swap; rw [sp D B _ _ a, sp D' B' _ _ a]
    by_cases k : Ac c; exacts [u5 ⟨⟨c, a⟩, k⟩, u7 ⟨⟨c, a⟩, k⟩]
  generalize Z.fO N Y Fq Mc Ac Rc D ω = f, Z.fO N Y Fq Mc Ac Rc D' ω' = f', (ex0 ω.2.2 : ℕ → K) = p, (ex0 ω'.2.2 : ℕ → K) = p' at *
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
  have t := (pairU z h.2 R R').2.2
  have k2 := map_eq t.1 (pads_eq (e := pa N.L0.nv Z.sq p) (e' := pa N.L0.nv Z.sq p') t.2 (t.2.2.2.2 ⟨fun i l => u2 ⟨i, l⟩, fun c l => u3 ⟨c, l⟩, sl⟩) fun j => by simpa [tv] using u4 ⟨j, by simpa using j.2⟩)
  have kF : F D B ω = F D' B' ω' := by
    obtain ⟨s, a, c⟩ := R.d; obtain ⟨s', a', c'⟩ := R'.d
    unfold JJoinU at c c'; rw [pm] at c
    rw [← a, ← a', show s = s' from join_det _ _ _ _ _ _ _ c c' (by rw [k1, k2])]
  simp only [m8M, Option.elim]
  rw [k1, k2, pm, dd, u0, kF, vec_congr (sl _)]
  refine Prod.ext rfl (Prod.ext rfl (funext fun a => ?_))
  dsimp only; split_ifs with m; swap; rfl
  have : ∀ ρ < 128, (N.L0.c.enc a fun I => f (ρ + 128 * I)) = N.L0.c.enc a fun I => f' (ρ + 128 * I) := fun ρ l => (u6 ⟨ρ, l⟩).1 ⟨a, m⟩
  refine congrArg some (Prod.ext (funext fun ρ => by simp only [colA, this ρ ρ.2]) ?_)
  simp only [colA, Code.enc, mul_comm _ (N.L0.c.gen _ _)] at this ⊢; rw [pp _ _ this]
end MkG
end TowerProofs
