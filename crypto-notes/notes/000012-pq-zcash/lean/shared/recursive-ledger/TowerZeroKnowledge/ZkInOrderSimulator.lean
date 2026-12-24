import TowerZeroKnowledge.ZkPartialRuns
/-! The in-order simulator of the masked top: the prover on any fixed table that meets the rows, with the row P moved after the last fold coin. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV
open MkT (O2 d1 prw PR slp pinm D2 colT TTests T4' m8 fold_col)
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell]
def tv (x : List (List (Tg K))) (j : ℕ) : K := ((x.flatten.filter (·.1.isSome)).map (·.2)).getD j 0
namespace MkG
variable {P : Slot K} (Z : MkG K Cell P) (N : Core K Msg Cell S) (dX : S → T3 K) (pre : S → IP Msg Cell ((ℕ → Cm K × AV K P.n) × List (AV K P.n))) (Y : Pre K Cell) (x : S) (enc : List K → Msg)
  (Fq : Subfield K) (Mc Ac Rc : ℕ → Prop) (JR : Finset ℕ) (p0 : ℕ) (η : N.L0.H) (f p : ℕ → K)
def Dl (o : O2 K) (δ : Fin N.L0.c.k → K) : Prop := (∀ c, δ c ≠ 0 → ¬ Ac c) ∧ ip N.L0.nv (folds o.2.2 o.2.1.1) (ex0 δ) = 1 ∧ ∀ q < N.L0.np, prw N η q (ex0 δ) = 0
noncomputable def sc (o : O2 K) (F : Val K) (y : K) : K := (F 0 - ip N.L0.nv (folds o.2.2 o.2.1.1) (folds o.2.2 f) - ip N.L0.nv (cf F) p) / (1 - y)
/-- the direction solves a linear system in the coins; the step is the error of the claim -/
noncomputable def p2 (o : O2 K) (F : Val K) (y : K) (c : ℕ) : K := p c + sc N f p o F y * ex0 (epsilon (Dl N Ac η o)) c
noncomputable def simul : PT K Cell Unit := chal N.L0.pin fun η => .send (pinm N η (PR N η f p)) <| (Z.JJoin N dX pre Y x enc p0 η f p).bind fun o => check (TTests Fq JR o.1) <|
  .send (m8 N η f p o.1 o.2.2.2.1) <| chal N.L0.fch fun z => check (z ≠ 0 ∧ z ≠ 1) <| .send (vec N.L0.c.k (D2 f (p2 N Ac η f p o.1 o.2.2.2.1 z) o.1.2.2 z)) <| chal N.L0.qch fun w => check (T4' N Fq Mc η w.1) <|
  .send ((N.L0.ps w.1).map fun a => colT N f (p2 N Ac η f p o.1 o.2.2.2.1 z) a.1).flatten (.ret ())
variable {Z N dX pre Y x enc Fq Mc Ac Rc JR p0 η f p} {Rel R1 R2 : S → (ℕ → T2 K) → Prop} {cs : ℕ → Cell} {o1 : O1 K} {o2 : O2 K}
theorem j_none {β} {k : _ → PT K Cell β} {m} (n : play (fx cs) (Z.JJoin N dX pre Y x enc p0 η f p) [[], []] = none) : play (fx cs) ((Z.JJoin N dX pre Y x enc p0 η f p).bind k) ([] ++ [[]] ++ [m]) = none := by
  rw [play_bind]
  cases a : play (fx cs) _ ([] ++ [[]] ++ [m]) with | none => rfl | some u => ?_
  obtain ⟨_, _⟩ := u; obtain ⟨_, rfl⟩ := play_pre _ _ _ _ a
  cases n.symm.trans (fx_hist _ _ _ [[], []] _ _ (by rfl) a)
theorem view_sim {X1 X2 b1} (e : N.L0.pin (cs 1) = some η) (r : Z.R0 N dX pre Y x enc p0 η f p cs X1 X2 o1 b1 o2) : view (fx cs) (Z.simul N dX pre Y x enc Fq Mc Ac JR p0 f p) =
    (play (fx cs) (Z.JJoin N dX pre Y x enc p0 η f p) [[], []]).bind fun o => if TTests Fq JR o2 then (N.L0.fch (cs (X1.length + X2.length + 4))).bind fun y => if y ≠ 0 ∧ y ≠ 1 then (N.L0.qch (cs (X1.length + X2.length + 6))).bind fun w => if T4' N Fq Mc η w.1 then
      some ([[], pinm N η (PR N η f p)] ++ (X1.map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x f)))) ++ X2.map (·.map (ap (pa N.L0.nv Z.sq p)))) ++ [m8 N η f p o2 o.2.2.2.2.1] ++ [[]] ++
        [vec N.L0.c.k (D2 f (p2 N Ac η f p o2 o.2.2.2.2.1 y) o2.2.2 y)] ++ [[]] ++ [((N.L0.ps w.1).map fun a => colT N f (p2 N Ac η f p o2 o.2.2.2.2.1 y) a.1).flatten]) else none else none else none := by
  simp only [view, simul, play_chal, play, show fx cs ([] ++ [[]]) = cs 1 from rfl, e, Option.bind_some]
  cases d : play (fx cs) (Z.JJoin N dX pre Y x enc p0 η f p) [[], []] with | none => rw [j_none d]; rfl | some o => ?_
  obtain ⟨_, _, st⟩ := o; cases (join_fst _ _ _ _ _ d).symm.trans r.pl
  rw [play_bind, fx_hist _ _ _ ([] ++ [[]] ++ [pinm N η (PR N η f p)]) _ _ (by rfl) d, Option.bind_some, Option.bind_some, check]
  split_ifs; swap; rfl
  rw [play, play_chal, show fx cs _ = cs (X1.length + X2.length + 4) from congrArg cs (by simp; omega)]
  cases N.L0.fch _ with | none => rfl | some y => ?_
  simp only [Option.bind_some, check]; split_ifs; swap; rfl
  rw [play, play_chal, show fx cs _ = cs (X1.length + X2.length + 6) from congrArg cs (by simp; omega)]
  cases N.L0.qch _ with | none => rfl | some w => ?_
  simp only [Option.bind_some]; split_ifs <;> rfl
variable (z : Z.TZ N Y Fq Mc Ac Rc JR p0) (hy : Z.PreOK pre Rel Y x enc) {D D'} (B : Z.Bd N dX R1 Y x Fq p0 D) (B' : Z.Bd N dX R2 Y x Fq p0 D') {X1 X2 W1 W2 : Z.Om N Y Fq → List (List (Tg K))} {b b' : Z.Om N Y Fq → B1 K P.n}
  (r : ∀ ω, Z.R0 N dX pre Y x enc p0 η (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω.2.2) cs (X1 ω) (X2 ω) o1 (b ω) o2) (r' : ∀ ω, Z.R0 N dX pre Y x enc p0 η (Z.fO N Y Fq Mc Ac Rc D' ω) (ex0 ω.2.2) cs (W1 ω) (W2 ω) o1 (b' ω) o2)
include z
theorem d1e (D ω) : d1 (P := P) N dX x (Z.fO N Y Fq Mc Ac Rc D ω) = d1 (P := P) N dX x (D ω.1) := by unfold d1; rw [(fO_env z ω).1]
theorem dl_ex (so : ∀ i, Mc (i / 128) ∨ Ac (i / 128) → o2.2.1.1 i = 0 ∧ o2.2.1.2 i = 0) (l3 : o2.2.2.length = 7) (g2 : TTests Fq JR o2) {w} (g4 : T4' N Fq Mc η w) : ∃ δ, Dl N Ac η o2 δ := by
  obtain ⟨T, sT, -, e⟩ := g2.1 0 1
  obtain ⟨i, m, n⟩ := exists_ne_zero_of_sum_ne_zero (e ▸ one_ne_zero)
  have a0 : ∀ c, Mc c ∨ Ac c → folds o2.2.2 o2.2.1.1 c = 0 := fun c y => by
    rw [folds7 l3]; exact sum_eq_zero fun ρ l => by have := mem_range.mp l; rw [(so _ (by rwa [show (ρ + 128 * c) / 128 = c by omega])).1, mul_zero]
  replace n := left_ne_zero_of_mul n
  have ik := (z.cols _).1 (.inr (.inr (z.jr i (sT m))))
  generalize i / 128 = c at *
  obtain ⟨g, sg, -, e2⟩ := g4 0 fun q => -prw N η q (pt1 c (folds o2.2.2 o2.2.1.1 c)⁻¹)
  have ex : ex0 (fun a : Fin N.L0.c.k => pt1 c (folds o2.2.2 o2.2.1.1 c)⁻¹ a + g a) = fun a => pt1 c (folds o2.2.2 o2.2.1.1 c)⁻¹ a + g a := funext fun a => by
    unfold ex0; split_ifs with l; rfl
    rw [pt1, if_neg (by omega), show g a = 0 by by_contra y; exact l ((z.cols _).1 (.inl (sg a y)))]; simp
  refine ⟨fun a => pt1 c (folds o2.2.2 o2.2.1.1 c)⁻¹ a + g a, fun a y k => y ?_, ?_, fun q l => ?_⟩
  · beta_reduce; rw [pt1, if_neg (by rintro rfl; exact n (a0 _ (.inr k))), show g a = 0 by by_contra y; exact (z.cols _).2 ⟨sg a y, k⟩]; simp
  · simp only [ex, ip, mul_add, sum_add_distrib]
    rw [sum_eq_zero (f := fun a => _ * (g a : K)) fun a _ => by by_cases y : g a = 0; exacts [by simp [y], by rw [a0 a (.inl (sg a y)), zero_mul]]]
    simp [pt1, n, ik.trans_le z.k.2.2.1]
  · have := e2 q l; rw [ex]; simp only [prw, mle, mle_add] at this ⊢; rw [this, add_neg_cancel]
include hy B r
theorem x1 (ω) : tv (X1 ω) = tv (X1 0) := funext fun j => by
  simp only [tv, (pairRel z hy (r ω) (r 0)).1.2.2.2.1 ⟨fun l I => by rw [(fO_env (dX := dX) (x := x) z _).2, (fO_env (dX := dX) (x := x) z _).2, (B.fix _ _).1], by
    have := (B.fix ω.1 (0 : Z.Om N Y Fq).1).2; rwa [(fO_env z _).1, (fO_env z _).1]⟩]
/-- moving the row P off the pads with zero pins changes no word up to fold 7 -/
theorem shift {δ} (d : Dl N Ac η o2 δ) (ω) (t : K) : let ω' := ω + (0, 0, t • δ); (Z.fO N Y Fq Mc Ac Rc D ω') = (Z.fO N Y Fq Mc Ac Rc D ω) ∧ (ex0 ω'.2.2 = fun c => ex0 ω.2.2 c + t * ex0 δ c) ∧ X1 ω' = X1 ω ∧
    (X2 ω').map (·.map (ap (pa N.L0.nv Z.sq (ex0 ω'.2.2)))) = (X2 ω).map (·.map (ap (pa N.L0.nv Z.sq (ex0 ω.2.2)))) ∧ ∀ q < N.L0.np, PR N η (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω'.2.2) q = PR N η (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω.2.2) q := by
  intro ω'
  have e : (Z.fO N Y Fq Mc Ac Rc D ω') = (Z.fO N Y Fq Mc Ac Rc D ω) := funext fun i => by simp [fO, ω']
  have ep : ex0 ω'.2.2 = fun c => ex0 ω.2.2 c + t * ex0 δ c := funext fun c => by unfold ex0; split_ifs <;> simp [ω']
  have pr : ∀ q < N.L0.np, PR N η (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω'.2.2) q = PR N η (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω.2.2) q := fun q l => funext fun ρ => by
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
theorem w1' {ω ω'} (u : ∀ j, tv (X1 0) j.1 + ω.1.1 j = tv (W1 0) j.1 + ω'.1.1 j) : (X1 ω).map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x (Z.fO N Y Fq Mc Ac Rc D ω))))) = (W1 ω').map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x (Z.fO N Y Fq Mc Ac Rc D' ω'))))) := by
  have := (pairRel z hy (r ω) (r' ω')).1
  exact map_eq this.1 (pads_eq this.2 (this.2.2.2.2 trivial) fun j => by rw [d1e z, d1e z, B.pad, B'.pad]; have := u j; rwa [← x1 z hy B r ω, ← x1 z hy B' r' ω'] at this)
theorem same0 {y w ω ω'} (gy : y ≠ 0 ∧ y ≠ 1) (l3 : o2.2.2.length = 7) (u : uT z B η o2 y w (tv (X1 0)) (fun ω => tv (X2 ω)) ω = uT z B' η o2 y w (tv (W1 0)) (fun ω => tv (W2 ω)) ω') :
    let f := (Z.fO N Y Fq Mc Ac Rc D ω); let f' := (Z.fO N Y Fq Mc Ac Rc D' ω'); let p : ℕ → K := ex0 ω.2.2; let p' : ℕ → K := ex0 ω'.2.2
    (X1 ω).map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x f)))) = (W1 ω').map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x f')))) ∧ (X2 ω).map (·.map (ap (pa N.L0.nv Z.sq p))) = (W2 ω').map (·.map (ap (pa N.L0.nv Z.sq p'))) ∧ (∀ q < N.L0.np, PR N η f p q = PR N η f' p' q) ∧ D2 f p o2.2.2 y = D2 f' p' o2.2.2 y ∧
    ip N.L0.nv (folds o2.2.2 o2.2.1.1) (folds o2.2.2 f) = ip N.L0.nv (folds o2.2.2 o2.2.1.1) (folds o2.2.2 f') ∧ ∀ a ∈ N.L0.ps w, colT N f p a.1 = colT N f' p' a.1 := by
  simp only [uT, Prod.mk.injEq, true_and, funext_iff, Subtype.mk.injEq] at u
  obtain ⟨⟨⟨⟨⟨⟨u1, u2⟩, u3, u0⟩, u4⟩, u5⟩, u6⟩, u7⟩ := u
  have k1 := w1' z hy B B' r r' u1
  have R := r ω; have R' := r' ω'
  dsimp only
  have sp : ∀ {Rel} D (B : Z.Bd N dX Rel Y x Fq p0 D) ω c, ¬ c < N.L0.c.k → D2 (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω.2.2) o2.2.2 y c = 0 := fun {_} D B ω c n => by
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
  have t := (pairRel z hy R R').2.2
  refine ⟨k1, map_eq t.1 (pads_eq (e := pa N.L0.nv Z.sq p) (e' := pa N.L0.nv Z.sq p') t.2 (t.2.2.2.2 ⟨fun i l => u2 ⟨i, l⟩, fun c l => u3 ⟨c, l⟩, fun rs q l => by unfold slp; rw [pr q l]⟩) fun j => by
    simpa [tv] using u4 ⟨j, by simpa using j.2⟩), pr, dd, u0, fun a m => ?_⟩
  have : ∀ ρ < 128, (N.L0.c.enc a fun I => f (ρ + 128 * I)) = N.L0.c.enc a fun I => f' (ρ + 128 * I) := fun ρ l => (u6 ⟨ρ, l⟩).1 ⟨a, m⟩
  unfold colT; rw [vec_congr this]
  simp only [Code.enc, mul_comm _ (N.L0.c.gen _ _)] at this ⊢; rw [pp _ _ this]
end MkG
end TowerProofs
