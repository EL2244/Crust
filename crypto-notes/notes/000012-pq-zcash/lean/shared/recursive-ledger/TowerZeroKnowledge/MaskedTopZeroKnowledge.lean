import TowerZeroKnowledge.ZkInOrderSimulator
/-! Perfect zero knowledge of the masked top, with an in-order simulator that reads the statement and one fixed table meeting the rows. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV
open MkT (O2 d1 prw PR slp pinm D2 colT TTests T4' m8 fold_col)
section
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell]
theorem Unif.comp {Ω Θ : Type} [Fintype Ω] [Fintype Θ] {u : Ω → Θ} (h : Unif u) {Φ : Ω → Ω} (i : Function.Injective Φ) : Unif fun ω => u (Φ ω) := fun τ => by
  rw [← h τ]; congr 1
  exact card_bij (fun ω _ => Φ ω) (fun ω m => by simpa using m) (fun _ _ _ _ e => i e) fun ω m => by obtain ⟨a, rfl⟩ := Finite.surjective_of_injective i ω; exact ⟨a, by simpa using m, rfl⟩
theorem Unif.onto {Ω Θ : Type} [Fintype Ω] [Fintype Θ] [Nonempty Ω] {u : Ω → Θ} (h : Unif u) : Function.Surjective u := fun τ => by
  by_contra n; push Not at n
  have := h τ; rw [filter_eq_empty_iff.mpr fun y _ => n y, card_empty, zero_mul] at this; exact Fintype.card_pos.ne this
namespace MkG
variable {P : Slot K} {Z : MkG K Cell P} {N : Core K Msg Cell S} {dX : S → T3 K} {pre : S → IP Msg Cell ((ℕ → Cm K × AV K P.n) × List (AV K P.n))} {Rel R0' : S → (ℕ → T2 K) → Prop} {Y : Pre K Cell} {x : S} {enc : List K → Msg}
  {Fq : Subfield K} {Mc Ac Rc : ℕ → Prop} {JR : Finset ℕ} {p0 : ℕ} {ε : ℝ}
theorem zk (z : Z.TZ N Y Fq Mc Ac Rc JR p0) (h : Z.OK N pre Rel ε ∧ Z.PreOK pre Rel Y x enc) (hd : ∀ m, N.dK (enc m) = (m.getD · 0)) (al : ∀ V, Alt false (Y.q V)) {D D'}
    (B : Z.Bd N dX Rel Y x Fq p0 D) (B' : Z.Bd N dX R0' Y x Fq p0 D') (St v) :
    (pr fun ω : Z.Om N Y Fq => view St (Z.prover N dX pre Y x enc Fq Mc JR p0 (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω.2.2)) = some v) =
      pr fun ω : Z.Om N Y Fq => view St (Z.simul N dX pre Y x enc Fq Mc Ac JR p0 (Z.fO N Y Fq Mc Ac Rc D' ω) (ex0 ω.2.2)) = some v := by
  simp only [view_fx St]
  generalize (fun n => St (v.take n)) = cs
  cases e : N.L0.pin (cs 1) with | none => simp [view, prover, simul, play_chal, show fx cs [[]] = cs 1 from rfl, e] | some η => ?_
  by_cases n : ∃ f p X1 X2 o1 b1 o2, Z.R0 N dX pre Y x enc p0 η f p cs X1 X2 o1 b1 o2
  swap
  · have : ∀ f p, play (fx cs) (Z.JJoin N dX pre Y x enc p0 η f p) [[], []] = none := fun f p => by
      by_contra y; obtain ⟨o, y⟩ := Option.ne_none_iff_exists'.mp y; obtain ⟨_, _, _, _, r⟩ := r0_ex y; exact n ⟨_, _, _, _, _, _, _, r⟩
    simp only [view, prover, simul, play_chal, play, show fx cs ([] ++ [[]]) = cs 1 from rfl, e, Option.bind_some, j_none (this _ _)]
  obtain ⟨f0, q0, U1, U2, o1, b0, o2, r0⟩ := n
  have : ∀ ω : Z.Om N Y Fq, ∃ X1 X2 b F, Z.Run N dX pre Y x enc p0 η (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω.2.2) cs X1 X2 o1 b o2 F := fun ω => by
    obtain ⟨X1, a, -, c⟩ := r0_sync z h.2 r0; obtain ⟨b, k⟩ := run_mk z h hd (fO_hon z B ω) a; obtain ⟨X2, c⟩ := c _ _; obtain ⟨F, r⟩ := (k η _).2 X2 o2 c; exact ⟨_, _, _, F, r⟩
  choose X1 X2 b F R using this
  have r := fun ω => (R ω).r0
  have : ∀ ω' : Z.Om N Y Fq, ∃ W1 W2 b', Z.R0 N dX pre Y x enc p0 η (Z.fO N Y Fq Mc Ac Rc D' ω') (ex0 ω'.2.2) cs W1 W2 o1 b' o2 := fun ω' => by
    obtain ⟨W1, a, -⟩ := r0_sync (f := (Z.fO N Y Fq Mc Ac Rc D' ω')) z h.2 r0
    let ω : Z.Om N Y Fq := ((fun j => tv W1 j + ω'.1.1 j - tv (X1 0) j, 0), 0)
    obtain ⟨_, a', t, c⟩ := r0_sync (f := (Z.fO N Y Fq Mc Ac Rc D' ω')) z h.2 (r ω)
    cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (a.symm.trans a')))
    have k := map_eq t.1 (pads_eq (e := pa P.n Z.sw (d1 (P := P) N dX x (Z.fO N Y Fq Mc Ac Rc D' ω'))) (e' := pa P.n Z.sw (d1 (P := P) N dX x (Z.fO N Y Fq Mc Ac Rc D ω))) t.2 (t.2.2.2.2 trivial) fun j => by
      rw [d1e z, d1e z, B.pad, B'.pad]; show tv W1 j + _ = tv (X1 ω) j + _; rw [x1 z h.2 B r ω]; simp [ω])
    obtain ⟨W2, c⟩ := c _ _
    exact ⟨W1, W2, b ω, a, k ▸ join_alt _ _ _ _ _ _ _ _ (q1_alt al).map (q1_alt al).map (r ω).b (by rw [play_map cs _ _ [[], []] _ (by rfl), a, ← k]; rfl), c⟩
  choose W1 W2 b' r' using this
  have ln : ∀ {f p X1 X2 b}, Z.R0 N dX pre Y x enc p0 η f p cs X1 X2 o1 b o2 → X1.length + X2.length = U1.length + U2.length := fun r => by
    have := pairRel z h.2 r r0; have a := congrArg List.length this.1.1; have b := congrArg List.length this.2.2.1; simp at a b; omega
  simp only [view_run e (R _), view_sim e (r' _), ln (r _), ln (r' _)]
  split_ifs with g2; swap; simp
  cases N.L0.fch _ with | none => simp | some y => ?_
  simp only [Option.bind_some]; split_ifs with gy; swap; simp
  cases N.L0.qch _ with | none => simp | some w => ?_
  simp only [Option.bind_some]; split_ifs with g4; swap; simp
  obtain ⟨-, ⟨g0, l1, l2, l3, so⟩, -⟩ := pairRel z h.2 r0 r0
  have U : ∀ {Rl D} {X1 X2 : Z.Om N Y Fq → _} {b : Z.Om N Y Fq → _} (B : Z.Bd N dX Rl Y x Fq p0 D), (∀ ω, Z.R0 N dX pre Y x enc p0 η (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω.2.2) cs (X1 ω) (X2 ω) o1 (b ω) o2) → Unif (uT z B η o2 y w.1 (tv (X1 0)) fun ω => tv (X2 ω)) :=
    fun B r => uni z B g0 ⟨l1, l2, l3⟩ so g2 gy g4 fun ω ω' a c => funext fun j => by
      simp only [tv, (pairRel z h.2 (r ω) (r ω')).2.2.2.2.2.1 ⟨join_det _ _ _ _ _ _ _ (r ω).b (r ω').b (by rw [w1' z h.2 B B r r (ω := ω) (ω' := ω') fun j => by rw [a]]), c⟩]
  have pm : ∀ {f p f' p'}, (∀ q < N.L0.np, PR N η f p q = PR N η f' p' q) → pinm N η (PR N η f p) = pinm N η (PR N η f' p') ∧ vec N.L0.np (slp N η (PR N η f p) o2.2.2) = vec N.L0.np (slp N η (PR N η f' p') o2.2.2) := fun pr =>
    ⟨by unfold pinm; rw [vec_congr (f := slp N η _ []) fun q l => by unfold slp; rw [pr q l], vec_congr fun q l => by rw [pr q l]]; rfl, vec_congr fun q l => by unfold slp; rw [pr q l]⟩
  choose st sF sd using fun ω => (R ω).d
  have js : ∀ ω ω', (X1 ω).map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x (Z.fO N Y Fq Mc Ac Rc D ω))))) = (W1 ω').map (·.map (ap (pa P.n Z.sw (d1 (P := P) N dX x (Z.fO N Y Fq Mc Ac Rc D' ω'))))) →
      (X2 ω).map (·.map (ap (pa N.L0.nv Z.sq (ex0 ω.2.2)))) = (W2 ω').map (·.map (ap (pa N.L0.nv Z.sq (ex0 ω'.2.2)))) → (∀ q < N.L0.np, PR N η (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω.2.2) q = PR N η (Z.fO N Y Fq Mc Ac Rc D' ω') (ex0 ω'.2.2) q) →
      ∃ u, play (fx cs) (Z.JJoin N dX pre Y x enc p0 η (Z.fO N Y Fq Mc Ac Rc D' ω') (ex0 ω'.2.2)) [[], []] = some (u, o2, st ω) := fun ω ω' k1 k2 pr => by
    have := sd ω; unfold JJoin at this ⊢; rw [(pm pr).1] at this
    exact ⟨_, join_alt _ _ _ _ _ _ _ _ (P0_alt al) (P0_alt al) this (by rw [(r' ω').pl, ← k1, ← k2])⟩
  have d := epsilon_spec (dl_ex z so l3 g2 g4)
  unfold p2; generalize epsilon (Dl N Ac η o2) = δ at d
  have l0 : ∀ ω, ip N.L0.nv (cf (F ω)) (ex0 δ) = 0 := fun ω => by
    obtain ⟨a, ep, k1, k2, pr⟩ := shift z h.2 B r d ω 1
    have c := sd (ω + (0, 0, (1 : K) • δ)); have c' := sd ω; have e1 := (R (ω + (0, 0, (1 : K) • δ))).e; have e2 := (R ω).e
    unfold JJoin at c c'; rw [a] at c e1; rw [(pm pr).1] at c
    rw [← sF, show st _ = st ω from join_det _ _ _ _ _ _ _ c c' (by rw [k1, k2]), sF, ep] at e1
    simp only [ip, mul_add, sum_add_distrib, one_mul] at e1 e2 ⊢; linear_combination e2 - e1
  choose g hg using fun ω' => (U B r).onto (uT z B' η o2 y w.1 (tv (W1 0)) (fun ω => tv (W2 ω)) ω')
  have jg := fun ω' => (fun t => js _ _ t.1 t.2.1 t.2.2.1) (same0 z h.2 B B' r r' gy l3 (hg ω'))
  have jt : ∀ ω ω' (t : K), uT z B η o2 y w.1 (tv (X1 0)) (fun ω => tv (X2 ω)) ω = uT z B' η o2 y w.1 (tv (W1 0)) (fun ω => tv (W2 ω)) (ω' + (0, 0, t • δ)) → st (g ω') = st ω := fun ω ω' t u => by
    obtain ⟨a, -, k1, k2, pr⟩ := shift z h.2 B' r' d ω' t
    obtain ⟨s1, s2, s3, -⟩ := same0 z h.2 B B' r r' gy l3 u
    rw [a] at s1 s3; rw [k1] at s1
    obtain ⟨_, c⟩ := js _ _ s1 (s2.trans k2) fun q l => (s3 q l).trans (pr q l); obtain ⟨_, c'⟩ := jg ω'
    exact congrArg (·.2.2) (Option.some.inj (c'.symm.trans c))
  let s := fun ω' => sc N (Z.fO N Y Fq Mc Ac Rc D' ω') (ex0 ω'.2.2) o2 (F (g ω')) y
  have si : ∀ ω' (t : K), s (ω' + (0, 0, t • δ)) = s ω' := fun ω' t => by
    obtain ⟨a, ep, -⟩ := shift z h.2 B' r' d ω' t
    have := l0 (g ω'); simp only [s, sc, a, ep, ← sF, ← jt _ ω' t (hg _)] at this ⊢
    simp only [ip, mul_add, sum_add_distrib, mul_left_comm _ t, ← mul_sum] at this ⊢; rw [this, mul_zero, add_zero]
  refine (U B r).eq ((U B' r').comp (Φ := fun ω' => ω' + (0, 0, s ω' • δ)) fun a c u => by
    have := congrArg s u; simp only [si] at this; simp only [this] at u; exact add_right_cancel u) (fun ω ω' u => ?_) (· = some v)
  obtain ⟨_, c⟩ := jg ω'
  obtain ⟨a, ep, k1, k2, pr⟩ := shift z h.2 B' r' d ω' (s ω')
  obtain ⟨s1, s2, s3, dd, u0, co⟩ := same0 z h.2 B B' r r' gy l3 u
  have kF : F (g ω') = F ω := by rw [← sF, jt _ _ _ u, sF]
  rw [a] at s1 s3 dd u0 co; rw [ep] at dd co
  have p3 := pm fun q l => (s3 q l).trans (pr q l)
  have e2 := (R ω).e; have l1 := l0 ω; have a1 := d.2.1
  rw [c, Option.bind_some, sF, s1, k1, s2, k2, p3.1, dd, List.map_congr_left co, m8, m8, p3.2, u0]
  simp only [s, sc, kF] at dd ⊢
  generalize (Z.fO N Y Fq Mc Ac Rc D ω) = f, (Z.fO N Y Fq Mc Ac Rc D' ω') = f', (ex0 ω.2.2 : ℕ → K) = p, (ex0 ω'.2.2 : ℕ → K) = p', cf (F ω) = lam, folds o2.2.2 o2.2.1.1 = A at *
  generalize ht : (F ω 0 - ip N.L0.nv A (folds o2.2.2 f') - ip N.L0.nv lam p') / (1 - y) = t at *
  replace ht := (div_eq_iff (sub_ne_zero.mpr gy.2.symm)).mp ht
  have k : ∀ (f p : ℕ → K) t, (y - y ^ 2) * (ip N.L0.nv (fun i => lam i - A i) fun i => p i - folds o2.2.2 f i) = (1 - y) * ip N.L0.nv A (folds o2.2.2 f) + y * ip N.L0.nv lam p +
      y * t * ((1 - y) * ip N.L0.nv A (ex0 δ) + y * ip N.L0.nv lam (ex0 δ)) - ip N.L0.nv (fun i => A i + y * (lam i - A i)) (D2 f (fun c => p c + t * ex0 δ c) o2.2.2 y) := fun f p t => by
    simp only [ip, mul_sum, mul_add, ← sum_add_distrib, ← sum_sub_distrib, D2]; exact sum_congr rfl fun _ _ => by ring
  have k0 := k f p 0; simp only [zero_mul, add_zero, mul_zero] at k0
  rw [mul_left_cancel₀ (a := y - y ^ 2) (by rw [pow_two, ← mul_one_sub]; exact mul_ne_zero gy.1 (sub_ne_zero.mpr gy.2.symm)) (k0.trans (Eq.trans (by
    rw [← dd, l1, a1]; linear_combination (1 - 2 * y) * u0 - y * e2 + y * ht) (k f' p' t).symm))]
end MkG
end
namespace ReferenceVerifier
open WeightExact Fmt IndexMaps
attribute [local irreducible] instFintypeQ
variable {Msg Cell : Type} [Fintype Cell] {c : Coin Cell} (dK un : Msg → ℕ → Q) {f : Fmt} {P : SlotProgramsModel.Prog} {TB : T2 Q} {D : Pads} {lb la : ℕ} {q u r p v s}
theorem zkL (h : GoodT f P TB D 4 q u r p v s) (y : lb + 4 ≤ f.sp ∧ la ≤ 15 ∧ lg (f.gg + max f.sp 19) ≤ 64) (m : 4096 ≤ c.n) {p0} (k : lzOK f p.k p0) {enc} (hd : ∀ m, dK (enc m) = (m.getD · 0)) (dX) (L T : Msg → ℕ → Q × Q) (x) :
    let Z := mkL c f P D; let N := (c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) ([] : List (LvX Q Cell Msg)))
    let c0 := c.rd (5 + f.X) fun w => (w (f.gg + lb), fun i : Fin (f.gg + lb) => w i)
    let pre := fun x => (soS (shO f) ((kl f).slot P.z12)).mlift (f.sp - 4 - lb) lb la (L x) (T x) dK (c.src f.X) c0 (fun i => brev f.sp (D.lw i)) (fun i j => brev f.sp (D.lp i j)) (k1L f) (ktL f lb la) fun k => kpT f 4 (f.gg + k)
    let Rel := fun x V => (soS (shO f) ((kl f).slot P.z12)).Lift V (f.sp - 4 - lb) lb la (L x) (T x)
    let Y := (soS (shO f) ((kl f).slot P.z12)).preL (f.sp - 4 - lb) lb la (T x) (c.src f.X) c0 (k1L f) (ktL f lb la) fun k => kpT f 4 (f.gg + k)
    let V := fun St W (ω : Z.Om N Y (fix Q 32)) => view St (Z.prover N dX pre Y x enc (fix Q 32) (· < 1024) (Ico (128 * (256 * bmT f + 192)) (128 * (256 * bmT f + 256))) p0
      (Z.fO N Y (fix Q 32) (· < 1024) (fun a => 256 * bmT f ≤ a ∧ a < 256 * bmT f + 192) (fun a => 256 * bmT f + 192 ≤ a ∧ a < 256 * bmT f + 256) W ω) (ex0 ω.2.2))
    let V0 := fun St W (ω : Z.Om N Y (fix Q 32)) => view St (Z.simul N dX pre Y x enc (fix Q 32) (· < 1024) (fun a => 256 * bmT f ≤ a ∧ a < 256 * bmT f + 192) (Ico (128 * (256 * bmT f + 192)) (128 * (256 * bmT f + 256))) p0
      (Z.fO N Y (fix Q 32) (· < 1024) (fun a => 256 * bmT f ≤ a ∧ a < 256 * bmT f + 192) (fun a => 256 * bmT f + 192 ≤ a ∧ a < 256 * bmT f + 256) W ω) (ex0 ω.2.2))
    ∀ W W0, Z.Bd N dX Rel Y x (fix Q 32) p0 W → Z.Bd N dX (fun _ _ => True) Y x (fix Q 32) p0 W0 → ∀ St y, (pr fun ω => V St W ω = some y) = pr fun ω => V0 St W0 ω = some y :=
  fun _ _ B B' St w => MkG.zk (lz dK un h m k rfl) ⟨mkL_ok dK h y m _ L T, fun _ ρ z R => Slot.preL_fr hd (by show f.sp = _; omega) y.2.1
    (fun j l => ((mkT_ok dK h m (lvM c un f q p)).lf ρ (by simp only [Slot.Rg, Slot.val_eq] at z ⊢; exact z)).2 (f.gg + j) (Nat.add_lt_add_left l _) ▸ (by simp only [AV.err, trunc, Slot.val_eq]; rfl)) R,
    IP.safe_chal0 le_rfl fun _ _ => RL.any _ fun _ _ => RL.resid (k := 4 + 0) (RL.bind (mptree_rl _ _ _) fun _ => by exact rfl), Slot.preL_tg, Slot.preL_sy⟩ hd Slot.preL_alt B B' St w
#print axioms zkL
theorem zkS (h : GoodT f P TB D (lb + 4) q u r p v s) (y : lb + 4 ≤ f.sp ∧ la ≤ 15 ∧ lg (f.gg + max f.sp (19 + f.gg + lb)) ≤ 64 ∧ 0 < lb) (m : 4096 ≤ c.n) {p0} (k : lzOK f p.k p0) {enc} (hd : ∀ m, dK (enc m) = (m.getD · 0)) (dX) (L T : Msg → ℕ → Q × Q) (x) :
    let Z := mkS c f P D lb; let N := (c.core f.X dK (soY (shO f) ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) ([] : List (LvX Q Cell Msg)))
    let c0 := c.rd (f.gg + lb + f.X) fun w (i : Fin 3) => w i
    let pre := fun x => (soS (shO f) ((kl f).slot P.z12)).msort (f.sp - 4 - lb) lb la (L x) (T x) dK (c.src f.X) c0 (fun i => brev f.sp (D.lw i)) (fun i j => brev f.sp (D.lp i j)) (ktT f lb) (fun k => kpT f (lb + 4) (k + 4)) (k1L f + k2S f lb) (fun k => ktL f lb la k + k2S f lb) (kpT f (lb + 4))
    let Rel := fun x V => (soS (shO f) ((kl f).slot P.z12)).Srt V (f.sp - 4 - lb) lb la (L x) (T x)
    let Y := (soS (shO f) ((kl f).slot P.z12)).preS (c.src f.X) (f.sp - 4 - lb) lb la (T x) c0 (ktT f lb) (fun k => kpT f (lb + 4) (k + 4)) (k1L f + k2S f lb) (fun k => ktL f lb la k + k2S f lb) (kpT f (lb + 4))
    let V := fun St W (ω : Z.Om N Y (fix Q 32)) => view St (Z.prover N dX pre Y x enc (fix Q 32) (· < 1024) (Ico (128 * (256 * bmT f + 192)) (128 * (256 * bmT f + 256))) p0
      (Z.fO N Y (fix Q 32) (· < 1024) (fun a => 256 * bmT f ≤ a ∧ a < 256 * bmT f + 192) (fun a => 256 * bmT f + 192 ≤ a ∧ a < 256 * bmT f + 256) W ω) (ex0 ω.2.2))
    let V0 := fun St W (ω : Z.Om N Y (fix Q 32)) => view St (Z.simul N dX pre Y x enc (fix Q 32) (· < 1024) (fun a => 256 * bmT f ≤ a ∧ a < 256 * bmT f + 192) (Ico (128 * (256 * bmT f + 192)) (128 * (256 * bmT f + 256))) p0
      (Z.fO N Y (fix Q 32) (· < 1024) (fun a => 256 * bmT f ≤ a ∧ a < 256 * bmT f + 192) (fun a => 256 * bmT f + 192 ≤ a ∧ a < 256 * bmT f + 256) W ω) (ex0 ω.2.2))
    ∀ W W0, Z.Bd N dX Rel Y x (fix Q 32) p0 W → Z.Bd N dX (fun _ _ => True) Y x (fix Q 32) p0 W0 → ∀ St y, (pr fun ω => V St W ω = some y) = pr fun ω => V0 St W0 ω = some y :=
  fun _ _ B B' St w => MkG.zk (sz dK un h m k rfl) ⟨mkS_ok dK h y m _ L T, fun _ ρ z R => Slot.preS_fr hd (by show f.sp = _; omega) y.2.1 y.2.2.2
    (fun j l => ((mkT_ok dK h m (lvM c un f q p)).lf ρ (by simp only [Slot.Rg, Slot.val_eq] at z ⊢; exact z)).2 (j + 4) (Nat.add_lt_add_right l 4) ▸ (by simp only [AV.err, trunc, Slot.val_eq]; rfl))
    (fun j l => ((mkT_ok dK h m (lvM c un f q p)).lf ρ (by simp only [Slot.Rg, Slot.val_eq] at z ⊢; exact z)).2 j (l.trans_le (Nat.le_add_left 4 (f.gg + lb))) ▸ (by simp only [AV.err, trunc, Slot.val_eq]; rfl)) R,
    IP.safe_chal0 le_rfl fun _ => RL.bind (j := 4 + 0 + 1) (mptree_rl _ _ _) fun _ _ => RL.any _ fun _ _ => RL.resid (k := 4 + 0) (RL.bind (mptree_rl _ _ _) fun _ => by exact rfl), Slot.preS_tg, Slot.preS_sy⟩ hd Slot.preS_alt B B' St w
#print axioms zkS
end ReferenceVerifier
end TowerProofs
