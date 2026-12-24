import Join.EightRoundKitType
/-! The one-slot node: six rounds on a Pack (any last coin with a covering bound). -/
open Finset Polynomial Classical AllButCoins
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.NodeRounds.Sys Seven
namespace Pack
variable {F B K' K J I A1 A2 T2 E σ Q I' : Type} [Field F] [Field B] [Field K'] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K'] [Fintype K] [Fintype J] [Fintype I] [Fintype A1] [Fintype A2] [Fintype T2] [Fintype E] [Fintype σ]
  [Fintype Q] [Fintype I'] (S : NodeRounds.Sys F B K J I A1 A2 T2 E σ Q) (P : Pack F B I J I' S.k S.Dom) (c : Fin S.cb)
structure Lone (nv : K) (f : I' → S.Dom → B) (ψ : I' → K'[X]) (g : K'[X]) (ρ2 : (σ → K) × (A1 → K) × (T2 → K))
    (P1 P' : K[X]) (ω : K) (ρ3 : K × K) (P2 : K[X]) (x2 : K) (v : Fin S.k → K) (Jp : K[X]) (ρ5 : S.Th × K) (g' : B[X])
    (ρ6 : P.Ω) : Prop where
  d1 : P1.natDegree ≤ (S.d + 1) * (Fintype.card A1 - 1)
  d' : P'.natDegree ≤ Fintype.card A1 - 1
  d2 : P2.natDegree ≤ (S.d + 1) * (Fintype.card A2 - 1)
  dJ : Jp.natDegree ≤ 2 * S.m - 2
  c1 : ∑ a, P1.eval (S.p1 a) = 0
  c1' : ∑ a, ρ2.2.1 a * P'.eval (S.p1 a) = ω
  c2 : ∑ b, P2.eval (S.p2 b) = P1.eval ρ3.1 + ρ3.2 * P'.eval ρ3.1
  c3 : Jp.coeff (S.m - 1) + ∑ n, (S.U2 c ρ2.1 ρ3.1 x2 n + ρ3.2 * S.U' c ρ2.2.2 x2 n) * v n = P2.eval x2
  c4 : Jp.eval ρ5.2 = nv * (S.Sh v).eval ρ5.2
  tail : P.Tail S f ψ g (fun x => S.ex2 (fun a b => S.co c a b x) ρ3.1 x2) v ρ5.1 g' ρ6
variable {S P} (h : P.OK S)
include h
theorem lone {f : I' → S.Dom → B} {ψ : I' → K'[X]} {g W} (fo : P.Folds S f ψ g W) (Γ) :
    AllBut ((3 : ℕ) / Fintype.card K) fun ρ2 => ∀ P1 P' ω, AllBut S.e3 fun ρ3 => ∀ P2, AllBut S.e4 fun x2 => ∀ v Jp,
    AllBut (max ((2 * S.m - 2 : ℕ) / Fintype.card K) (e7 S)) fun ρ5 => ∀ g', AllBut P.e8 fun ρ6 =>
      P.Lone S c ((S.Gh (S.G2 Γ ρ2.1 ρ3.1 x2)).eval ρ5.2) f ψ g ρ2 P1 P' ω ρ3 P2 x2 v Jp ρ5 g' ρ6 →
        S.Eqs W c Γ 0 ∧ ω = ∑ a, ∑ t, ρ2.2.1 a * S.word W c a t * ρ2.2.2 t := by
  have k := h.ok
  refine (imp_but (p := ¬ S.Eqs W c Γ 0) (by positivity) fun ne => mono_but S.mon k.mon_inj k.mon_deg (fun e =>
    ∑ a, ∑ b, S.form (Γ e a b) (S.U c e a b) (S.cell W c a b)) (by simpa [Eqs] using ne)).fst.mono
      fun ⟨s, a0, a'⟩ h2 P1 P' ω => ?_
  refine (imp_but (by positivity) fun p : _ ∧ _ ∧ _ => PF.but2 ((PF.poly (p := P1) p.1).sub (pfP1 k W c Γ s))
    ((PF.poly (p := P') p.2.1).sub (pfP' k W c a')) (by
      have := k.two; have := Nat.mul_le_mul k.d1 (show 1 ≤ Fintype.card A1 - 1 by omega); rw [add_mul]; omega) p.2.2).mono
    fun ⟨x1, x3⟩ h3 P2 => (Wide.round (pfP2 k W c Γ s a' x1 x3) P2).mono fun x2 h4 v Jp => ?_
  by_cases hv : v = S.rr W c x1 x2
  swap
  · exact ((fo _ v).fst.le (le_max_right _ _)).mono fun _ h5 g' => (h5 g').mono fun _ h6 acc =>
      absurd ((h6 acc.tail).trans (funext fun n => by simp only [fold, rr, cell, ex2_sum])) hv
  refine (((imp_but (by positivity) fun p : _ ∧ Jp - S.Gh (S.G2 Γ s x1 x2) * S.Sh v ≠ 0 => (roots_but p.2 ((natDegree_sub_le _ _).trans
    (max_le p.1 (GS_deg _ _))) ∅).1).snd (by positivity)).le (le_max_left _ _)).mono fun _ h5 g' => .all h.e0 fun _ acc => ?_
  have b5 := sub_eq_zero.mp (not_not.mp fun n => h5 ⟨acc.dJ, n⟩ (by rw [eval_sub, eval_mul, sub_eq_zero]; exact acc.c4))
  have b4 := h4 acc.d2 (by
    have := acc.c3
    rw [b5, coef, hv] at this
    simp only [← this, Φ, Φ', form, add_mul, sum_add_distrib, mul_sum, mul_assoc]; ring)
  have z := mt (fun x => h3 ⟨acc.d1, acc.d', x⟩) (not_not.mpr (by
    have := acc.c2
    simp only [b4, sum_add_distrib, ← mul_sum] at this
    linear_combination -this))
  simp only [not_or, not_exists, not_not, sub_eq_zero] at z
  exact ⟨not_not.mp fun ne => h2 ne ((sumΦ k W c Γ s).symm.trans ((sum_congr rfl fun _ _ => (z.1 _).symm).trans acc.c1)),
    by rw [← acc.c1', ← sumΦ' k]; exact sum_congr rfl fun _ _ => by rw [z.2]⟩
theorem lone_complete (W : S.Rows) (f : I' → B[X]) (pd : ∀ i, (f i).natDegree ≤ P.μ * S.k - 1)
    (pc : ∀ i j, P.y.cmp (f i) j = vp (W (P.rw (i, j)))) (ψ : I' → K'[X]) (hψ : ∀ i, (ψ i).natDegree ≤ S.r) (Γ)
    (eq : S.Eqs W c Γ 0) (ρ2) : ∃ P1 P' ω, ∀ ρ3, ∃ P2, ∀ x2, ∃ v Jp, ∀ ρ5, ∃ g', ∀ ρ6,
      P.Lone S c ((S.Gh (S.G2 Γ ρ2.1 ρ3.1 x2)).eval ρ5.2) (fun i p => (f i).eval p.1) ψ
        (∑ i, ψ i * (f i).map (algebraMap B K')) ρ2 P1 P' ω ρ3 P2 x2 v Jp ρ5 g' ρ6 := by
  have k := h.ok
  obtain ⟨P1, a1, b1⟩ := pfP1 k W c Γ ρ2.1
  obtain ⟨P', a2, b2⟩ := pfP' k W c ρ2.2.2
  refine ⟨P1, P', ∑ a, ρ2.2.1 a * P'.eval (S.p1 a), fun ρ3 => ?_⟩
  obtain ⟨P2, a3, b3⟩ := pfP2 k W c Γ ρ2.1 ρ2.2.2 ρ3.1 ρ3.2
  refine ⟨P2, fun x2 => ⟨S.rr W c ρ3.1 x2, _, fun ρ5 => ⟨_, fun ρ6 => ⟨a1, a2, a3, GS_deg _ _, by simp [b1, sumΦ k, eq _], rfl,
    by simp only [b1, b2, b3, sum_add_distrib, mul_sum], ?_, eval_mul,
    (show fold S W (fun x => S.ex2 (fun a b => S.co c a b x) ρ3.1 x2) = S.rr W c ρ3.1 x2 from
      funext fun n => by simp only [fold, rr, cell, ex2_sum]) ▸
      complete h W f pd pc ψ hψ _ ρ5.1 ρ6⟩⟩⟩⟩
  simp only [coef, b3, Φ, Φ', form, add_mul, sum_add_distrib, mul_sum, mul_assoc, add_assoc]
end Pack

variable {C : Car} {B K' Cp : Type} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K']
  [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] [Fintype Cp]
variable (C B K') in
/-- The data of Eight with one slot c0, and the coins of rounds 2, 3 and 5. z, pi, mJ, c2 and c7 are not used; nf only indexes the U. -/
structure One (k1 k2 : ℕ) extends Eight C F2 B K' k1 k2 where
  c0 : Fin N0.cb
  d2 : C.Chal → (σ → C.K) × (Fin (k1 + 1) → C.K) × (Fin (k2 + 1) → C.K)
  d3 : C.Chal → C.K × C.K
  d5 : C.Chal → N0.Th × C.K
namespace One
variable {k1 k2 : ℕ} (Y : One C B K' k1 k2)
def acc (hd : C.Hd) (f : ℕ → C.Sym) (nv : C.K) : C.T → List C.Step → C.Chal → Prop
  | .next (.next (.next (.next (.next (.first _ _) m1) m2) m3) m4) m5, [e4, e3, e2, e1, e0] => fun ρ =>
    Y.P.Lone (Y.N hd) Y.c0 nv (Y.orc f) (psi (Y.c1 e0.ρ)) (Y.mg m1) (Y.d2 e1.ρ) (Y.mP 0 m2 Y.c0) (Y.mP 0 m2 none) (Y.ev e2.cl)
      (Y.d3 e2.ρ) (Y.mP 1 m3 Y.c0) (Y.cK e3.ρ) (Y.mv m4) (Y.mP 2 m4 Y.c0) (Y.d5 e4.ρ) (Y.m8 m5) (Y.c8 ρ)
  | _, _ => fun _ => False
noncomputable def nat (hd : C.Hd) (c : C.Sl) (R : List C.Rec) : List C.Step → C.K
  | [e4, e3, e2, e1, _] => ((Y.N hd).Gh ((Y.N hd).G2 (Y.Γ hd c R) (Y.d2 e1.ρ).1 (Y.d3 e2.ρ).1 (Y.cK e3.ρ))).eval (Y.d5 e4.ρ).2
  | _ => 0
theorem acc_local {hd f f' nv τ l ρ} (h : ∀ p ∈ Y.pos ρ, f p = f' p) (a : Y.acc hd f nv τ l ρ) : Y.acc hd f' nv τ l ρ := by
  unfold acc at a ⊢
  split at a
  · refine {a with tail := {a.tail with c6 := fun q => ?_}}
    have := a.tail.c6 q
    simp only [NodeRounds.Sys.Fit, Eight.orc] at this ⊢
    rwa [h _ (mem_image_of_mem _ (mem_univ q))] at this
  · exact a.elim
def End (hd : C.Hd) (f : ℕ → C.Sym) (c : C.Sl) (R : List C.Rec) : C.T → List C.Step → Prop
  | .next (.next (.next (.next (.next (.first _ _) m1) _) _) _) _, [_, _, e2, e1, e0] =>
    (Y.N hd).Eqs (Y.rows hd f e0.ρ m1) Y.c0 (Y.Γ hd c R) 0 ∧
      Y.ev e2.cl = ∑ a, ∑ t, (Y.d2 e1.ρ).2.1 a * (Y.N hd).word (Y.rows hd f e0.ρ m1) Y.c0 a t * (Y.d2 e1.ρ).2.2 t
  | _, _ => True
def Goal (hd : C.Hd) (f : ℕ → C.Sym) (c : C.Sl) (R : List C.Rec) (τ : C.T) (l : List C.Step) (ρ : C.Chal) : Prop :=
  Y.acc hd f (Y.nat hd c R l) τ l ρ → Y.End hd f c R τ l
variable (law : ℕ → Law C.Chal) (ε : ℕ → ℝ)
noncomputable abbrev nd : Nd C k1 k2 :=
  ⟨5, Fintype.card Y.P.Q', Y.pos, fun _ hd f _ => Y.acc hd f, fun hd c l p => Y.nat hd c l p.tail,
    fun _ hd f cl c R τ l => lbad law ε (Y.Goal hd f c R) 5 τ l cl, fun _ ρ => (Y.d2 ρ).2,
    fun _ hd f _ τ l => (Y.N hd).word (Y.named hd f τ l) Y.c0, fun _ _ => default, 0⟩
structure OK : Prop where
  ok : Y.P.OK Y.N0 ∧ 1 ≤ Y.N0.r
  coins : Unif (law 0) Y.c1 ∧ Unif (law 1) Y.d2 ∧ Unif (law 2) Y.d3 ∧ Unif (law 3) Y.cK ∧ Unif (law 4) Y.d5 ∧ Unif (law 5) Y.c8
  eps : Y.e1 ≤ ε 0 ∧ (3 : ℕ) / Fintype.card C.K ≤ ε 1 ∧ Y.N0.e3 ≤ ε 2 ∧ Y.N0.e4 ≤ ε 3 ∧
    max ((2 * Y.N0.m - 2 : ℕ) / Fintype.card C.K : ℝ) (e7 Y.N0) ≤ ε 4 ∧ Y.P.e8 ≤ ε 5
  ε0 : ∀ i, 0 ≤ ε i
variable {Y law ε}
theorem OK.pack (h : Y.OK law ε) (hd) : Y.P.OK (Y.N hd) := {h.ok.1 with ok := {h.ok.1.ok with}}
theorem start (h : Y.OK law ε) (hd f c R q rt cl) : (law 0).P (¬ Lev law ε (Y.Goal hd f c R) 5 (.first q rt) [] cl ·) ≤ ε 0 := by
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := h.coins
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h.eps
  have p := pinned (K' := K') (h.pack hd).long h.ok.2 (Y.orc f)
  refine carry u1 p (by positivity) e1 fun ρ1 pin => lev_step (n := 4) 1 rfl fun _ _ m1 _ => ?_
  have fo : Y.P.Folds (Y.N hd) (Y.orc f) (psi (Y.c1 ρ1)) (Y.mg m1) (Y.rows hd f ρ1 m1) :=
    Classical.epsilon_spec (Pack.folds (h.pack hd) pin (Y.mg m1))
  have s := Pack.lone (S := Y.N hd) Y.c0 (h.pack hd) fo (Y.Γ hd c R)
  refine carry u2 s (by positivity) e2 fun r2 s => lev_step (n := 3) 2 rfl fun _ _ m2 cl2 => ?_
  replace s := s (Y.mP 0 m2 Y.c0) (Y.mP 0 m2 none) (Y.ev cl2)
  refine carry u3 s (by unfold NodeRounds.Sys.e3; positivity) e3 fun ρ3 s => lev_step (n := 2) 3 rfl fun _ _ m3 _ => ?_
  replace s := s (Y.mP 1 m3 Y.c0)
  refine carry u4 s (by unfold NodeRounds.Sys.e4; positivity) e4 fun ρ4 s => lev_step (n := 1) 4 rfl fun _ _ m4 _ => ?_
  replace s := s (Y.mv m4) (Y.mP 2 m4 Y.c0)
  refine carry u5 s (le_max_of_le_left (by positivity)) e5 fun ρ5 s => lev_step (n := 0) 5 rfl fun _ _ m5 _ => ?_
  replace s := s (Y.m8 m5)
  refine carry u6 s h.ok.1.e0 e6 fun ρ8 s => lev_zero ?_
  simp only [Goal, One.acc, nat, End]
  exact s

variable {V : Type} [Fintype V] (e : Y.toEight.Enc V) (nv : C.Rec → C.K)
structure Reads (r : C.Rec) (s : V → B) (b : C.Body) : Prop where
  g : Y.mg (b.m 1) = e.g s
  P : ∀ c, Y.mP 0 (b.m 2) c = e.P 0 c s ∧ Y.mP 1 (b.m 3) c = e.P 1 c s ∧ Y.mP 2 (b.m 4) c = e.P 2 c s
  dJ : (e.P 2 Y.c0 s).natDegree ≤ 2 * Y.N0.m - 2
  v : Y.mv (b.m 4) = fun n => e.v n s
  g' : Y.m8 (b.m 5) = e.g' s
  col : ∀ q i, Y.orc b.col i (Y.P.op (Y.c8 (r.st 5).ρ) q) = s (e.col q i)
noncomputable def lin (r : C.Rec) : Fin 4 ⊕ Y.P.Q' × Bool → Af B C.K V
  | .inl i => let a := Y.d2 (r.st 1).ρ; let x := Y.d3 (r.st 2).ρ
    ![(∑ a, evB (Y.N0.p1 a) (e.P 0 Y.c0), 0), (∑ j, a.2.1 j • evB (Y.N0.p1 j) (e.P 0 none), -Y.ev (r.st 2).cl),
      (∑ b, evB (Y.N0.p2 b) (e.P 1 Y.c0) - (evB x.1 (e.P 0 Y.c0) + x.2 • evB x.1 (e.P 0 none)), 0),
      ((lcoeff _ (Y.N0.m - 1)).restrictScalars B ∘ₗ e.P 2 Y.c0 + ∑ n, ((Y.N r.hd).U2 Y.c0 a.1 x.1 (Y.x r 3) n +
        x.2 * (Y.N r.hd).U' Y.c0 a.2.2 (Y.x r 3) n) • e.v n - evB (Y.x r 3) (e.P 1 Y.c0), 0)] i
  | .inr (q, false) => let p := algebraMap B K' (Y.P.op (Y.c8 (r.st 5).ρ) q).1
      ((IsScalarTower.toAlgHom B K' C.K).toLinearMap ∘ₗ ((leval p).restrictScalars B ∘ₗ e.g -
        ∑ i, (psi (Y.c1 (r.st 0).ρ) i).eval p • Algebra.linearMap B K' ∘ₗ LinearMap.proj (e.col q i)), 0)
  | .inr (q, true) => let p : B := (Y.P.op (Y.c8 (r.st 5).ρ) q).1
      (Algebra.linearMap B C.K ∘ₗ (leval p ∘ₗ e.g' - ∑ i, (Y.P.ψu (Y.N r.hd) (fun x => (Y.N r.hd).ex2
        (fun a b => Y.co r.hd Y.c0 a b x) (Y.d3 (r.st 2).ρ).1 (Y.x r 3)) (Y.d5 (r.st 4).ρ).1 i).eval p • LinearMap.proj (e.col q i)), 0)
def Two (r : C.Rec) (s : V → B) : Prop := let x := Y.d5 (r.st 4).ρ
  (e.P 2 Y.c0 s).eval x.2 = nv r * (Y.N0.Sh fun n => e.v n s).eval x.2 ∧
    aeval x.1.1 (Y.P.y.rd (e.g' s)) = ∑ n, e.v n s * x.1.1 ^ (n : ℕ)
noncomputable def two : HLin (gates Y.N0) (Two e nv) where
  Bf := Unit
  Ve := Unit
  Cn := Bool
  ub x _ := cond x 1 0
  a r x := (cond x (-∑ n : Fin _, (Y.d5 (r.st 4).ρ).1.1 ^ (n : ℕ) • e.v n) (-evB (Y.d5 (r.st 4).ρ).2 (e.P 2 Y.c0)), 0)
  γ r _ := (aeval (Y.d5 (r.st 4).ρ).1.1).toLinearMap ∘ₗ Y.P.y.rd ∘ₗ e.g'.restrictScalars F2
  va _ _ n := (e.v n, 0)
  g r x _ j := cond x 0 (nv r * (Y.d5 (r.st 4).ρ).2 ^ (j : ℕ))
  iff r s := by
    simp only [Two, Bool.forall_bool, Af.ev, cond_true, cond_false, add_zero, zero_mul, one_mul, sum_const_zero,
      Fintype.sum_unique, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, evB_eq,
      LinearMap.comp_apply, LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply, gates, Sh, eval_finset_sum, eval_mul,
      eval_C, eval_pow, eval_X, neg_add_eq_zero, mul_assoc, ← mul_sum]
    simp only [mul_comm _ (_ ^ _), eq_comm]
theorem lin_iff {r s b} (h : Reads e r s b) : ((∀ x, (lin e r x).ev s = 0) ∧ Two e nv r s) ↔
    Y.acc r.hd b.col (nv r) (b.τ 5) (r.past 5) (r.st 5).ρ := by
  simp only [Body.τ, Rec.past, acc, h.g, h.P, h.v, h.g', Sum.forall, Prod.forall, Fin.forall_fin_succ, Bool.forall_bool,
    IsEmpty.forall_iff, and_true, lin, Af.ev, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero, LinearMap.sub_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, evB_eq, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    AlgHom.toLinearMap_apply, map_eq_zero, sub_eq_zero, add_neg_eq_zero, lcoeff_apply, Algebra.linearMap_apply,
    LinearMap.proj_apply, LinearMap.add_apply, ← h.col]
  exact ⟨fun ⟨⟨⟨b1, b2, b3, b4⟩, d⟩, g1, g2⟩ => ⟨by simpa using (e.dP s _).1, by simpa using (e.dE s).1, (e.dP s _).2.1, h.dJ,
      b1, b2, b3, b4, g1, (e.dg s).1, (e.dg s).2, g2, d⟩, fun z => ⟨⟨⟨z.c1, z.c1', z.c2, z.c3⟩, z.tail.c6⟩, z.c4, z.tail.c5⟩⟩
end One

variable {R : Kit C} {Z : Sponge B C.K Cp} {Y : Bytes R.sys Z} {id : C.Ty}
/-- A child that is a one-slot node. -/
noncomputable def Lay.one (L : Lay Y id) {Gk Gm : Type} [Fintype Gm] {ga : Gm → (Gk → C.K) → C.K} {N : One C B K' _ _} {law ε}
    (k : R.kind id = .inr (N.nd law ε)) {c} (slots : R.slots id = {c}) (e : N.toEight.Enc _) (m : Among ga (gates N.N0))
    (rd : ∀ r u ys b, r.id = id → L.Range r → L.Shows r u ys b → One.Reads e r u b) {q} (fix : L.Fixed q 5) : L.Ver ga where
  A := _
  t := (HLin.pure ga q).and (((HLin.lin _ (One.lin e)).and (One.two e fun r => R.dn (r.nv c))).regate m)
  acc r u ys b h g s := by
    subst h
    simp only [Sys.Accepts, Rec.pre, k, Sum.elim_inr, slots, mem_singleton, forall_eq]
    exact and_congr (fix r u ys b rfl g s) (One.lin_iff e _ (rd r u ys b rfl g s))
variable {R0 : Kit C} {Y : Bytes R0.sys Z}
variable (R Y id) in
structure OneOK (N : One C B K' (R.rd id).k1 (R.rd id).k2) : Prop where
  kind : R.kind id = .inr (N.nd (R.law id) (R.ε id))
  emb_inj : Function.Injective (R.emb id)
  en_inj : Function.Injective R.en
  ok : N.OK (R.law id) (R.ε id)
  tr : N.N0.tr = Algebra.trace F2 B
  ev : ∀ cl c, R.ev cl c = N.ev cl
  ix : ∀ z, N.ix z < R.ℓ id
  laid : ∀ hd, ∀ c ∈ R.slots id, Laid Y id R hd c (N.N hd) N.c0 (N.Γ hd c) fun Ω => R.emb id fun z => Ω z.1 z.2
theorem OneOK.ty {N : One C B K' _ _} (h : OneOK R id Y N) : R.TyOK id where
  last := by simp [h.kind]
  pos ρ := by
    simp only [h.kind, Sum.elim_inr]
    exact ⟨univ_nonempty.image _, image_subset_iff.mpr fun _ _ => mem_range.mpr (h.ix _), card_image_le⟩
  loc r b f f' e p a := by
    subst e
    have := a.2
    refine ⟨a.1, ?_⟩
    simp only [Sys.rpos, Rec.pre, h.kind, Sum.elim_inr] at this p ⊢
    exact fun c hc => N.acc_local p (this c hc)
  small p c l e := by subst e; simp only [h.kind, Sum.elim_inr]; exact lbad_small h.ok.ε0 _ _ _ _
  ε0 := h.ok.ε0
  ev := by simp [h.kind]
  leaf l := absurd l (by simp [Kit.leaf, h.kind])
  node _ := by
    refine ⟨fun hd c p p' q => ?_, fun p c L e => ⟨0, by subst e; simp [h.kind]⟩, ?_⟩
    · by_cases e : default = q <;> simp only [h.kind, Sum.elim_inr, e, and_true, and_false]
      exact Kit.unif_snd h.ok.coins.2.1 p p'
    intro r b f c l e hc ad acc nv nb
    subst e
    have a := acc.2
    simp only [Sys.NoBad, Rec.pre, h.kind, Sum.elim_inr] at a nv nb
    replace a := a c hc
    rw [nv, Kit.dn, Function.leftInverse_invFun h.en_inj] at a
    have g := lev_end (r := r) (b := b) (One.start h.ok r.hd f c l b.y b.rt (r.st 0).cl) (fun i hi => nb i (by omega)) a
    simp only [Body.τ, Rec.past, One.End] at g
    simp only [Rec.pre, Sys.eval, h.kind, Sum.elim_inr, Function.leftInverse_invFun h.emb_inj _, h.ev, Pi.zero_apply, add_zero,
      Body.τ, Rec.past, Eight.named]
    have := (h.laid r.hd c hc).valid (h.ok.pack r.hd).ok h.tr b.y ad g.1
    beta_reduce at this
    exact ⟨this, g.2⟩
end LoggedLedger
