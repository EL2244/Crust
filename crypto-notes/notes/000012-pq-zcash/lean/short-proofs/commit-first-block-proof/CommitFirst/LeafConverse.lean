import CommitFirst.RandomOracleStep
/-! The converse of back_leaf: the tree's checks give the checker's tests. -/
set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Finset Polynomial Module
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F D4)
open SampledLists SampledLists.Pt SampledLists.BuiltInstances SampledLists.FlatHiding Fold
open TerminalVerifier.FieldLiftQuotients (nall pmap_get)
variable [Fact (cOk = true)]
lemma Std.unit_cv {F0 U : Type} [Field F0] [Algebra F0 F] [Fintype U] [DecidableEq U] {l m J b : ℕ} {L : CommitFirst.Lv F0 E F U b J l} (S : Std L m)
    (z : F) (de eh : ℕ → F) (u : (∑ c : Fin b, eh c • aeval (Fold.th L.T z) (L.Xs c)) * L.el z (fun c => de c) = 1) :
    (Lv.init m J).unit ((Lv.init m J).dx z de) eh = true := by
  obtain rfl := S.hb
  simp only [Lv.unit, Nat.all_eq_finRange_all, List.all_eq_true, List.mem_finRange, true_imp_iff, decide_eq_true_eq,
    Fin.forall_iff]
  intro i hi
  have e := mono_eq (T := L.T) (n := 2 ^ m) z (Lv.init m J).Xs eh fun c l => by rw [Xs_eq l]; exact Xd_deg m c
  rw [Finset.sum_range, sum_congr rfl fun c _ => by rw [Xs_eq c.2, ← S.Xs]] at e
  rw [← e, rA, sum_mul, sum_congr rfl fun e he => by rw [smul_mul_assoc, ← S.dx_eq z de (mem_range.1 he)],
    ← pow_zero (Fold.th L.T z)] at u
  replace u := congrArg (Fold.co L.hT z i) u
  rw [co_pow L.hT z i 0 (Nat.two_pow_pos m), map_sum] at u
  simp only [map_smul, co_rA L.hT z _ hi, smul_eq_mul] at u
  exact (sum_eq _ _).trans (u.trans (by simp [eq_comm]))
section
variable {s : Sh} {N : Env E F (Fin 128) s} (I : IsV s N) (t : Tx)
variable {X S0 : Type} {front : X → Pt S0} {ck val Wf} (T : T3.C1 E F (Fin s.RD) (Fin s.p) (Fin s.p → F × F) (Fin s.n1) s.mu s.J) {Bh col : Array A} {oq : Fin s.q → Fin s.n1}
include I
theorem final_iff (hT : T.ω = dPin _ t.C[0]! ∧ T.ζ = ze s t ∧ T.c = dGam _ (·.1) s.p _ 8 t.C[s.iZ]!) (hB : ∀ (i : Fin s.RD) (c : Fin s.mu), (Bh[i.1]!)[c.1]! = aeval (ze s t) (N.L1.BF T.Bw i c))
    (ho : ∀ u, (oq u).1 = x1 s t u) (hv : ∀ u i, algebraMap E F (T.tb.1 (oq u) i) = (col[u.1]!)[i.1]!) :
    final s t (Cs s t (.init s.m s.J) Bh (D1 s t (.init s.m s.J)) (gx s t)) col = true ↔
    ∑ u : Fin s.q, t.c s.iS 0 ^ ((u : ℕ) + 1) * t.m s.iS u + ∑ b : Fin s.nh, w6 (t.c (s.iS + 1 + b) 0) (t.m (s.iS + 1 + b) ·) =
      (N.t3 front ck val Wf).endv T oq (t.c s.iS 0) fun b => t.c (s.iS + 1 + b) 0 := by
  obtain ⟨tb, ω, Bw, hh, ζ, c⟩ := T; obtain ⟨rfl, rfl, rfl⟩ := hT
  have e : ∀ (f : F → F) u, (t4 s t f)[num4 u]! = SampledLists.t4 (fun b : Fin s.nh => f (t.c (s.iS + 1 + b) 0)) u := fun f u =>
    (t4_eq (fun j => f (t.c (s.iP - 1 - j) 0)) u).trans (congrArg (SampledLists.t4 · u) (funext fun b => by rw [Fin.val_rev, Sh.iP]; congr 2; omega))
  refine decide_eq_true_iff.trans ?_
  simp only [sum_eq]
  rw [sum_range, sum_range, sum_range]
  refine Eq.congr (Eq.symm <| congrArg₂ _ (sum_congr rfl fun u _ => by rw [ga_1 s t u.2]) (sum_congr rfl fun b _ => by simp only [w6, div_eq_mul_inv, ← inv_pow]; simp; ring))
    ((sum_congr rfl fun u _ => congrArg₂ _ ((sum_range _).trans (sum_congr rfl fun i _ => by rw [← hv]; exact congrArg (· * _) ((congrArg _ (N.r4.num i).symm).trans (e id _)))) ?_))
  rw [← inter_eq_right.2 (range_mono N.hr.2), ← sum_ite_mem, ← sum4]
  refine sum_congr rfl fun v _ => ?_
  have x : algebraMap E F ((N.t3 front ck val Wf).p1.x (oq u)) = om (x1 s t u) := ho u ▸ I.om _
  have z : ¬ num4 v < s.RD → ∀ a x, N.L1.ev (ze s t) (a * Function.extend N.r4.dig (N.L1.psi Bw (ze s t)) 0 v) x = 0 := fun n a x => by
    rw [Function.extend_apply' _ _ _ fun ⟨i, y⟩ => n (by rw [← y, N.r4.num]; exact i.2)]; simp [CommitFirst.Lv.ev]
  have n4 : s.nr % 4 = 0 := by unfold Sh.nr Sh.nh; split <;> split <;> rfl
  rw [T3.Bx, x]; simp only [mem_range]
  show _ = _ * (_ * (∑ j, _ * ((if num4 v < s.nr then _ else 0) / _) + N.L1.ev (ze s t) (N.L1.el (ze s t) _ * Function.extend N.r4.dig (N.L1.psi Bw (ze s t)) 0 v) _ / _))
  split <;> rename_i y; swap
  · rw [z fun k => y (k.trans_le N.hr.1)]; simp
  rw [e, ga_1 s t u.2, Cs, pmap_get _ u.2, tab_get _ y, tab_get _ (by omega), sum_eq, sum_range, mul_sum]
  refine congrArg (fun a => _ * (_ * a)) (congrArg₂ _ (sum_congr rfl fun j _ => ?_) ?_)
  · rw [pmap_get _ j.2, pows_eq _ (by omega), gx, pmap_get _ u.2, tab_get _ j.2, pk4, I.b2, e2, sub_eq, div_eq_mul_inv]
    simp only [Tx.c, dPin, dGam, Env.t3, raw]; ring
  · split <;> rename_i w; swap
    · rw [z w, zero_div]
    rw [show Function.extend _ _ _ v = _ from (congrArg _ (show v = N.r4.dig ⟨_, w⟩ from funext fun b => ((congrFun (finFunctionFinEquiv.symm_apply_apply fun b => v b.rev) b.rev).trans (by rw [Fin.rev_rev])).symm)).trans (N.r4.inj.extend_apply ..), sum_eq, sum_range, ← x]
    simp only [hB ⟨_, w⟩, D1]
    exact I.s1.kxs (ze s t) (fun c => t.c s.iZ (8 + s.p + c)) _ fun c => aeval (ze s t) (N.L1.BF Bw ⟨_, w⟩ c)
end
section
variable {X S0 : Type} {s : Sh} {N : Env E F (Fin 128) s} (front : X → Pt S0) (ck : S0 → Prop) (val : S0 → F)
  (W : S0 → Pl (Fin s.RD) s.mu s.J → Fin 128 → F) {t : Tx}
  {c : T3.C1 E F (Fin s.RD) (Fin s.p) (Fin s.p → F × F) (Fin s.n1) s.mu s.J} {o : Fin s.q → Fin s.n1}
local notation "P" => N.t3 front ck val W
variable (D : Rd1 N t c o)
include D
attribute [local irreducible] Lv.kx Lv.init Lv.dx B2 KA pows in
theorem last_cv {col : Array A}
    (u : Fin s.q2) (x : E) (hx : algebraMap E F x = om (x2 s t u)) (v : Fin s.rE ⊕ Fin s.rL → E)
    (hv : ∀ i, algebraMap E F (v i) = (col[u.1]!)[ix2 _ _ i]!) (l : Fin 2) :
    (hp (t.sy (s.iP + 4) (2 * (4 * s.G2 - 1))) (l * (4 * s.G2 - 1)) (4 * s.G2 - 1)).eval x = prj E (P).u0
      (N.L2.Tv ((P).ξ2 (dPin _ t.C[1]!) (dPin _ t.C[s.iZ + 1]!)) ((P).φ2 (dPin _ t.C[1]!) (dPin _ t.C[s.iZ + 1]!))
        (Sum.elim (t.m 2 ·) (t.m (s.iZ + 2) ·)) (z2 s t)
        (N.L2.psi (fun p => N.L2.B.wt ![t.c s.iP 0, t.c (s.iP + 1) 0] ((P).W2 c o (t.c s.iS 0) p)) (z2 s t))
        (dY N (z2 s t) (hp (t.sy (s.iP + 2) (8 * s.J2 - 1)) 0 (8 * s.J2 - 1)) t.M[s.iP + 3]!)
        (dGam _ (ix2 s.pE s.pL) s.np s.M2 (8 + l * (s.np + s.M2)) t.C[s.iP + 3]!) x v) →
    let T := (T2 s t (.init s.m2 s.J2) (B2 s t (.init s.m2 s.J2) (gx s t)))[2 * u.1 + l.1]!
    T.1 = prm (T.2.1 + sum (s.rE + s.rL) fun i => T.2.2[i]! * (col[u.1]!)[i]!) := by
  intro h
  have f := fits D.fit
  have j2 := Nat.le_mul_of_pos_left s.J2 (Nat.two_pow_pos s.m2)
  have g2 : s.G2 = 2 ^ s.m2 * s.J2 := rfl
  have hl := l.2
  have hu := u.2
  dsimp only
  rw [T2, TerminalVerifier.FieldLiftQuotients.pmap_get _ (by omega), show (2 * u.1 + l.1) / 2 = u.1 by omega, show (2 * u.1 + l.1) % 2 = l.1 by omega]
  replace h := congrArg (algebraMap E F) h
  rw [pu front ck val W D, ← prm_eq, ← aeval_algebraMap_apply_eq_algebraMap_eval, hp_ev (k := 8) (fun i h => sy_mem _ _ (by
    have := Nat.mul_le_mul_right (4 * s.G2 - 1) (Nat.le_of_lt_succ hl); omega)) (by omega), hx] at h
  refine h.trans (congrArg _ (Eq.symm ?_))
  clear h
  have lt : ∀ {a b} (j : Fin a ⊕ Fin b), ix2 a b j < a + b := by rintro a b (j | j) <;> simp [ix2] <;> omega
  have pn : ∀ j, pin2 s t (ix2 _ _ j) 0 = (P).ξ2 (dPin _ t.C[1]!) (dPin _ t.C[s.iZ + 1]!) j := by
    rintro (j | j) <;> simp [pin2, ix2] <;> rfl
  dsimp only
  rw [Tv2, dY, tab_get _ hl, ← hx, hz_eq _ _ (by omega)]
  simp only [CommitFirst.Lv.psi, Sh.np, sum2, tab_get _ (lt _), pn, ← hv]
  refine congrArg₂ _ (congrArg₂ _ (sum_congr rfl fun j _ => congrArg₂ _ rfl ?_) ((sumF _ _).trans (D.V.s2.kxc _ _ x _)))
    (sum_congr rfl fun i _ => congrArg (· * _) (congrArg₂ _ ?_ ((sumF _ _).trans ?_)))
  · rcases j with j | j <;> simp [ix2]
  · rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have b : ∀ a k, pk4 N.L2.B.e a k = a ^ (k / 4) * KA[k % 4]! := fun a k => by rw [pk4, D.V.b2, e2]
    rcases j with j | j <;> rcases i with i | i <;> have := i.2 <;>
      simp only [ix2, T3.φ2, Env.t3, raw, b, Sum.elim_inl, Sum.elim_inr, pin2, i.2, j.2, ite_true, true_and,
        Nat.not_lt.2 (Nat.le_add_right _ _), Nat.le_add_right, Nat.not_le.2 i.2, ite_false, false_and, Nat.add_sub_cancel_left,
        Pi.zero_apply, mul_zero] <;>
      rw [pows_eq _ (by unfold Sh.gT Sh.gE; omega), mul_comm, mul_assoc, add_right_comm 8 _ 1] <;>
      simp only [dGam, dPin, Tx.c, ix2, Sum.elim_inl, Sum.elim_inr, Nat.reduceAdd]
  · simp only [B2_eq front ck val W D]
    exact D.V.s2.kxs _ _ x _
end
attribute [local irreducible] B1 B2 Cs T2 final Lv.init w2
theorem leaf_back {X S0 : Type} {s : Sh} {N : Env E F (Fin 128) s} {front : X → Pt S0} {ck val W} {dX : Ln → X} {τ : Tr} {y : Fo} {col : Array Ln}
    (f : s.fit = true) (I : IsV s N) (r : range s τ.1 = true) (O : Opd s τ col) {o} (k : ck o) (hv : val o = y.v)
    (hW : ∀ p (u : Fin 128), W o p u = y.Ap[p.1.1]! * (τ.1.hx s.iC s.CBn)[2 * (s.mu * p.2.2 + p.2.1) + u / 64]! * y.ee[u.1 % 64]!)
    (a0 : refuse s τ.1 = true) (rf : Ref s τ) (un : (∑ e : Fin s.mu, τ.1.m s.iP e • aeval (Fold.th N.L1.T (ze s τ.1)) (N.L1.Xs e)) *
      N.L1.el (ze s τ.1) (fun c => τ.1.c s.iZ (8 + s.p + c)) = 1) (h : leafT N toE front ck val W dX τ o fun _ g a _ => g → a) :
    ∀ v ∈ back s τ.1 (.init s.m s.J) (.init s.m2 s.J2) y (tab s.q fun u => cols col[u]! s.RD)
      (tab s.q2 fun u => cols col[s.q + u]! s.rE ++ cols col[s.q + s.q2 + u]! s.rL), v = true := by
  have r := rng r; have ft := fits f
  have r1 : ∀ u < s.q, x1 s τ.1 u < s.n1 := fun u l => (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).1 (by rw [← Nat.shiftRight_eq_div_pow]; exact r.1 u l)
  have r2 : ∀ u < s.q2, x2 s τ.1 u < s.n2 := fun u l => (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).1 (by rw [← Nat.shiftRight_eq_div_pow]; exact r.2 u l)
  have D : Rd1 N τ.1 (t1 N toE W τ o) fun u => (N.t3 front ck val W).p1.ix (dPos s.q _ τ.1.C[s.iZ + 2]! u) :=
    ⟨f, I, rfl, rf.2.2.1, rfl, fun _ => rfl, rfl, fun u => Nat.mod_eq_of_lt (r1 u u.2), un⟩
  have c1 := fun u : Fin s.q => dTb_at (D.o u) (O.1 u u.2)
  obtain ⟨b1, -, b3, b4, -, -, b5⟩ := h ⟨k, .of_mul_eq_one_right _ un, fun u => r1 u u.2,
    nz_ok (fun _ => rfl) (Bool.and_eq_true_iff.1 a0).2, fun u => r2 u u.2⟩
  simp only [back, List.forall_mem_cons, decide_eq_true_eq]
  refine ⟨a0, ?_, I.s1.unit_cv _ _ _ un, ?_, ?_, ?_, nofun⟩
  · refine (I.s1.la_eq _ _ le_rfl).trans (b1.2.trans ?_)
    rw [hv, v3c, sum_eq, sum_range, I.b1]
    refine congrArg _ (sum_congr rfl fun b _ => ?_)
    rw [CharTwo.neg_eq, fpow fr1, fr_pow, one_mul, (by decide : ∀ b : Fin 7, 64 >>> b.1 = 2 ^ b.rev.1)]; rfl
  · exact (final_iff I τ.1 (t1 N toE W τ o) ⟨rfl, rfl, rfl⟩ (B1_eq I τ.1 y ft.2.2.2.2.2.2.2.2.2.2.2 hW) D.o
      (fun u i => by rw [tab_get _ u.2]; exact (c1 u).2 i)).2 b3
  · exact (I.s2.la_eq _ _ (by omega)).trans (b4.2.trans (w2_eq front ck val W D).symm)
  simp only [last, nall, decide_eq_true_eq]
  intro n hn
  obtain ⟨u, l, rfl⟩ : ∃ (u : Fin s.q2) (l : Fin 2), n = 2 * u.1 + l.1 := ⟨⟨n / 2, by omega⟩, ⟨n % 2, by omega⟩, by dsimp only; omega⟩
  have e : ((N.t3 front ck val W).p2.ix (dPos s.q2 _ τ.1.C[s.iP + 4]! u)).1 = x2 s τ.1 u := Nat.mod_eq_of_lt (r2 u u.2)
  have cE := dTb_at e (O.2 u u.2).1; have cL := dTb_at e (O.2 u u.2).2
  rw [show (2 * u.1 + l.1) / 2 = u.1 by omega]
  refine last_cv front ck val W D u _ ((I.om _).trans (congrArg _ e)) _ ?_ l ((b5 u).2.2 l)
  rw [tab_get _ u.2]
  rintro (i | i)
  · exact (cE.2 i).trans (by simp [ix2, cols, getElem!_def, Array.getElem?_append])
  · exact (cL.2 i).trans (by simp [ix2, cols, getElem!_def])
end CommitFirst.ByteVerifier
#print axioms CommitFirst.ByteVerifier.leaf_back
