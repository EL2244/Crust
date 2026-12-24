import Join.NodeOuterRounds
/-! The eight-round node: eight rounds, one vector, one evaluation. -/
open Finset Polynomial Classical AllButCoins
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems.NodeRounds TapeTheorems.NodeRounds.Sys
variable {F B K' K J I A1 A2 T2 E σ Q : Type} [Field F] [Field B] [Field K'] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K'] [Fintype K] [Fintype J] [Fintype I] [Fintype A1] [Fintype A2] [Fintype T2] [Fintype E] [Fintype σ]
  [Fintype Q] (S : Sys F B K J I A1 A2 T2 E σ Q)
noncomputable def rev {M : ℕ} (G : Fin M → K) : K[X] := ∑ j, C (G j) * X ^ (M - 1 - j)
theorem rev_coef {M : ℕ} (G t : Fin M → K) : (rev G * vp t).coeff (M - 1) = ∑ j, G j * t j := by
  simp only [rev, vp, sum_mul_sum, finset_sum_coeff, mul_mul_mul_comm (C _) _ (C _), ← C_mul, ← pow_add, coeff_C_mul_X_pow]
  refine sum_congr rfl fun j _ => (sum_eq_single j (fun j' _ n => if_neg fun e => n (Fin.ext ?_)) (by simp)).trans (if_pos ?_)
  all_goals have := j.2; omega
theorem rev_deg {M : ℕ} (G t : Fin M → K) : (rev G * vp t).natDegree ≤ 2 * M - 2 :=
  natDegree_mul_le.trans ((add_le_add (natDegree_sum_le_of_forall_le _ _ (n := M - 1) fun j _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)) (vp_deg _)).trans (by omega))
/-- The points z_c; nf families of weights U, each a linear gate; the set Π' of np columns that the word reads. -/
structure Wide (nf : ℕ) where
  z : Fin S.cb → K
  fam : Fin S.cb → Fin nf
  Uf : Fin nf → E → A1 → A2 → Fin S.k → K
  np : ℕ
  pi : Fin np ↪ A2
/-- All messages after g. P1, P2, Jp are those of one slot. -/
structure Said (B K : Type) [Field B] [Field K] (k : ℕ) where
  (P1 P' P2 P2' Jp J' J'' : K[X])
  ω : K
  v : Fin k → K
  g' : B[X]
namespace Wide
variable {S} {nf : ℕ} (X : Wide S nf) {I' : Type} [Fintype I'] (P : Pack F B I J I' S.k S.Dom)
structure OK : Prop where
  ok : S.OK
  z : Function.Injective X.z
  U : ∀ c, S.U c = X.Uf (X.fam c)
  pk : ∀ c b, b ∉ Set.range X.pi → S.pk c b = 0
section
variable (c : Fin S.cb) (Γ : S.Gam) (s : σ → K) (a' : Fin S.cb × T2 → K) (x1 x2 x4 x5 : K)
noncomputable def Ul (φ : Fin nf) (n : Fin S.k) : K := S.ex2 (fun a b => ∑ e, S.la s e * X.Uf φ e a b n) x1 x2
/-- The gates and the linear gates at v; their weights for slot c. -/
noncomputable def gs (v : Fin S.k → K) : Fin (S.m + nf) → K :=
  Fin.addCases (fun j => MvPolynomial.eval v (S.gate j)) fun φ => ∑ n, X.Ul s x1 x2 φ n * v n
noncomputable def ws : Fin (S.m + nf) → K := Fin.addCases (S.G2 Γ s x1 x2) fun φ => if φ = X.fam c then 1 else 0
/-- The correct native value. -/
noncomputable def nv : K := (rev (X.ws c Γ s x1 x2)).eval x4
noncomputable def U' (n : Fin S.k) : K := ex (S.p2 ∘ X.pi) (fun b => ∑ t, S.pk c (X.pi b) n t * a' (c, t)) x2
noncomputable def UZ (n : Fin S.k) : K := ex X.z (fun c => X.U' c a' x2 n) x5
noncomputable def Φ' (W : S.Rows) : K := ∑ c, ∑ n, X.U' c a' x2 n * S.rr W c x1 x2 n
noncomputable def u (x : I × J) : K := ex X.z (fun c => S.ex2 (fun a b => S.co c a b x) x1 x2) x5
end
/-- The tests for slot c with native value nv. ρ2 = (variables, a, a'). -/
structure Accept (c : Fin S.cb) (y : E → K) (nv : K) (f : I' → S.Dom → B) (ψ : I' → K'[X]) (g : K'[X])
    (ρ2 : (σ → K) × (A1 → K) × (Fin S.cb × T2 → K)) (x1 x2 x4 x5 : K) (θ : S.Th) (ρ8 : P.Ω) (m : Said B K S.k) : Prop where
  d1 : m.P1.natDegree ≤ (S.d + 1) * (Fintype.card A1 - 1)
  d1' : m.P'.natDegree ≤ Fintype.card A1 - 1
  d2 : m.P2.natDegree ≤ (S.d + 1) * (Fintype.card A2 - 1)
  d2' : m.P2'.natDegree ≤ X.np - 1 + (Fintype.card A2 - 1)
  dJ : m.Jp.natDegree ≤ 2 * (S.m + nf) - 2
  dJ' : m.J'.natDegree ≤ S.d * (S.cb - 1)
  dJ'' : m.J''.natDegree ≤ 2 * (S.cb - 1)
  c1 : ∑ a, m.P1.eval (S.p1 a) = ∑ e, S.la ρ2.1 e * y e
  c2 : ∑ b, m.P2.eval (S.p2 b) = m.P1.eval x1
  c3 : m.Jp.coeff (S.m + nf - 1) = m.P2.eval x2
  c4 : m.Jp.eval x4 = nv * m.J'.eval (X.z c)
  c5 : m.J'.eval x5 = (vp (X.gs ρ2.1 x1 x2 m.v)).eval x4
  e1 : ∑ a, ρ2.2.1 a * m.P'.eval (S.p1 a) = m.ω
  e2 : ∑ b, m.P2'.eval (S.p2 (X.pi b)) = m.P'.eval x1
  e3 : ∑ c, m.J''.eval (X.z c) = m.P2'.eval x2
  e4 : m.J''.eval x5 = ∑ n, X.UZ ρ2.2.2 x2 x5 n * m.v n
  tail : P.Tail S f ψ g (X.u x1 x2 x5) m.v θ m.g' ρ8
noncomputable def e5 (_ : Wide S nf) : ℝ := (2 * (S.m + nf) - 2 : ℕ) / Fintype.card K
noncomputable def e6 (_ : Wide S nf) : ℝ := (max S.d 2 * (S.cb - 1) : ℕ) / Fintype.card K
/-- Rounds 2 to 8 are sound for slot c, the rows W and the joint word. -/
def Sound (f : I' → S.Dom → B) (ψ : I' → K'[X]) (g : K'[X]) (W : S.Rows) (c : Fin S.cb) (Γ : S.Gam) (y : E → K) : Prop :=
  AllBut ((3 : ℕ) / Fintype.card K) fun ρ2 => ∀ P1 P' ω, AllBut S.e3 fun x1 => ∀ P2 P2', AllBut S.e4 fun x2 => ∀ Jp,
    AllBut X.e5 fun x4 => ∀ J' J'', AllBut X.e6 fun x5 => ∀ v, AllBut (e7 S) fun θ => ∀ g', AllBut P.e8 fun ρ8 =>
      X.Accept P c y (X.nv c Γ ρ2.1 x1 x2 x4) f ψ g ρ2 x1 x2 x4 x5 θ ρ8 ⟨P1, P', P2, P2', Jp, J', J'', ω, v, g'⟩ →
        S.Eqs W c Γ y ∧ ω = ∑ a, ∑ t : Fin S.cb × T2, ρ2.2.1 a * S.word W t.1 a t.2 * ρ2.2.2 t

theorem fold_u (W x1 x2 x5) : fold S W (X.u x1 x2 x5) = fun n => ex X.z (fun c => S.rr W c x1 x2 n) x5 := funext fun n => by
  simp only [fold, u, rr, cell, ex2_sum, ex, sum_mul, mul_sum, mul_assoc]; exact sum_comm
theorem round {n : ℕ} {f : K → K} (hf : PF n f) (P : K[X]) :
    AllBut (n / Fintype.card K) fun x => P.natDegree ≤ n → P.eval x = f x → ∀ x, P.eval x = f x :=
  (imp_but (by positivity) fun p : _ ∧ _ => PF.but ((PF.poly (p := P) p.1).sub hf) p.2).mono fun _ h d e y =>
    by_contra fun ne => h ⟨d, y, sub_ne_zero.mpr ne⟩ (sub_eq_zero.mpr e)
variable {X P} (h : X.OK)
include h
theorem at_z (W c x1 x2) : fold S W (X.u x1 x2 (X.z c)) = S.rr W c x1 x2 := by rw [fold_u]; exact funext fun n => ex_at h.z _ _
theorem pf_v (W x1 x2 n) : PF (S.cb - 1) fun x => fold S W (X.u x1 x2 x) n := by
  simpa only [fold_u, Fintype.card_fin] using PF.ex h.z fun c => S.rr W c x1 x2 n
theorem pfJ' (W s x1 x2 x4) : PF (S.d * (S.cb - 1)) fun x => (vp (X.gs s x1 x2 (fold S W (X.u x1 x2 x)))).eval x4 := by
  simp only [vp, eval_finset_sum, eval_mul, eval_C]
  refine PF.sum _ fun j _ => PF.mulc _ ?_
  induction j using Fin.addCases <;> simp only [gs, Fin.addCases_left, Fin.addCases_right]
  exacts [PF.mv _ (h.ok.deg _) (pf_v h W x1 x2),
    PF.sum _ fun n _ => ((pf_v h W x1 x2 n).cmul _).le (Nat.le_mul_of_pos_left _ h.ok.d1)]
theorem pfJ'' (W a' x1 x2) : PF (2 * (S.cb - 1)) fun x => ∑ n, X.UZ a' x2 x n * fold S W (X.u x1 x2 x) n :=
  PF.sum _ fun n _ => ((PF.ex h.z _).mul (pf_v h W x1 x2 n)).le (by simp [two_mul])
theorem pf2a (W c Γ s x1) : PF ((S.d + 1) * (Fintype.card A2 - 1)) (S.Φ W c Γ s x1) :=
  pf_form h.ok (fun _ => pf2 h.ok _ _) (fun _ => pf2 h.ok _ _) fun _ => pf2 h.ok _ _
theorem pf1b (W) (a' : Fin S.cb × T2 → K) : PF (Fintype.card A1 - 1) fun x => ∑ b, X.Φ' a' x (S.p2 (X.pi b)) W :=
  PF.sum _ fun _ _ => PF.sum _ fun _ _ => PF.sum _ fun _ _ => (PF.ex h.ok.i1 _).cmul _
theorem pf2b (W) (a' : Fin S.cb × T2 → K) (x1) : PF (X.np - 1 + (Fintype.card A2 - 1)) fun x => X.Φ' a' x1 x W :=
  PF.sum _ fun _ _ => PF.sum _ fun _ _ => ((PF.ex (h.ok.i2.comp X.pi.injective) _).mul (pf2 h.ok _ _)).le (by simp)
theorem coefJ (W c Γ s x1 x2) : (rev (X.ws c Γ s x1 x2) * vp (X.gs s x1 x2 (S.rr W c x1 x2))).coeff (S.m + nf - 1) =
    S.Φ W c Γ s x1 x2 := by
  simp [rev_coef, Fin.sum_univ_add, ws, gs, Φ, form, U2, Ul, h.U]
theorem sumJ'' (W a' x1 x2) : ∑ c, ∑ n, X.UZ a' x2 (X.z c) n * fold S W (X.u x1 x2 (X.z c)) n =
    X.Φ' a' x1 x2 W := by simp only [at_z h, UZ, ex_at h.z, Φ']
theorem sumω (W) (a0 : A1 → K) (a' : Fin S.cb × T2 → K) : ∑ a, a0 a * ∑ b, X.Φ' a' (S.p1 a) (S.p2 (X.pi b)) W =
    ∑ a, ∑ t : Fin S.cb × T2, a0 a * S.word W t.1 a t.2 * a' t := by
  have : ∀ x, ∑ b, X.Φ' a' x (S.p2 (X.pi b)) W = ∑ b, ∑ c, S.Φ' W c (fun t => a' (c, t)) x (S.p2 b) := fun x =>
    Fintype.sum_of_injective X.pi X.pi.injective _ _ (fun b n => by simp [Sys.Φ', Sys.U', ex_at h.ok.i2, h.pk _ b n]) fun b => by
      simp only [Φ', U', Sys.Φ', Sys.U', ex_at h.ok.i2, show ∀ t, ex (S.p2 ∘ X.pi) t (S.p2 (X.pi b)) = t b from
        fun t => ex_at (h.ok.i2.comp X.pi.injective) t b]
  simp only [this, Fintype.sum_prod_type, sum_comm (s := (univ : Finset A2)), mul_sum (s := (univ : Finset (Fin S.cb)))]
  exact sum_comm.trans ((sum_congr rfl fun c _ => sumΦ' h.ok W c _ a0).trans sum_comm)
/-- Soundness of rounds 2 to 8 of the eight-round node. -/
theorem sound {f : I' → S.Dom → B} {ψ : I' → K'[X]} {g W} (fo : P.Folds S f ψ g W) (c Γ y) : X.Sound P f ψ g W c Γ y := by
  have d1 := h.ok.d1
  have np : X.np - 1 ≤ Fintype.card A2 - 1 := Nat.sub_le_sub_right (by simpa using Fintype.card_le_of_embedding X.pi) 1
  have q : ∀ {a b : ℕ}, a ≤ b → (a : ℝ) / Fintype.card K ≤ b / Fintype.card K := fun l => by gcongr
  by_cases eq : S.Eqs W c Γ y
  · refine .all (by positivity) fun ⟨s, a0, a'⟩ P1 P' ω => ((round (pf1b h W a') P').le (q (by nlinarith))).mono fun x1 h3 P2 P2' =>
      ((round (pf2b h W a' x1) P2').le (q (by nlinarith))).mono fun x2 h4 Jp => .all (by unfold e5; positivity) fun x4 J' J'' =>
      ((round (pfJ'' h W a' x1 x2) J'').le (q (Nat.mul_le_mul_right _ (le_max_right _ _)))).mono fun x5 h6 v =>
      (fo (X.u x1 x2 x5) v).mono fun θ h7 g' => (h7 g').mono fun ρ h8 acc => ⟨eq, ?_⟩
    have b6 := h6 acc.dJ'' (acc.e4.trans (by rw [← h8 acc.tail]))
    have b4 := h4 acc.d2' (acc.e3.symm.trans (by simp only [b6, sumJ'' h]))
    have b3 := h3 acc.d1' (acc.e2.symm.trans (by simp only [b4]))
    exact acc.e1.symm.trans (by simp only [b3, sumω h])
  refine (mono_but S.mon h.ok.mon_inj h.ok.mon_deg (fun e => ∑ a, ∑ b, S.form (Γ e a b) (S.U c e a b) (S.cell W c a b) - y e)
    (by simpa [Eqs, sub_eq_zero] using eq)).fst.mono fun ⟨s, a0, a'⟩ h2 P1 P' ω => (round (pfP1 h.ok W c Γ s) P1).mono
    fun x1 h3 P2 P2' => (round (pf2a h W c Γ s x1) P2).mono fun x2 h4 Jp => (imp_but (by positivity)
      fun p : _ ∧ Jp - rev (X.ws c Γ s x1 x2) * vp (X.gs s x1 x2 (S.rr W c x1 x2)) ≠ 0 => (roots_but p.2
        ((natDegree_sub_le _ _).trans (max_le p.1 (rev_deg _ _))) ∅).1).mono fun x4 h5 J' J'' =>
      ((round (pfJ' h W s x1 x2 x4) J').le (q (Nat.mul_le_mul_right _ (le_max_left _ _)))).mono fun x5 h6 v =>
      (fo (X.u x1 x2 x5) v).mono fun θ h7 g' => (h7 g').mono fun ρ h8 acc => absurd ?_ h2
  have b6 := h6 acc.dJ' (acc.c5.trans (by rw [← h8 acc.tail]))
  have b5 := sub_eq_zero.mp (not_not.mp fun n => h5 ⟨acc.dJ, n⟩ (by
    rw [eval_sub, eval_mul, sub_eq_zero]; exact acc.c4.trans (by simp only [b6, at_z h, nv])))
  have b4 := h4 acc.d2 (acc.c3.symm.trans (by simp only [b5, coefJ h]))
  have b3 := h3 acc.d1 (acc.c2.symm.trans (by simp only [b4]))
  simp only [mul_sub, sum_sub_distrib]
  exact sub_eq_zero.mpr ((sumΦ h.ok W c Γ s).symm.trans ((sum_congr rfl fun _ _ => (b3 _).symm).trans acc.c1))
/-- Honest provers pass, at all slots with the same shared messages. -/
theorem complete (hP : P.OK S) (W : S.Rows) (f : I' → B[X]) (pd : ∀ i, (f i).natDegree ≤ P.μ * S.k - 1)
    (pc : ∀ i j, P.y.cmp (f i) j = vp (W (P.rw (i, j)))) (ψ : I' → K'[X]) (hψ : ∀ i, (ψ i).natDegree ≤ S.r) (Γ : _ → S.Gam) (y : _ → E → K)
    (eq : ∀ c, S.Eqs W c (Γ c) (y c)) (ρ2) :
    ∃ (P1 : _ → _) (P' ω : _), ∀ x1, ∃ (P2 : _ → _) (P2' : _), ∀ x2, ∃ Jp : _ → _, ∀ x4, ∃ J' J'', ∀ x5, ∃ v, ∀ θ, ∃ g', ∀ ρ8 c,
      X.Accept P c (y c) (X.nv c (Γ c) ρ2.1 x1 x2 x4) (fun i p => (f i).eval p.1) ψ
        (∑ i, ψ i * (f i).map (algebraMap B K')) ρ2 x1 x2 x4 x5 θ ρ8 ⟨P1 c, P', P2 c, P2', Jp c, J', J'', ω, v, g'⟩ := by
  choose P1 a1 b1 using fun c => pfP1 h.ok W c (Γ c) ρ2.1
  obtain ⟨P', a2, b2⟩ := pf1b h W ρ2.2.2
  refine ⟨P1, P', ∑ a, ρ2.2.1 a * P'.eval (S.p1 a), fun x1 => ?_⟩
  choose P2 a3 b3 using fun c => pf2a h W c (Γ c) ρ2.1 x1
  obtain ⟨P2', a4, b4⟩ := pf2b h W ρ2.2.2 x1
  refine ⟨P2, P2', fun x2 => ⟨fun c => rev (X.ws c (Γ c) ρ2.1 x1 x2) * vp (X.gs ρ2.1 x1 x2 (S.rr W c x1 x2)), fun x4 => ?_⟩⟩
  obtain ⟨J', a5, b5⟩ := pfJ' h W ρ2.1 x1 x2 x4
  obtain ⟨J'', a6, b6⟩ := pfJ'' h W ρ2.2.2 x1 x2
  exact ⟨J', J'', fun x5 => ⟨_, fun θ => ⟨_, fun ρ8 c => ⟨a1 c, a2, a3 c, a4, rev_deg _ _, a5, a6,
    by simp only [b1, sumΦ h.ok, eq c _], by simp only [b1, b3], by simp only [b3, coefJ h],
    by simp only [eval_mul, b5, at_z h, nv], b5 _, rfl, by simp only [b2, b4], by simp only [b4, b6, sumJ'' h], b6 _,
    Pack.complete hP W f pd pc ψ hψ _ θ ρ8⟩⟩⟩⟩
end Wide
end LoggedLedger
