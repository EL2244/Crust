-- Part of the proof of the query bounds (definitions in ExperimentDefs).
import SignatureFloors.MixingTail
import SignatureFloors.GrowthSplitLemmas
import SignatureFloors.MeetingCore
import SignatureFloors.SingleTryForgerLemmas
import SignatureFloors.PolyForgerAssembly
import SignatureFloors.InvariantBoundsLemmas
import SignatureFloors.ForgerCorollaries
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
open CellLearner
section
variable {X Y M R0 R SK PK S : Type}
def Early.Leaves (P : Late X Y M S → Prop) : Early X Y M S → Prop
  | .late a => P a
  | .query _ k => ∀ y, (k y).Leaves P
  | .sign _ k => ∀ s, (k s).Leaves P
  | @Early.coin _ _ _ _ _ _ _ k => ∀ ω, (k ω).Leaves P
lemma qE_leaves {α : Type} (P : Late X Y M S → Prop) :
    ∀ (t : Q X Y α) {k : List (X × Y) → Early X Y M S}, (∀ r, (k r).Leaves P) → (qE t k).Leaves P
  | .ret _, _, hk => hk _
  | .ask _ k', _, hk => fun y => qE_leaves P (k' y) fun _ => hk _
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S) {pa : Par} {p : ℕ}

def OneTry (pk : PK) (a : Late X Y M S) : Prop :=
  ∃ (t : Q X Y (X → Option Y)) (w : (X → Option Y) → SK × (X → Option Y)),
    a = qL t fun tb => .coin (M × R) sc.rho fun ρ =>
      qL (cache (w tb).2 (sc.tryT (w tb).1 pk ρ)) fun r => .out ρ.1 r.1

lemma phR_leaves (P : Late X Y M S → Prop) (pk : PK) (fn) (hf : ∀ b, P (fn b)) :
    ∀ (as : List pa.Idx) acc, (sc.phR pk fn as acc).Leaves P
  | [], acc => hf acc
  | _ :: as, _ => fun _ _ => qE_leaves P _ fun _ _ => phR_leaves P pk fn hf as _

theorem bridgeO (h : sc.Hyp pa) (fn : Info X Y M PK S pa → Late X Y M S) (T : ℕ)
    (ho : ∀ b, sc.OneTry b.1 (fn b))
    (hf : ∀ b, (fn b).Plain ∧ (fn b).Calls T) : ∃ A : PK → Early X Y M S,
    (∀ k, (A k).Leaves (sc.OneTry k)) ∧
    (∀ k, (A k).Plain ∧ (A k).Calls (pa.t + pa.nw) ((pa.t + pa.nw) * pa.v + T)) ∧
    sc.adv A = (sc.PO pa).E fun ω => sc.winLate (sc.pkO ω) (msgsR ω) (fn (sc.infoR ω)) ω.f := by
  refine ⟨fun k => sc.phR k (fun b => fn (k, b)) univ.toList fun _ => none,
    fun k => sc.phR_leaves _ k _ (fun b => ho (k, b)) _ _, fun k => ?_, ?_⟩
  · have := sc.phR_ok h k (fun b => fn (k, b)) T (fun b => hf _) univ.toList fun _ => none
    rwa [length_toList, card_univ, card_Idx] at this
  · rw [PO_E, adv, EW]
    congr 1; funext r; congr 1; funext f
    rw [sc.win_phR r f _ _ _ _ (nodup_toList _)]
    simp only [mem_toList, mem_univ, if_true, List.append_nil]
    rfl

theorem redO (h : sc.Hyp pa) {L O : (Om X Y M R0 R pa) → Finset X} {T0 Cap : ℕ} (hL : Stop Om.f sc.infoR L)
    (hr : Readable Om.f sc.infoR L T0) (hO : ∀ ω, O ω ⊆ L ω) (H : (Om X Y M R0 R pa) → SK × (X → Option Y))
    (hm : ∀ (ω : (Om X Y M R0 R pa)) g, (∀ x ∈ (sc.dom ω fun _ => True) ∪ O ω, g x = ω.f x) →
      O (ω.setf g) = O ω ∧ H (ω.setf g) = H ω) (hCap : 0 < Cap) :
    ∃ A : PK → Early X Y M S, (∀ k, (A k).Leaves (sc.OneTry k)) ∧
    (∀ k, (A k).Plain ∧ (A k).Calls (pa.t + pa.nw) ((pa.t + pa.nw) * pa.v + T0 + Cap + pa.q)) ∧
    1 / 2 * ((sc.PO pa).E fun ω =>
        sc.bet (sc.pkO ω) (ω.tab (O ω)) (sc.dom ω fun _ => True) (H ω).1 (H ω).2)
      - pa.q * pa.d / Cap - (pa.t + pa.nw) / Fintype.card M ≤ sc.adv A := by
  have hq : (0 : ℝ) < pa.q := by have := h.hq; have := h.hv; exact_mod_cast (by omega)
  have hC : (0 : ℝ) < Cap := by exact_mod_cast hCap
  obtain ⟨B, hB, ⟨t, ht1, ht2⟩, hLB, hcap⟩ := learn (sc.PO pa) (fun ω => sc.dom ω fun _ => True) hL hr
    (fun ω => sc.dom_card h ω _) (e := 1 / (2 * pa.q)) (by positivity) Cap
  have := law_nonempty ((sc.PO pa).prod (Law.pi sc.μ))
  let cand := fun (tb : X → Option Y) (p : (Om X Y M R0 R pa) × (X → Y)) => (((H p.1).1, fun x =>
    (ccR (O p.1) (sc.dom p.1 fun _ => True) p.1.f (H p.1).2 p.2 x).or (tb x)) : SK × (X → Option Y))
  choose bst hbst using fun b : Info X Y M PK S pa × (X → Option Y) =>
    Finite.exists_max fun p => sc.valR b.1.1 b.2 (cand b.2 p)
  let w := fun b : Info X Y M PK S pa × (X → Option Y) => cand b.2 (bst b)
  obtain ⟨A, hO1, hA, hadv⟩ := sc.bridgeO h (fun i => qL (t i) fun tb => .coin (M × R) sc.rho fun ρ =>
    qL (cache (w (i, tb)).2 (sc.tryT (w (i, tb)).1 i.1 ρ)) fun r => .out ρ.1 r.1) (T0 + Cap + pa.q)
    (fun i => ⟨t i, fun tb => w (i, tb), rfl⟩) fun i => by
      refine ⟨qL_plain (fun tb => ?_) _, qL_calls (fun tb => ?_) (ht1 i)⟩
      · intro ρ
        refine qL_plain (fun r => ?_) _
        trivial
      · intro ρ
        refine qL_calls (b := 0) (fun r => ?_) (cache_depth _ (sc.tryT_depthR h _ _ _))
        trivial
  refine ⟨A, hO1, by simpa only [add_assoc] using hA, ?_⟩
  have h1 := sc.realR h hB (e := 1 / (2 * pa.q)) (by positivity) w fun b x hx => by
    simp only [w, cand, Option.or_eq_none_iff] at hx; exact hx.2
  rw [show 1 - pa.q * (1 / (2 * pa.q)) = (1 / 2 : ℝ) by field_simp; ring] at h1
  have h2 := (sc.idealR hB (fun ω => (hO ω).trans (hLB ω)) H hm).trans
    (Law.E_mono (sc.PO pa) (h := fun ω => ind (Closed Om.f sc.infoR (sc.PO pa)
      (fun ω => sc.dom ω fun _ => True) (1 / (2 * pa.q)) (sc.infoR ω) (tabf ω.f (B ω))) *
        sc.valR (sc.pkO ω) (tabf ω.f (B ω)) (w (sc.infoR ω, tabf ω.f (B ω)))
      + ind (¬ Closed Om.f sc.infoR (sc.PO pa)
      (fun ω => sc.dom ω fun _ => True) (1 / (2 * pa.q)) (sc.infoR ω) (tabf ω.f (B ω))))
    fun ω => Law.E_le _ fun g => by
      by_cases hc : Closed Om.f sc.infoR (sc.PO pa)
        (fun ω => sc.dom ω fun _ => True) (1 / (2 * pa.q)) (sc.infoR ω) (tabf ω.f (B ω))
      · rw [ind_pos hc, ind_neg (not_not.2 hc), one_mul, add_zero]
        exact hbst (sc.infoR ω, tabf ω.f (B ω)) (ω, g)
      · rw [ind_neg hc, ind_pos hc, zero_mul, zero_add]
        exact Law.E_le _ fun _ => Law.E_le _ fun _ => ind_le_one _)
  rw [Law.E_add] at h2
  have h3 : 1 / 2 * ((sc.PO pa).E fun ω => ind (¬ Closed Om.f sc.infoR (sc.PO pa)
      (fun ω => sc.dom ω fun _ => True) (1 / (2 * pa.q)) (sc.infoR ω) (tabf ω.f (B ω))))
      ≤ pa.q * pa.d / Cap := by
    rw [le_div_iff₀ hC]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hcap hq.le)
    field_simp
  have h4 : ((sc.PO pa).E fun ω => (sc.rho.E fun ρ => ind (GoodT (tabf ω.f (B ω))
        (w (sc.infoR ω, tabf ω.f (B ω))).2 ((sc.tryT (w (sc.infoR ω, tabf ω.f (B ω))).1
          (sc.infoR ω).1 ρ).run (over (w (sc.infoR ω, tabf ω.f (B ω))).2 ω.f))))
        - (pa.t + pa.nw) / Fintype.card M) ≤ sc.adv A := by
    rw [hadv]
    refine Law.E_mono _ fun ω => ?_
    have hs := sc.pr_signed (msgsR ω)
    rw [msgsR_len] at hs
    push_cast at hs
    refine le_trans (sub_le_sub_left hs _) ?_
    rw [← Law.E_sub, win_qL, ht2]
    refine Law.E_mono _ fun ρ => ?_
    rw [win_qL, cache_run]
    by_cases hm : ρ.1 ∈ msgsR ω
    · rw [ind_pos hm]
      exact (sub_nonpos.2 (ind_le_one _)).trans (ind_nonneg _)
    · rw [ind_neg hm, sub_zero]
      exact ind_mono fun G => ⟨hm, sc.goodT_ver (fun x y hy => (tabf_some.1 hy).2) G⟩
  rw [Law.E_sub, Law.E_const] at h4
  linarith

def LRO (pa : Par) : Prop := ∀ (s : Fin pa.S) (ε : ℝ) (Cap T0 : ℕ), 0 < ε → 0 < Cap →
  pa.sz0 + (pa.t + pa.nw) * (pa.v + 1) ^ pa.k * pa.sz1 ≤ T0 →
  ∃ A : PK → Early X Y M S, (∀ k, (A k).Leaves (sc.OneTry k)) ∧
    (∀ k, (A k).Plain ∧ (A k).Calls (pa.t + pa.nw) ((pa.t + pa.nw) * pa.v + T0 + Cap + pa.q)) ∧
    ε / 4 * ((sc.PO pa).E fun ω => ind (sc.Gd (sc.St pa s) s ε ω)) - pa.q * pa.d / Cap
      - (pa.t + pa.nw) / Fintype.card M ≤ sc.adv A

theorem lRO (h : sc.Hyp pa) : sc.LRO pa := by
  intro s ε Cap T0 hε hCap hT
  have hi := sc.inv h s s.2.le
  obtain ⟨r1, r2⟩ := sc.LLR_read h s.2.le hT
  have hO := sc.O_LLR h s
  have hsf := sc.sig_setf h s
  generalize sc.St pa s = st at *
  obtain ⟨ω0⟩ := law_nonempty (sc.PO pa)
  have : Nonempty (Om X Y M R0 R pa) := ⟨ω0⟩
  have : Nonempty (SK × (X → Option Y)) := ⟨sc.sk ω0.1 ω0.f, fun _ => none⟩
  let K : View X Y M R0 R pa → PK := fun b => sc.pkO (Function.invFun (sc.sig st s) b)
  have hK : ∀ ω, K (sc.sig st s ω) = sc.pkO ω := fun ω =>
    hi.pk _ _ (congrArg (fun b => b.1.1) (Function.invFun_eq (f := sc.sig st s) ⟨ω, rfl⟩))
  let H : View X Y M R0 R pa → SK × (X → Option Y) := fun b =>
    Classical.epsilon fun w => ε ≤ sc.bet (K b) b.2.2 (sc.Hv st s b) w.1 w.2
  obtain ⟨A, hO1, hA, hadv⟩ := sc.redO h r1 r2 hO (fun ω => H (sc.sig st s ω)) (fun ω g hg =>
    ⟨(Om.tab_eq.1 (congrArg (fun b => b.2.2) (hsf ω g hg))).1, by rw [hsf ω g hg]⟩) hCap
  refine ⟨A, hO1, hA, le_trans ?_ hadv⟩
  have t1 := sc.twinR h st s K H
  have t2 : ε * ((sc.PO pa).E fun ω => ind (sc.Gd st s ε ω)) ≤ (sc.PO pa).E fun ω =>
      sc.bet (K (sc.sig st s ω)) (sc.sig st s ω).2.2
      (sc.Hv st s (sc.sig st s ω)) (H (sc.sig st s ω)).1 (H (sc.sig st s ω)).2 := by
    rw [← Law.E_mul]
    refine Law.E_mono _ fun ω => ?_
    by_cases hG : sc.Gd st s ε ω
    · rw [ind_pos hG, mul_one]
      obtain ⟨k, c, hG⟩ := hG
      rw [← hK] at hG
      exact Classical.epsilon_spec (p := fun w : SK × (X → Option Y) => ε ≤ sc.bet (K (sc.sig st s ω))
        (sc.sig st s ω).2.2 (sc.Hv st s (sc.sig st s ω)) w.1 w.2) ⟨(k, c), hG⟩
    · rw [ind_neg hG, mul_zero]
      exact Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => ind_nonneg _
  simp only [hK] at t1 t2
  have e : ∀ ω, (sc.sig st s ω).2.2 = ω.tab (st.O ω (sc.Cl st s ω)) := fun _ => rfl
  simp only [e] at t1 t2
  linarith

lemma fin_coreO (h : Num pa p) (hγ : 1 / p ≤ sc.gam pa) (h5 : sc.HitSumLe pa) (h6 : sc.LCodeScaled pa)
    (h7 : sc.LCode pa) (hR : sc.LRO pa)
    (hM : ((pa.t + pa.nw : ℕ) : ℝ) * p ^ (600 * pa.k + 4) ≤ Fintype.card M) :
    ∃ (T : ℕ) (A : PK → Early X Y M S), (∀ k, (A k).Leaves (sc.OneTry k)) ∧ (T : ℝ) ≤ (pa.t + pa.nw : ℕ) * p ^ (600 * pa.k + 7) ∧
      (∀ k, (A k).Plain ∧ (A k).Calls (pa.t + pa.nw) T) ∧ 1 / p ^ (600 * pa.k + 4) ≤ sc.adv A := by
  have p0 := h.p0
  have hk : 1 ≤ pa.k := by exact_mod_cast h.k1
  have t1 : (1 : ℝ) ≤ pa.t := h.mp1.trans (h.mpm.trans (h.mnw.trans h.nwt))
  obtain ⟨s, hs⟩ := sc.fin_gd h hγ h5 h6 h7
  obtain ⟨A, hO1, hA, hw⟩ := hR s (1 / p ^ (600 * pa.k)) (pa.t * p ^ (600 * pa.k + 6))
    ((pa.t + pa.nw) * p ^ (8 * pa.k + 100)) (by positivity)
    (by have : (0 : ℝ) < pa.t * p ^ (600 * pa.k + 6) := by positivity
        exact_mod_cast this) (by push_cast; exact h.T0)
  refine ⟨_, A, hO1, ?_, hA, le_trans ?_ hw⟩
  · push_cast
    set I : ℝ := pa.t + pa.nw
    have tI : (pa.t : ℝ) ≤ I := le_add_of_nonneg_right (by positivity)
    set z := (p : ℝ) ^ (600 * pa.k + 6) with hz
    have pz : (p : ℝ) ≤ z := le_self_pow₀ h.p1 (by omega)
    have I0 : 0 ≤ I := by positivity
    calc _ ≤ I * z + I * z + I * z + I * z := by
          gcongr _ * ?_ + _ * ?_ + ?_ * _ + ?_
          · linarith [h.v1p]
          · exact h.pw (by omega)
          · exact h.qp.trans (pz.trans (le_mul_of_one_le_left (by positivity) (t1.trans tI)))
      _ = I * z * 4 := by ring
      _ ≤ I * z * p := by gcongr; linarith [h.p32]
      _ = _ := by rw [hz]; ring
  · push_cast at hM ⊢
    have c0 : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
    have a1 : ((pa.t : ℝ) + pa.nw) / Fintype.card M ≤ 1 / p ^ (600 * pa.k + 4) := by
      rw [div_le_div_iff₀ c0 (by positivity), one_mul]; exact hM
    have a2 : (pa.q : ℝ) * pa.d / (pa.t * p ^ (600 * pa.k + 6)) ≤ 1 / p ^ (600 * pa.k + 4) := by
      calc _ ≤ (p : ℝ) * (p * pa.t) / (pa.t * p ^ (600 * pa.k + 6)) := by
            gcongr ?_ * ?_ / _; exacts [h.qp, h.d]
        _ = _ := by field_simp; ring
    have a3 : 3 * (1 / (p : ℝ) ^ (600 * pa.k + 4)) ≤ 1 / p ^ (600 * pa.k) / 4 * (1 / p / 12) := by
      calc _ ≤ (p : ℝ) ^ 3 / 48 * (1 / p ^ (600 * pa.k + 4)) := by
            gcongr
            have := h.pw (show 2 ≤ 3 by norm_num); nlinarith [h.p32]
        _ = _ := by field_simp; ring
    have a4 := mul_le_mul_of_nonneg_left ((show 1 / (p : ℝ) / 12 ≤ _ by gcongr).trans hs)
      (show (0 : ℝ) ≤ 1 / p ^ (600 * pa.k) / 4 by positivity)
    linarith
end Scheme
end

theorem forger_floor_oracle : ∀ (X Y M R0 R SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype R0] [Fintype R] (sc : Scheme X Y M R0 R SK PK S) (Q0 qS v q : ℕ) (η δ Λ : ℝ),
    sc.Bounds Q0 qS v → 1 ≤ v → qS + v ≤ q → 0 < η → η ≤ 1 / 2 → 0 < δ → δ ≤ 1 / 2 → 1 ≤ Λ →
    (1 + Q0) * Real.exp Λ * PP Q0 q v η δ Λ ^ (1300 * kP q v η Λ) ≤ Fintype.card M →
    δ ≤ sc.prGoodWorld η →
    ∃ (N T : ℕ) (A : PK → Early X Y M S), (∀ k, (A k).Leaves (sc.OneTry k)) ∧
      N ≤ (1 + Q0) * Real.exp Λ * PP Q0 q v η δ Λ ^ 1300 ∧
      T ≤ N * PP Q0 q v η δ Λ ^ (1300 * kP q v η Λ) ∧
      (∀ k, (A k).Plain ∧ (A k).Calls N T) ∧
      1 / PP Q0 q v η δ Λ ^ (1300 * kP q v η Λ) ≤ sc.adv A := by
  intro X Y M R0 R SK PK S _ _ _ _ _ _ sc Q0 qS v q η δ Λ hb hv hq η0 η1 δ0 δ1 hΛ hM hδ
  obtain ⟨k8, f1, f2, f3⟩ := fin_P (Q0 := Q0) hv (show v ≤ q by omega) η0 η1 δ0 δ1 hΛ
  set P := PP Q0 q v η δ Λ
  have Pp : P ≤ (⌈P⌉₊ : ℕ) := Nat.le_ceil _
  have n32 : 32 ≤ 4 * q * kP q v η Λ := by nlinarith [show 1 ≤ q by omega]
  have P32 : 32 ≤ P := le_trans (by exact_mod_cast n32) f1
  have pP : ((⌈P⌉₊ : ℕ) : ℝ) ≤ P ^ 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ P by linarith); nlinarith
  generalize ⌈P⌉₊ = p at Pp pP
  have hqk : 4 * q * kP q v η Λ ≤ p := by exact_mod_cast f1.trans Pp
  have hp : 32 ≤ p := n32.trans hqk
  have p32 : (32 : ℝ) ≤ p := P32.trans Pp
  have pw : ∀ a b : ℕ, 2 * a ≤ b → (p : ℝ) ^ a ≤ P ^ b := fun a b hab =>
    calc (p : ℝ) ^ a ≤ (P ^ 2) ^ a := by gcongr
      _ = P ^ (2 * a) := by rw [pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hab
  have pp1 : 1 ≤ p ^ 38 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨t, ht, hg⟩ := sc.scale hb hv hq η0 (show 0 < Λ by linarith) hδ (t0 := (1 + Q0) * p ^ 38)
    (by nlinarith) (by nlinarith) (by omega)
  obtain ⟨ht0, ht1⟩ := mem_Icc.1 ht
  set B := (1 + (Q0 : ℝ)) * Real.exp Λ with hB
  have B1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
    (Real.one_le_exp (by linarith))
  have tB : (t : ℝ) ≤ 2 * (B * p ^ 38) := by
    have a : (t : ℝ) ≤ (⌈(((1 + Q0) * p ^ 38 : ℕ) : ℝ) * Real.exp Λ⌉₊ : ℕ) := by exact_mod_cast ht1
    have b := Nat.ceil_lt_add_one (show 0 ≤ (((1 + Q0) * p ^ 38 : ℕ) : ℝ) * Real.exp Λ by positivity)
    have c : (((1 + Q0) * p ^ 38 : ℕ) : ℝ) * Real.exp Λ = B * p ^ 38 := by push_cast; ring
    have d : 1 ≤ B * p ^ 38 := one_le_mul_of_one_le_of_one_le B1 (one_le_pow₀ (by linarith))
    linarith
  have Bp : B ≤ (p : ℝ) ^ p := by
    calc B = Real.exp (Λ + Real.log (1 + Q0)) := by
          rw [Real.exp_add, Real.exp_log (by positivity), mul_comm]
      _ ≤ Real.exp (p * 1) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp 1 ^ p := Real.exp_nat_mul _ _
      _ ≤ _ := by gcongr; linarith [Real.exp_one_lt_d9]
  have t2 : t ≤ p ^ (3 * p) := by
    have : (t : ℝ) ≤ p ^ (3 * p) :=
      calc (t : ℝ) ≤ p * (p ^ p * p ^ 38) := tB.trans (by gcongr; linarith)
        _ = p ^ (p + 39) := by ring
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
    exact_mod_cast this
  have hn := num_parP (Q0 := Q0) (qS := qS) hp (show 1 ≤ kP q v η Λ by omega) hv (by omega) hqk
    (by nlinarith) (by nlinarith) t2
  have hg := hg (parP Q0 qS v q (kP q v η Λ) t p) rfl rfl
  have hh := sc.fin_hyp hn hb hq
  have e1 : (parP Q0 qS v q (kP q v η Λ) t p).t = t := rfl
  have e2 : (parP Q0 qS v q (kP q v η Λ) t p).k = kP q v η Λ := rfl
  generalize parP Q0 qS v q (kP q v η Λ) t p = pa at hn hg hh e1 e2
  have h5 := sc.hit_sum_bound hh (sc.jump_sum_bound hh) (sc.palm_bound hh) (sc.rare_list_bound hh) (sc.bad_hit_bound hh)
  have h6 := Scheme.cond_density_bound hh
  have h7 := Scheme.bad_event_bound hh
  have hR := sc.lRO hh
  have IB : ((pa.t + pa.nw : ℕ) : ℝ) ≤ B * p ^ 39 := by
    have := hn.nwt
    push_cast
    rw [← e1] at tB
    have z : 0 ≤ B * p ^ 38 := by positivity
    rw [pow_succ (n := 38), ← mul_assoc]; nlinarith
  obtain ⟨T, A, hO1, hT, hA, hw⟩ := sc.fin_coreO hn (le_trans (by
      rw [div_le_div_iff₀ (by linarith) two_pos]
      have := mul_le_mul_of_nonneg_left Pp (show 0 ≤ η * δ by positivity)
      linarith) hg) h5 h6 h7 hR (le_trans (by
      calc _ ≤ B * (p : ℝ) ^ 39 * p ^ (600 * pa.k + 4) := by gcongr
        _ = B * p ^ (600 * pa.k + 43) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pw _ _ (by omega)) (by linarith)) hM)
  refine ⟨_, T, A, hO1, IB.trans (mul_le_mul_of_nonneg_left (pw _ _ (by omega)) (by linarith)),
    hT.trans (mul_le_mul_of_nonneg_left (pw _ _ (by omega)) (by positivity)), hA, le_trans ?_ hw⟩
  exact one_div_le_one_div_of_le (by positivity) (pw _ _ (by omega))
end PlainSigFloors
