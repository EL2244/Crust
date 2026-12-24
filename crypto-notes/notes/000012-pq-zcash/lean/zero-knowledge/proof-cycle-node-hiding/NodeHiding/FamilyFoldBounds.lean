import NodeHiding.PointIdealLaw
import NodeHiding.GroupInduction
/-! hybrid_reads, traces_agree, digest_hides, fold_point_close and wi_capped_steps for any family of proofs with Hid'. -/
open Finset Classical
noncomputable section
namespace NodeHiding.HidingResults
open Reproofs Law NodeHiding

def δ : ℝ := (2 ^ 256)⁻¹
/-- ε for Q attempts -/
def ε (Q : ℝ) : ℝ := √(2 * Q * (n0 + 1) * δ)

theorem hybrid_reads {n : ℕ} {Ω' : Type} {Ω V : Fin n → Type} [∀ i, Finite (V i)] [∀ i, Nonempty (V i)]
    (μ' : Law Ω') (μ : ∀ i, Law (Ω i)) (φ : ∀ i, Ω' → (∀ j, Ω j) → V i)
    (reads : ∀ i o x x', (∀ j ≤ i, x j = x' j) → φ i o x = φ i o x')
    (unif_i : ∀ i o x, (μ i).map (fun t => φ i o (Function.update x i t)) = unif (V i)) :
    (μ'.bind fun o => (pi μ).map fun x i => φ i o x) = unif (∀ i, V i) := sweep_pi n μ' μ φ reads unif_i

/-- n messages; ν is the law of the strategy's randomness; closure under shortening is not needed -/
theorem traces_agree {Msg C Ω Ω' R : Type} (Ps : List C → Prop) (μ : Law Ω) (μ' : Law Ω')
    (P : Ω → List C → Msg) (P' : Ω' → List C → Msg) (n : ℕ)
    (h : ∀ c, Ps c → c.length < n → μ.map (fun x => MaskedHiding.msgs (P x) c) = μ'.map fun x => MaskedHiding.msgs (P' x) c)
    (ν : Law R) (Γ : R → List Msg → C) :
    (ν.bind fun r => μ.map fun x => (r, MaskedHiding.trace Ps (P x) (Γ r) n))
      = ν.bind fun r => μ'.map fun x => (r, MaskedHiding.trace Ps (P' x) (Γ r) n) := by
  refine congrArg ν.bind (funext fun r => ext_E fun f => ?_)
  simpa using congrArg (fun l => Law.E l fun v => f (r, v)) (MaskedHiding.trace_law Ps (Γ r) μ μ' P P' n h)

variable {K F Id Rt Pf Dt Z As W Ω Msg C J : Type} [Field K] [Finite K] [Finite Z]
  (hK : Nat.card K = 2 ^ 64) (hZ : Nat.card Z = 2 ^ 256)

include hK hZ in
theorem delta_is : (Nat.card Z / (Nat.card K : ℝ) ^ 8) = δ := by
  rw [hK, hZ, δ]; norm_num

include hK hZ in
/-- k κ u bounds KL(P_{T,u} ‖ P) -/
theorem digest_hides {n : ℕ} (h : (Fin 8 → K) → (Fin n → K) → Z) :
    let P := fun (κ : Fin (n + 7) → K) u => (unif (Fin 8 → K)).map fun s => h s (u + hankel (e := 8) κ s)
    let mean := (unif _).bind fun κ => (unif _).bind (P κ)
    ∃ k : _ → _ → ℝ, (∀ κ u, KLle (P κ u) mean (k κ u)) ∧ ((unif _).E fun κ => (unif _).E (k κ)) ≤ δ := by
  intro P mean
  have m : mean = meanLaw (unif _) fun p => h p.2 p.1 :=
    (congrArg _ (funext fun κ => leaf_mean (unif _) (fun p => h p.2 p.1) (hankel (e := 8) κ))).trans (bind_const _ _)
  have b := leaf_hiding_chi2 (hankel_univ (F := K) (a := n) (e := 8)) (unif (Fin 8 → K)) (fun p => h p.2 p.1)
    (m := (Nat.card (Fin 8 → K) : ℝ)⁻¹) fun s => by simp
  rw [E_map] at b
  refine ⟨fun κ u => chi2 (P κ u) mean, fun κ u => (DV.of_chi2 ?_).kl, ?_⟩
  · rw [m]; exact leaf_ac (unif _) (fun p => h p.2 p.1) _ u
  · rw [m, ← delta_is hK hZ]; exact b.trans (le_of_eq (by simp [Nat.card_pi, div_eq_mul_inv]))

variable [Field F] [CharP F 2] [Finite F] [Fintype J] [Finite Ω] [Nonempty Ω] (hJ : Nat.card J = n0) {a : ℕ}

omit [Finite K] [Finite Z] [Finite F] in
theorem fold_valid {e : ℕ} {R : Reg K F Id Rt Pf Dt Z e} {P : Prog K F Id Rt Pf Dt As W e} {Sat} (hS : PremS R P)
    (hC : PremC R P Sat) {st inp} (v : R.Valid st inp) (d) : Sat st.1 (R.pub st inp d) (P.table st inp d) :=
  table_sat hS hC v d

omit [CharP F 2] in
include hK hZ in
/-- for every input, valid or not; the point has n° entries -/
theorem fold_point_close (R : Reg K F Id Rt Pf Dt Z 8) (st inp) (h : R.slots st.1 ≠ []) :
    KLle ((unif (Pads K F 8)).map fun d (i : Fin (R.n st.1)) => R.pt st inp d i) (unif _) δ ∧
    ∀ d i, R.n st.1 ≤ i → R.pt st inp d i = 0 := by
  simp only [Reg.pt, h, if_false, ← delta_is hK hZ]
  exact ⟨(R.fold_dv st inp).kl, fun d => foldP_hi _ _ _ _ _ _ _⟩

omit [Finite K] [Finite Z] [Finite F] [Field K] in
/-- an honest acc is a true claim, with or without slots -/
theorem acc_true {e : ℕ} (R : Reg K F Id Rt Pf Dt Z e) (i p) :
    (R.acc i p).2 = ext (R.n i) (R.acc i p).1 (R.tab (R.n i)) 0 := by
  unfold Reg.acc; split_ifs
  exacts [(ext_origin (R.tab (R.n i)) _).symm, rfl]

variable (N : Node K F Id Rt Pf Dt Z As W Ω Msg C J a 8) (h : N.Prem)
include hK hZ hJ h
/-- the two levels that the game of unseen inner steps assumes -/
theorem wi_two_levels : ∃ L₂, N.two.Ok N.R.L₁ L₂ δ (n0 * δ) := by
  simpa only [delta_is hK hZ, hJ] using N.ok h

theorem wi_step_law : ∃ D : Id × Rt → Law _, ∀ st inp, N.R.Valid st inp →
    KLle (N.two.one st inp) (D st) ((n0 + 1) * δ) := by
  obtain ⟨L, o⟩ := wi_two_levels hK hZ hJ N h
  exact ⟨_, fun st inp v => ((o.one v).mono (le_of_eq (by ring))).kl⟩

/-- n requests, steps of up to cap attempts (cap = 8 at the main sizes), Q attempts in all -/
theorem wi_capped_steps (A : Adversary (Request N.R.Valid) _) (cap n Q : ℕ) :
    let g := fun b => stepG A (fun q => N.two.one q.1.1 (q.1.2 b)) (fun q => N.two.res q.1.1) cap n Q
    adv (g false) (g true) ≤ ε Q := by
  obtain ⟨D, hD⟩ := wi_step_law hK hZ hJ N h
  have := fun b => stepG_dv A (att' := fun q => D q.1.1) (by unfold δ; positivity)
    (fun q => (hD _ _ (q.2 b)).dv) (fun q => N.two.res q.1.1) cap n Q
  exact (adv_two (this false) (this true)).trans (le_of_eq (by unfold ε; ring_nf))

/-- n whole steps -/
theorem wi_whole_steps (A : Adversary (Request N.R.Valid) _) (n : ℕ) :
    adv (game A (N.two.step 8) n false) (game A (N.two.step 8) n true) ≤ ε (8 * n) := by
  obtain ⟨D, hD⟩ := wi_step_law hK hZ hJ N h
  have := fun x i v => (retry_dv (hD x i v).dv (N.two.res x) 8).mono
    (mul_le_mul_of_nonneg_right (retry_len _ _ _) (hD x i v).dv.nonneg)
  exact (game_two A (by unfold δ; positivity) this n).trans (le_of_eq (by unfold ε; push_cast; ring_nf))

omit h N in
/-- a ninth word in both salts: one step -/
theorem wi_ninth_word (N : Node K F Id Rt Pf Dt Z As W Ω Msg C J a 9) (h : N.Prem)
    (A : Adversary (Request N.R.Valid) _) :
    adv (game A (N.two.step 8) 1 false) (game A (N.two.step 8) 1 true) < 2 ^ (-148.7 : ℝ) := by
  obtain ⟨L, o⟩ := N.ok h
  have := fun x i v => (retry_dv (o.one (st := x) (i := i) v) (N.two.res x) 8).mono
    (mul_le_mul_of_nonneg_right (retry_len _ _ _) (o.one v).nonneg)
  refine (game_two A (by positivity) this 1).trans_lt (sqrt_lt_pow 1487 (by norm_num) (by positivity) ?_)
  rw [hK, hZ, hJ]
  set_option exponentiation.threshold 2000 in norm_num
omit hK hZ hJ h N

set_option exponentiation.threshold 2000 in
theorem wi_figures : (∀ Q > 0, ε Q < 2 ^ (-118.2 : ℝ) * √Q) ∧ ε 8 < 2 ^ (-116.7 : ℝ) ∧
    ε (8 * 2 ^ 40) < 2 ^ (-96.7 : ℝ) ∧ 2 ^ (-116.8 : ℝ) < ε 8 := by
  refine ⟨fun Q hQ => ?_, sqrt_lt_pow 1167 (by norm_num) (by unfold δ; positivity) (by unfold δ; norm_num),
    sqrt_lt_pow 967 (by norm_num) (by unfold δ; positivity) (by unfold δ; norm_num), ?_⟩
  · rw [ε, show 2 * Q * (n0 + 1) * δ = (2 * (n0 + 1) * δ) * Q by ring, Real.sqrt_mul (by unfold δ; positivity)]
    exact mul_lt_mul_of_pos_right
      (sqrt_lt_pow 1182 (by norm_num) (by unfold δ; positivity) (by unfold δ; norm_num)) (Real.sqrt_pos.mpr hQ)
  · refine lt_of_pow_lt_pow_left₀ 10 (Real.sqrt_nonneg _) ?_
    rw [← Real.rpow_natCast (2 ^ _), ← Real.rpow_mul (by norm_num),
      show (-116.8 : ℝ) * (10 : ℕ) = -((1168 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast,
      show 10 = 2 * 5 by rfl, pow_mul, ε, Real.sq_sqrt (by unfold δ; positivity)]
    unfold δ; norm_num
end NodeHiding.HidingResults
