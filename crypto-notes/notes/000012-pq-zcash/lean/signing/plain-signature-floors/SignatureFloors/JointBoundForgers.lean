-- Part of the proof of the query bounds (definitions in ExperimentDefs).
import SignatureFloors.LastPhaseForger
import SignatureFloors.CutScheme
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
open CellLearner
section
variable {X Y M R0 R C SK PK S : Type}

def Late.strip : Late X Y M (S × C) → Late X Y M S
  | .giveup => .giveup
  | .out m s => .out m s.1
  | .query x k => .query x fun y => (k y).strip
  | .sample x k => .sample x fun y => (k y).strip
  | @Late.coin _ _ _ _ Ω _ L k => .coin Ω L fun ω => (k ω).strip
def Early.strip [Fintype C] (LC : Law C) : Early X Y M (S × C) → Early X Y M S
  | .late a => .late a.strip
  | .query x k => .query x fun y => (k y).strip LC
  | .sign m k => .sign m fun s => .coin C LC fun c => (k (s, c)).strip LC
  | @Early.coin _ _ _ _ Ω _ L k => .coin Ω L fun ω => (k ω).strip LC
lemma Late.strip_ok : ∀ (a : Late X Y M (S × C)) T, a.Plain ∧ a.Calls T → a.strip.Plain ∧ a.strip.Calls T
  | .giveup, _, _ => ⟨trivial, trivial⟩
  | .out _ _, _, _ => ⟨trivial, trivial⟩
  | .query _ k, _, h => ⟨fun y => (Late.strip_ok (k y) _ ⟨h.1 y, h.2.2 y⟩).1, h.2.1,
      fun y => (Late.strip_ok (k y) _ ⟨h.1 y, h.2.2 y⟩).2⟩
  | .sample _ _, _, h => h.1.elim
  | @Late.coin _ _ _ _ _ _ _ k, _, h => ⟨fun y => (Late.strip_ok (k y) _ ⟨h.1 y, h.2 y⟩).1,
      fun y => (Late.strip_ok (k y) _ ⟨h.1 y, h.2 y⟩).2⟩
lemma Early.strip_ok [Fintype C] (LC : Law C) : ∀ (a : Early X Y M (S × C)) N T,
    a.Plain ∧ a.Calls N T → (a.strip LC).Plain ∧ (a.strip LC).Calls N T
  | .late a, _, _, h => a.strip_ok _ h
  | .query _ k, _, _, h => ⟨fun y => (Early.strip_ok LC (k y) _ _ ⟨h.1 y, h.2.2 y⟩).1, h.2.1,
      fun y => (Early.strip_ok LC (k y) _ _ ⟨h.1 y, h.2.2 y⟩).2⟩
  | .sign _ k, _, _, h => ⟨fun s c => (Early.strip_ok LC (k (s, c)) _ _ ⟨h.1 _, h.2.2 _⟩).1, h.2.1,
      fun s c => (Early.strip_ok LC (k (s, c)) _ _ ⟨h.1 _, h.2.2 _⟩).2⟩
  | @Early.coin _ _ _ _ _ _ _ k, _, _, h => ⟨fun y => (Early.strip_ok LC (k y) _ _ ⟨h.1 y, h.2 y⟩).1,
      fun y => (Early.strip_ok LC (k y) _ _ ⟨h.1 y, h.2 y⟩).2⟩
lemma strip_qL {α : Type} (k : α → Late X Y M (S × C)) :
    ∀ t : Q X Y α, (qL t k).strip = qL t fun a => (k a).strip
  | .ret _ => rfl
  | .ask x k' => by simp only [qL, Late.strip, fun y => strip_qL k (k' y)]

variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R] [Fintype C]

namespace CScheme
variable (sc : CScheme X Y M R0 R C SK PK S)
def cut (f0 : X → Y) (Q0 q v : ℕ) : CScheme X Y M R0 R C SK PK S where
  μ := sc.μ
  coin0 := sc.coin0
  coin := sc.coin
  coinV := sc.coinV
  Gen r := (sc.Gen r).cut ((sc.Gen r).run f0) Q0 fun _ => none
  Sign k m r := (sc.Sign k m r).cut ((sc.Sign k m r).run f0) q fun _ => none
  Ver k m s c := (sc.Ver k m s c).cut false v fun _ => none
lemma cut_fix (f0 Q0 q v c) : (sc.cut f0 Q0 q v).fix c = (sc.fix c).cut f0 Q0 q v := rfl

/-- the verifier's coin moved into the run and the signature -/
def lift : Scheme X Y M R0 (R × C) SK PK (S × C) where
  μ := sc.μ
  coin0 := sc.coin0
  coin := sc.coin.prod sc.coinV
  Gen := sc.Gen
  Sign k m r := (sc.Sign k m r.1).bind fun s => .ret (s, r.2)
  Ver k m s := sc.Ver k m s.1 s.2

lemma lift_rho (g : M × R × C → ℝ) :
    sc.lift.rho.E g = sc.coinV.E fun c => (sc.fix c).rho.E fun ρ => g (ρ.1, ρ.2, c) := by
  simp only [Scheme.rho, lift, fix, Law.E_prod]
  rw [Law.E_comm sc.coinV]; congr 1; funext m; rw [Law.E_comm]

lemma lift_good (η) : sc.lift.prGoodWorld η = sc.prGoodWorld η := by
  simp only [Scheme.prGoodWorld, prGoodWorld, lift_rho, Scheme.EW]
  simp only [Scheme.Acc, Scheme.verT, lift, fix, Q.run_bind, Q.run, Scheme.sk, Scheme.pk]

lemma lift_alpha : sc.lift.alpha = sc.alpha := by
  simp only [Scheme.alpha, alpha, lift_rho, Scheme.EW]
  simp only [Scheme.Acc, Scheme.verT, lift, fix, Q.run_bind, Q.run, Scheme.sk, Scheme.pk]
  rw [Law.E_comm sc.coinV]; congr 1; funext m; rw [Law.E_comm]

lemma lift_late {pk a} (h : sc.lift.OneTry pk a) (ms f) :
    sc.lift.winLate pk ms a f = sc.coinV.E fun c => (sc.fix c).winLate pk ms a.strip f := by
  obtain ⟨t, w, rfl⟩ := h
  simp only [strip_qL, Scheme.win_qL, Late.strip, Scheme.winLate, cache_run, lift_rho]
  simp only [Scheme.tryT, Q.run_bind, Q.run_traceK, lift, fix, Q.run, Scheme.rho, Law.E_const]

lemma lift_early (sk pk f) : ∀ (a : Early X Y M (S × C)) ms, a.Leaves (sc.lift.OneTry pk) →
    sc.lift.winEarly sk pk f a ms = sc.coinV.E fun c => (sc.fix c).winEarly sk pk f (a.strip sc.coinV) ms
  | .late _, ms, h => sc.lift_late h ms f
  | .query x k, ms, h => lift_early sk pk f (k (f x)) ms (h _)
  | .sign m k, ms, h => by
      simp only [Scheme.winEarly, Early.strip, fun s => lift_early sk pk f (k s) (m :: ms) (h s)]
      change (sc.coin.prod sc.coinV).E _ = sc.coinV.E fun c => sc.coin.E _
      rw [Law.E_prod, Law.E_comm sc.coinV]
      congr 1; funext r; rw [Law.E_comm]
      simp only [lift, Q.run_bind, Q.run]; rfl
  | @Early.coin _ _ _ _ _ _ L k, ms, h => by
      simp only [Scheme.winEarly, Early.strip, fun s => lift_early sk pk f (k s) ms (h s)]
      rw [Law.E_comm]

lemma lift_adv (A : PK → Early X Y M (S × C)) (h : ∀ k, (A k).Leaves (sc.lift.OneTry k)) :
    sc.lift.adv A = sc.adv fun k => (A k).strip sc.coinV := by
  simp only [Scheme.adv, adv, Scheme.EW, fun sk pk f => sc.lift_early sk pk f (A pk) [] (h pk)]
  change sc.coin0.E _ = sc.coinV.E fun c => sc.coin0.E _
  rw [Law.E_comm sc.coinV]; congr 1; funext m
  exact Law.E_comm ..
end CScheme
end

lemma dbl {Q0 q v : ℕ} {η δ Λ : ℝ} (hv : 1 ≤ v) (hq : v ≤ q) (η0 : 0 < η) (η1 : η ≤ 1 / 2)
    (δ0 : 0 < δ) (δ1 : δ ≤ 1 / 2) (hΛ : 1 ≤ Λ) (c : ℕ) :
    0 < PP Q0 (2 * q) v η δ Λ ∧ PP Q0 (2 * q) v η δ Λ ^ c ≤ PP Q0 q v η δ Λ ^ (4 * c) ∧
    PP Q0 (2 * q) v η δ Λ ^ (c * kP (2 * q) v η Λ) ≤ PP Q0 q v η δ Λ ^ (4 * c * kP q v η Λ) := by
  obtain ⟨k8, f1, -, -⟩ := fin_P (Q0 := Q0) hv hq η0 η1 δ0 δ1 hΛ
  have f3 := (fin_P (Q0 := Q0) hv (show v ≤ 2 * q by omega) η0 η1 δ0 δ1 hΛ).2.2.2
  have n32 : 32 ≤ 4 * q * kP q v η Λ := by nlinarith [show 1 ≤ q by omega]
  have P32 : 32 ≤ PP Q0 q v η δ Λ := le_trans (by exact_mod_cast n32) f1
  have p0 : 0 < PP Q0 (2 * q) v η δ Λ :=
    pos_of_mul_pos_left (lt_of_lt_of_le two_pos (f3.trans_eq (mul_comm _ _))) (by positivity)
  have hk : kP (2 * q) v η Λ ≤ 2 * kP q v η Λ := by
    refine Nat.ceil_le.2 ?_
    have a : 4 / η * (v * Real.log (1 + q / v) / Λ + 1) ≤ kP q v η Λ := Nat.le_ceil _
    have x0 : (0 : ℝ) ≤ q / v := by positivity
    have b : Real.log (1 + (2 * q : ℕ) / v) ≤ 2 * Real.log (1 + q / v) := by
      have := Real.log_le_log (show 0 < 1 + 2 * ((q : ℝ) / v) by positivity)
        (show _ ≤ (1 + (q : ℝ) / v) ^ 2 by nlinarith)
      rw [Real.log_pow] at this
      push_cast at this ⊢; rwa [mul_div_assoc]
    calc _ ≤ 4 / η * (v * (2 * Real.log (1 + q / v)) / Λ + 2) := by gcongr; norm_num
      _ = 2 * (4 / η * (v * Real.log (1 + q / v) / Λ + 1)) := by ring
      _ ≤ _ := by push_cast; linarith
  have l1 : 0 ≤ Real.log (1 + (Q0 : ℝ)) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hP : PP Q0 (2 * q) v η δ Λ ≤ PP Q0 q v η δ Λ ^ 2 := by
    have hk' : (kP (2 * q) v η Λ : ℝ) ≤ 2 * kP q v η Λ := by exact_mod_cast hk
    have : PP Q0 (2 * q) v η δ Λ ≤ 4 * PP Q0 q v η δ Λ := by
      unfold PP
      calc _ ≤ ((2 * q : ℕ) : ℝ) * (2 * kP q v η Λ) * (Λ + Real.log (1 + Q0)) / (η * δ) := by gcongr
        _ = _ := by push_cast; ring
    nlinarith
  have pw : ∀ a b : ℕ, 2 * a ≤ b → PP Q0 (2 * q) v η δ Λ ^ a ≤ PP Q0 q v η δ Λ ^ b := fun a b hab =>
    calc _ ≤ (PP Q0 q v η δ Λ ^ 2) ^ a := by gcongr
      _ = _ ^ (2 * a) := by rw [pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hab
  exact ⟨p0, pw _ _ (by omega), pw _ _ (by nlinarith [Nat.mul_le_mul_left c hk])⟩

theorem forger_bound_single_all : ForgerBoundSingleAll := by
  refine ⟨4 * 1300, ?_⟩
  intro X Y M R0 R C SK PK S _ _ _ _ _ _ _ sc Q0 v q η δ Λ hb hv hq η0 η1 δ0 δ1 hΛ hM hδ
  obtain ⟨f0⟩ := law_nonempty (Law.pi sc.μ)
  obtain ⟨d0, d1, d2⟩ := dbl (Q0 := Q0) hv hq η0 η1 δ0 δ1 hΛ 1300
  have b0 : 0 ≤ (1 + Q0) * Real.exp Λ := by positivity
  obtain ⟨N, T, A, h0, h1, h2, h3, h4⟩ := forger_floor_oracle X Y M R0 (R × C) SK PK (S × C)
    (sc.cut f0 Q0 q v).lift Q0 q v (2 * q) η δ Λ
    ⟨fun _ => Q.cut_depth .., fun _ _ r => Q.Depth.bind (b := 0) (k := fun s => .ret (s, r.2))
      (fun _ => trivial) (Q.cut_depth ..),
      fun _ _ _ => Q.cut_depth ..⟩ hv (by omega) η0 η1 δ0 δ1 hΛ
    ((mul_le_mul_of_nonneg_left d2 b0).trans hM) (by
      rw [CScheme.lift_good]
      simp only [CScheme.prGoodWorld, CScheme.cut_fix, fun c => Scheme.cut_acc f0 (hb c)]
      exact hδ)
  rw [CScheme.lift_adv _ A h0] at h4
  exact ⟨N, T, _, h1.trans (mul_le_mul_of_nonneg_left d1 b0),
    h2.trans (mul_le_mul_of_nonneg_left d2 (by positivity)), fun k => Early.strip_ok _ _ _ _ (h3 k),
    ((one_div_le_one_div_of_le (pow_pos d0 _) d2).trans h4).trans
      (Law.E_mono _ fun c => Scheme.cut_adv f0 (hb c) _)⟩
end PlainSigFloors
