import MaskedHiding.InverseCloseness
import MaskedHiding.QuantumHiddenSetMeans
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {B X Y Sn Λ Rc Pt Ans Rq Out : Type} [Fintype B] [Fintype X] [Fintype Y] [Nonempty Y]

theorem done_ineq (a b : Vec B) {t r f : ℝ} (ht : 0 < t) (hr : 1 ≤ r) (hf : -1 ≤ f ∧ f ≤ 1) :
    ‖a‖ ^ 2 * f - ‖b‖ ^ 2 * f ≤ r / t * ‖a - b‖ ^ 2 + t / 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have := QAdv.leaf_ineq a b ht hr
  have k : (‖a‖ ^ 2 - ‖b‖ ^ 2) * f ≤ |‖a‖ ^ 2 - ‖b‖ ^ 2| * 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr hf) (abs_nonneg _)
  have e : r / t * ‖a - b‖ ^ 2 = r * ‖a - b‖ ^ 2 / t := by ring
  linarith

theorem iouter {cls : X → Sn} {K0 K1 : (X → Y) × Λ → Rq → Law (Rc × (X → Y) × Λ)} {δ η t D ξ : ℝ} {Cd : X → Prop} (hξ : (univ.filter Cd).card * η ≤ ξ)
    (h0 : 0 ≤ δ) (η0 : 0 ≤ η) (ht : 0 < t) (hK : ∀ q, IClose B cls Cd (fun s => K0 s q) (fun s => K1 s q) δ)
    (rd : (X → Y) × Λ → Pt → Ans) (dep : Pt → Ans → Option X)
    (hrd : ∀ L p, Sens (fun O => rd (O, L) p) (fun a => (dep p a).toFinset) η)
    (f : Out → ℝ) (hf : ∀ o, -1 ≤ f o ∧ f o ≤ 1) (T C N : ℕ) (A : QAdv B Pt Ans Rq Rc Out) :
    ∀ (d T' C' n tt c r : ℕ) (e : ℝ) Q L (Φ Ψ : (X → Y) → Vec B), A.Total d T' C' n → A.Early T C tt c →
      r + n ≤ N → (∀ z, ¬ Cd z → z ∈ Q) ∧ Sm cls (Q.filter Cd) (c + r) → 0 < e → e + d ≤ D → D ≤ 2 * e →
      ((unif (X → Y)).E fun O => A.val rd (fun s _ => s) K0 (fun o _ => f o) (O, L) (Φ O))
        - ((unif (X → Y)).E fun O => A.val rd (fun s _ => s) K1 (fun o _ => f o) (O, L) (Ψ O))
      ≤ Pot (1 / t) (t / 2 + n * ((C + N) * δ + 1 / t * δ / 2 * (4 * D * (1 + ξ) * (T - tt : ℕ)
          + 4 * ξ * (C - c : ℕ)))) (n * (1 / t * δ / 2) * (D / e)) Q Φ Ψ := by
  have hF : ∀ (A : QAdv B Pt Ans Rq Rc Out) s u v, A.val rd (fun s _ => s) K0 (fun o _ => f o) s u
      - A.val rd (fun s _ => s) K1 (fun o _ => f o) s v ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := fun A s u v => by
    linarith [(QAdv.val_abs rd (fun s _ => s) K0 (fun o _ => hf o) A s u).2,
      (QAdv.val_abs rd (fun s _ => s) K1 (fun o _ => hf o) A s v).1]
  have hk : ∀ Q : Finset X, (∀ z, ¬ Cd z → z ∈ Q) → (univ.filter (· ∉ Q)).card * η ≤ ξ := fun Q h =>
    le_trans (mul_le_mul_of_nonneg_right (by
      exact_mod_cast card_le_card fun z hz => mem_filter.mpr ⟨mem_univ _, by
        by_contra k; exact (mem_filter.mp hz).2 (h z k)⟩) η0) hξ
  obtain ⟨a, ha⟩ : ∃ a, a = 1 / t * δ / 2 := ⟨_, rfl⟩
  have ξ0 : 0 ≤ ξ := le_trans (by positivity) hξ
  have a0 : 0 ≤ a := by rw [ha]; positivity
  rw [← ha]
  induction A with
  | done o =>
    intro d T' C' n tt c r e Q L Φ Ψ _ _ _ _ he h1 h2
    have D0 : 0 < D := by have : (0:ℝ) ≤ d := by positivity
                          linarith
    refine le_trans ?_ (Pot_mono (β := t / 2) (κ := 0) (le_add_of_nonneg_right (by positivity)) (by positivity) _ _ _)
    have := (unif (X → Y)).E_mono fun h => done_ineq (Φ h) (Ψ h) ht le_rfl (hf o)
    rw [E_sub, E_add, E_mul, E_mul, E_add] at this
    simpa only [Pot, zero_mul, add_zero, nn, QAdv.val] using this
  | call p k ih =>
    intro d T' C' n tt c r e Q L Φ Ψ hA hE hr hQ he h1 h2
    have D0 : 0 < D := by have : (0:ℝ) ≤ d := by positivity
                          linarith
    have gen : ∀ n' : ℕ, n' ≤ n → (∀ y, ∃ C2, (k y).Total d T' C2 n') → _ := fun n' hn h =>
      branch2 η0 (hrd L p) Q (hk Q hQ.1) (fun _ => False)
      (fun y O ψ => (k y).val rd (fun s _ => s) K0 (fun o _ => f o) (O, L) ψ)
      (fun y O ψ => (k y).val rd (fun s _ => s) K1 (fun o _ => f o) (O, L) ψ)
      (fun _ _ => val_zero2 ..) (fun _ _ => val_zero2 ..) (fun _ _ => hF _ _) (by positivity) (by positivity)
      (fun O' _ Φ Ψ => ih _ d T' _ n' tt (c + 1) r e _ L Φ Ψ (h _).choose_spec (hE _) (by omega)
        ⟨fun z k => mem_union_left _ (hQ.1 z k), fun j => by
          rcases dep p (rd (O', L) p) with _ | x
          · have := hQ.2 j; simp only [Option.toFinset_none, union_empty]; omega
          · have := hQ.2.ins x j; have := hQ.2 j
            rw [Option.toFinset_some, union_singleton, filter_insert Cd]; split_ifs <;> omega⟩ he h1 h2) Φ fun _ => Ψ
    have w : ((unif (X → Y)).E fun O => Wq (Q ∪ (dep p (rd (O, L) p)).toFinset) Ψ O) ≤ Iq Q Ψ :=
      E_mono _ fun O => Wq_mono subset_union_left _ _
    simp only [if_false, E_mul] at gen
    have gen2 : ∀ n' : ℕ, n' ≤ n → (∀ y, ∃ C2, (k y).Total d T' C2 n') → _ ≤ Pot _ _ _ Q Φ Ψ := fun n' hn h =>
      (gen n' hn h).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl w) (by positivity)))
    obtain ⟨C2, -, hA⟩ := hA
    by_cases cc : c < C
    · refine (gen2 n le_rfl fun y => ⟨C2, hA y⟩).trans (Pot_mono ?_ le_rfl _ _ _)
      have : ((C - c : ℕ) : ℝ) = (C - (c + 1) : ℕ) + 1 := by exact_mod_cast (by omega : C - c = C - (c + 1) + 1)
      rw [this]
      have k : D / e ≤ 2 := (div_le_iff₀ he).mpr h2
      have := mul_le_mul_of_nonneg_left k (show 0 ≤ n * a * (2 * ξ) by positivity)
      nlinarith
    · refine (gen2 0 (by omega) fun y => ⟨C2, late0 T C _ _ _ _ _ _ _ (Or.inr (by omega)) (hA y) (hE y)⟩).trans
        (Pot_mono ?_ ?_ _ _ _) <;> simp only [Nat.cast_zero, zero_mul, add_zero]
      · exact le_add_of_nonneg_right (by positivity)
      · positivity
  | query Qr k ih =>
    intro d T' C' n tt c r e Q L Φ Ψ ⟨d2, T2, a1, _, hA⟩ hE hr hQ he h1 h2
    have D0 : 0 < D := by have : (0:ℝ) ≤ d := by positivity
                          linarith
    have a1 : (d2 : ℝ) + 1 ≤ d := by simp only [if_true] at a1; exact_mod_cast a1
    have gen := fun (n' : ℕ) (hn : n' ≤ n) h => ih d2 T2 C' n' (tt + Qr.s) c r (e + 1) Q L
      (fun O => Qr.U (rd (O, L)) (Φ O)) (fun O => Qr.U (rd (O, L)) (Ψ O)) h hE (by omega) hQ (by linarith)
      (by linarith) (by linarith)
    simp only [Pot, nn, ← map_sub, LinearIsometryEquiv.norm_map] at gen
    by_cases cc : tt + Qr.s ≤ T
    · refine (gen n le_rfl hA).trans ?_
      have : ((T - tt : ℕ) : ℝ) = (T - (tt + Qr.s) : ℕ) + Qr.s := by
        exact_mod_cast (by omega : T - tt = T - (tt + Qr.s) + Qr.s)
      rw [this]
      have := mul_le_mul_of_nonneg_left (add_le_add (Iq_query (fun O => rd (O, L)) dep η0 he (hrd L) Qr Q ξ0 (hk Q hQ.1) Φ)
        (Iq_query (fun O => rd (O, L)) dep η0 he (hrd L) Qr Q ξ0 (hk Q hQ.1) Ψ)) (show 0 ≤ n * a * D by positivity)
      simp only [Pot, nn, div_eq_mul_inv] at this ⊢
      linarith
    · refine le_trans ?_ (Pot_mono (β := t / 2) (κ := 0) (le_add_of_nonneg_right (by positivity)) (by positivity) _ _ _)
      have := gen 0 (by omega) (late0 T C _ _ _ _ _ _ _ (Or.inl (by omega)) hA hE)
      simpa only [Pot, nn, Nat.cast_zero, zero_mul, add_zero, QAdv.val] using this
  | meas m M hM k ih =>
    intro d T' C' n tt c r e Q L Φ Ψ hA hE hr hQ he h1 h2
    have := sum_le_sum fun i (_ : i ∈ univ) => ih i d T' C' n tt c r e Q L (fun O => M i (Φ O))
      (fun O => M i (Ψ O)) (hA i) (hE i) hr hQ he h1 h2
    have iq : ∀ Θ : (X → Y) → Vec B, ∑ i, Iq Q (fun O => M i (Θ O)) = Iq Q Θ := fun Θ => by
      unfold Iq Wq; rw [← E_sum]
      refine E_congr _ fun O => ?_
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      split_ifs
      · simp
      · simp only [wt, ← map_sub, ← E_sum, hM]
    simp only [Pot, sum_add_distrib, sum_sub_distrib, ← mul_sum, nn, ← map_sub, ← E_sum, hM, iq] at this
    exact this
  | req q k ih =>
    intro d T' C' n tt c r e Q L Φ Ψ ⟨n', a1, hA⟩ hE hr hQ he h1 h2
    have D0 : e ≤ D := by have : (0:ℝ) ≤ d := by positivity
                          linarith
    have D1 : 0 < D := by linarith
    simp only [if_true] at a1
    refine (hK q L Q (c + r) (fun a ψ => (k a.1).val rd (fun s _ => s) K0 (fun o _ => f o) a.2 ψ)
      (fun a ψ => (k a.1).val rd (fun s _ => s) K1 (fun o _ => f o) a.2 ψ) _ _ _ Φ Ψ hQ.2 (by positivity)
      (by positivity) (by positivity) (fun _ => val_zero2 ..) (fun _ => val_zero2 ..) (fun _ => hF _ _)
      fun r' L' Q' Φ' Ψ' sub hQ' => ih r' d T' C' n' tt c (r + 1) e Q' L' Φ' Ψ' (hA _) (hE.2.2 _) (by omega) ⟨fun z k => sub (hQ.1 z k), hQ'⟩
        he h1 h2).trans (Pot_mono ?_ ?_ _ _ _)
    · have h3 : ((c + r : ℕ) : ℝ) ≤ C + N := by have := hE.2.1; exact_mod_cast (by omega : c + r ≤ C + N)
      have h4 : (n' : ℝ) + 1 ≤ n := by exact_mod_cast a1
      have h5 := mul_le_mul_of_nonneg_right h3 h0
      have h6 : 0 ≤ a * (4 * D * (1 + ξ) * (T - tt : ℕ) + 4 * ξ * (C - c : ℕ)) := by positivity
      have h7 := mul_le_mul_of_nonneg_right h4 (add_nonneg (show 0 ≤ ((C : ℝ) + N) * δ by positivity) h6)
      linarith
    · have h4 : (n' : ℝ) + 1 ≤ n := by exact_mod_cast a1
      have h5 := mul_le_mul_of_nonneg_left ((one_le_div he).mpr D0) a0
      have h7 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ a * (D / e) by positivity)
      rw [← ha]; linarith

theorem iouter_abs {cls : X → Sn} {K0 K1 : (X → Y) × Λ → Rq → Law (Rc × (X → Y) × Λ)} {δ η ξ : ℝ} {Cd : X → Prop} (hξ : (univ.filter Cd).card * η ≤ ξ)
    (h0 : 0 ≤ δ) (η0 : 0 ≤ η) (hK : ∀ q, IClose B cls Cd (fun s => K0 s q) (fun s => K1 s q) δ)
    (rd : (X → Y) × Λ → Pt → Ans) (dep : Pt → Ans → Option X)
    (hrd : ∀ L p, Sens (fun O => rd (O, L) p) (fun a => (dep p a).toFinset) η) {d T C T' C' N : ℕ} (hd : 0 < d)
    (A : QAdv B Pt Ans Rq Rc Bool) (hA : A.Total d T' C' N) (hE : A.Early T C 0 0) (L) {ψ : Vec B} (hψ : ‖ψ‖ = 1) :
    |((unif (X → Y)).E fun O => A.win rd K0 (O, L) ψ) - (unif (X → Y)).E fun O => A.win rd K1 (O, L) ψ|
      ≤ √(N * δ * (8 * d * (1 + ξ) * T + 4 * ξ * C)) + N * ((C + N) * δ) := by
  have ξ0 : 0 ≤ ξ := le_trans (by positivity) hξ
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have key : ∀ c : ℝ, c = 1 ∨ c = -1 → c * (((unif (X → Y)).E fun O => A.win rd K0 (O, L) ψ)
      - (unif (X → Y)).E fun O => A.win rd K1 (O, L) ψ) - N * ((C + N) * δ)
      ≤ √(2 * (N * δ * (8 * d * (1 + ξ) * T + 4 * ξ * C) / 2)) :=
    fun c hc => le_sqrt_of (by positivity) fun t ht => by
      have := iouter (t := 2 * t) (D := 2 * d) hξ h0 η0 (by linarith) hK rd dep hrd
        (fun o => 2 * c * (if o = true then 1 else 0) + -c)
        (fun o => by rcases hc with rfl | rfl <;> split_ifs <;> norm_num) T C N A d T' C' N 0 0 0 d (univ.filter fun z => ¬ Cd z) L
        (fun _ => ψ) (fun _ => ψ) hA hE (by omega) ⟨by simp, fun j => by simp [filter_filter]⟩ d0 (by linarith) le_rfl
      simp only [QAdv.val_aff rd _ _ fun (o : Bool) _ => if o = true then (1 : ℝ) else 0, Pot, nn, Iq, Wq, wt,
        sub_self, norm_zero, hψ, E_const, E_mul, E_add, Nat.sub_zero] at this
      have z : (unif (X → Y)).E (Wq (univ.filter fun z => ¬ Cd z) fun _ : X → Y => ψ) = 0 := by unfold Wq; simp [wt]
      rw [z] at this
      unfold QAdv.win
      have e : N * δ * (8 * d * (1 + ξ) * T + 4 * ξ * C) / 2 / (2 * t)
        = N * (1 / (2 * t) * δ / 2 * (4 * (2 * d) * (1 + ξ) * T + 4 * ξ * C)) := by
        ring
      rw [e]; linarith
  rw [mul_div_cancel₀ _ (two_ne_zero)] at key
  have a := key 1 (Or.inl rfl)
  have b := key (-1) (Or.inr rfl)
  exact abs_le.mpr ⟨by linarith, by linarith⟩
end MaskedHiding
