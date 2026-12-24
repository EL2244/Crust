import MaskedHiding.ClassReadSwap
import MaskedHiding.QuantumSeededLeafDefs
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {B X Y Sn Λ Rc Δ P0 Nn Val Rq Out : Type} [Fintype B] [Fintype X] [Fintype Y] [Nonempty Y]

def QClose (B : Type) [Fintype B] (cls : X → Sn) (Jv : Λ → Prop)
    (K0 K1 : (X → Y) × Λ → Law (Rc × (X → Y) × Λ)) (ε : ℝ) : Prop :=
  ∀ L (T : ℕ) (F0 F1 : Rc × (X → Y) × Λ → Vec B → ℝ) (α β γ : ℝ) (Φ Ψ : (X → Y) → Vec B),
    Jv L → 0 ≤ α → (∀ a, F0 a 0 = 0) → (∀ a, F1 a 0 = 0) → Dg cls T Φ → Dg cls T Ψ →
    (∀ r L' Φ Ψ, Jv L' → Dg cls (T + 1) Φ → Dg cls (T + 1) Ψ →
      ((unif (X → Y)).E fun O => F0 (r, O, L') (Φ O)) - ((unif (X → Y)).E fun O => F1 (r, O, L') (Ψ O))
      ≤ α * nn (fun O => Φ O - Ψ O) + β * nn Φ + γ * nn Ψ) →
    ((unif (X → Y)).E fun O => (K0 (O, L)).E fun a => F0 a (Φ O))
      - ((unif (X → Y)).E fun O => (K1 (O, L)).E fun a => F1 a (Ψ O))
      ≤ α * nn (fun O => Φ O - Ψ O) + (β + α * (T * ε)) * nn Φ + (γ + α * (T * ε)) * nn Ψ

theorem qclose_two {cls : X → Sn} {Jv : Λ → Prop} {K0 K1 : (X → Y) × Λ → Law (Rc × (X → Y) × Λ)} {ε : ℝ}
    (h0 : 0 ≤ ε) (D : Law Δ) (res : Δ → Λ → (X → Y) → Rc × Λ) (x0 x1 : Δ → Λ → (X → Y) → Option X) (j : Sn)
    (two : ∀ u L, Two cls (res u L) (x0 u L) (x1 u L)) (hj : ∀ u L O x, x1 u L O = some x → cls x = j)
    (hJ : ∀ u L O, Jv L → Jv (res u L O).2)
    (k0 : ∀ O L F, Jv L → (K0 (O, L)).E F = D.E fun u => (unif Y).E fun y0 =>
      (fun O' => F ((res u L O').1, O', (res u L O').2)) (up (x0 u L) O y0))
    (k1 : ∀ O L F, Jv L → (K1 (O, L)).E F = D.E fun u => (unif Y).E fun y0 => (unif Y).E fun y =>
      (fun O' => F ((res u L O').1, O', (res u L O').2)) (up (x1 u L) (up (x0 u L) O y0) y))
    (hm : ∀ O L x, Jv L → (D.E fun u => (unif Y).E fun y0 =>
      if x1 u L (up (x0 u L) O y0) = some x then 1 else 0) ≤ ε) : QClose B cls Jv K0 K1 ε := by
  intro L T F0 F1 α β γ Φ Ψ hL hα z0 z1 hΦ hΨ hb
  simp only [k0 _ _ _ hL, k1 _ _ _ hL]
  rw [E_comm _ D, E_comm _ D]
  have a := D.E_mono fun u => two_step (two u L) (fun r O => F0 (r.1, O, r.2)) (fun r O => F1 (r.1, O, r.2))
    (fun _ _ => z0 _) (fun _ _ => z1 _) hα (β := β) (γ := γ)
    (fun O' Φ Ψ h1 h2 => hb (res u L O').1 (res u L O').2 Φ Ψ (hJ u L O' hL) h1 h2) Φ Ψ hΦ hΨ
  rw [E_sub, E_add, E_const, E_mul] at a
  refine a.trans ?_
  have w0 : ∀ (Θ : (X → Y) → Vec B) O x, 0 ≤ wt Θ O x := fun _ _ _ => E_nonneg _ fun _ => sq_nonneg _
  have b : (D.E fun u => (unif (X → Y)).E fun O => (unif Y).E fun y0 =>
      (x1 u L (up (x0 u L) O y0)).elim 0 fun x => (wt Φ O x + wt Ψ O x) / 2) ≤ ε * (T * (nn Φ + nn Ψ)) := by
    rw [E_comm]
    refine (E_mono _ (g := fun O => ε * ∑ x, if cls x = j then (wt Φ O x + wt Ψ O x) / 2 else 0)
      fun O => ?_).trans ?_
    · have := mass_infl (D.bind fun u => (unif Y).map fun y0 => x1 u L (up (x0 u L) O y0)) id (m := ε)
        (fun x => by
          have := hm O L x hL
          simp only [Pr, E_bind, E_map, id]; convert this)
        (fun x => if cls x = j then (wt Φ O x + wt Ψ O x) / 2 else 0)
        fun x => by
          have := w0 Φ O x; have := w0 Ψ O x
          split_ifs <;> positivity
      simp only [E_bind, E_map, id] at this
      refine le_trans (le_of_eq (E_congr _ fun u => E_congr _ fun y0 => ?_)) this
      rcases e : x1 u L (up (x0 u L) O y0) with _ | x
      · rfl
      · simp [hj _ _ _ _ e]
    · rw [E_mul, E_sum]
      refine mul_le_mul_of_nonneg_left ?_ h0
      have e : ∀ x, ((unif (X → Y)).E fun O => if cls x = j then (wt Φ O x + wt Ψ O x) / 2 else 0)
          = ((if cls x = j then infl x Φ else 0) + if cls x = j then infl x Ψ else 0) / 2 := fun x => by
        split_ifs
        · rw [E_div, E_add]; rfl
        · simp
      simp only [e, ← sum_div, sum_add_distrib]
      linarith [hΦ.infl j, hΨ.infl j]
  have := mul_le_mul_of_nonneg_left b hα
  nlinarith

theorem val_zero2 {Pt σ : Type} (rd tick O) (f : Out → σ → ℝ) (A : QAdv B Pt Val Rq Rc Out) :
    ∀ s, A.val rd tick O f s 0 = 0 := by
  induction A with
  | done o => simp [QAdv.val]
  | call x k ih => exact fun s => ih _ _
  | req q k ih => intro s; simp [QAdv.val, ih]
  | query Q k ih => intro s; simp [QAdv.val, ih]
  | meas n M hM k ih => intro s; simp [QAdv.val, ih]

theorem qouter {cls : X → Sn} {Jv : Λ → Prop} {K0 K1 : (X → Y) × Λ → Rq → Law (Rc × (X → Y) × Λ)} {ε : ℝ}
    (h0 : 0 ≤ ε) (hK : ∀ q, QClose B cls Jv (fun s => K0 s q) (fun s => K1 s q) ε) (H0 : P0 → Val)
    (v : Λ → X → Y → Nn → Val) (f : Out → ℝ) {e α β γ : ℝ} (hα : 0 ≤ α)
    (hf : ∀ o (a b : Vec B), e * (‖a‖ ^ 2 * f o) - e * (‖b‖ ^ 2 * f o)
      ≤ α * ‖a - b‖ ^ 2 + β * ‖a‖ ^ 2 + γ * ‖b‖ ^ 2) (T N : ℕ) (A : QAdv B (P0 ⊕ X × Nn) Val Rq Rc Out) :
    ∀ (n c r : ℕ) L (Φ Ψ : (X → Y) → Vec B), A.Samp T c n → r + n ≤ N → Jv L → Dg cls (c + r) Φ →
      Dg cls (c + r) Ψ →
      ((unif (X → Y)).E fun O => e * A.val (rdO H0 v) (fun s _ => s) K0 (fun o _ => f o) (O, L) (Φ O))
        - ((unif (X → Y)).E fun O => e * A.val (rdO H0 v) (fun s _ => s) K1 (fun o _ => f o) (O, L) (Ψ O))
      ≤ α * nn (fun O => Φ O - Ψ O) + (β + α * (n * ((T + N) * ε))) * nn Φ
        + (γ + α * (n * ((T + N) * ε))) * nn Ψ := by
  induction A with
  | done o =>
    intro n c r L Φ Ψ _ _ _ _ _
    have := (unif (X → Y)).E_mono fun h => hf o (Φ h) (Ψ h)
    rw [E_sub, E_add, E_add, E_mul _ α, E_mul _ β, E_mul _ γ] at this
    have p : 0 ≤ α * (n * ((T + N) * ε)) := by positivity
    have a := mul_nonneg p (nn_nonneg Φ)
    have b := mul_nonneg p (nn_nonneg Ψ)
    simp only [QAdv.val]
    unfold nn at *
    linarith
  | call p k ih =>
    intro n c r L Φ Ψ hA hr hL hΦ hΨ
    have one : One cls fun O : X → Y => rdO H0 v (O, L) p := fun j g => by
      rcases p with p | ⟨x, ν⟩
      · exact ⟨∅, by simp, fun _ _ _ => rfl⟩
      · exact ⟨{x}, by simp, fun O O' k => by simp only [rdO, pc, k x (mem_singleton_self x)]⟩
    refine branch (res := fun O => rdO H0 v (O, L) p)
      (fun y O ψ => e * (k y).val (rdO H0 v) (fun s _ => s) K0 (fun o _ => f o) (O, L) ψ)
      (fun y O ψ => e * (k y).val (rdO H0 v) (fun s _ => s) K1 (fun o _ => f o) (O, L) ψ)
      (fun _ _ => by simp [val_zero2]) (fun _ _ => by simp [val_zero2]) Φ Ψ fun O' => ?_
    refine ih _ n (c + 1) r L _ _ (hA _) hr hL ?_ ?_
    · rw [add_right_comm]
      exact Dg.sel one (fun y O => if y = rdO H0 v (O', L) p then Φ O else 0) fun y => hΦ.ite _
    · rw [add_right_comm]
      exact Dg.sel one (fun y O => if y = rdO H0 v (O', L) p then Ψ O else 0) fun y => hΨ.ite _
  | query Q k ih =>
    intro n c r L Φ Ψ hA hr hL hΦ hΨ
    have dq : ∀ Θ : (X → Y) → Vec B, Dg cls (c + r) Θ →
        Dg cls (c + Q.s + r) fun O => Q.U (rdO H0 v (O, L)) (Θ O) := fun Θ h j g => by
      have := deg_query (Pt := X) (Val := Y)
        { s := Q.s, pts := fun b => (Q.pts b).filterMap fun p => p.getRight?.map Prod.fst
          act := fun O => Q.act (rdO H0 v (pc cls j g O, L))
          len := fun b => (List.length_filterMap_le _ _).trans (Q.len b)
          loc := fun O O' b k => Q.loc _ _ b fun p hp => by
            rcases p with p | ⟨x, ν⟩
            · rfl
            · simp only [rdO, pc, k x (List.mem_filterMap.mpr ⟨_, hp, rfl⟩)] } _ (h j g)
      exact Deg.mono (by simp only; omega) this
    have := ih n (c + Q.s) r L _ _ hA hr hL (dq Φ hΦ) (dq Ψ hΨ)
    simp only [nn, ← map_sub, LinearIsometryEquiv.norm_map] at this
    exact this
  | meas m M hM k ih =>
    intro n c r L Φ Ψ hA hr hL hΦ hΨ
    have := sum_le_sum fun i (_ : i ∈ univ) => ih i n c r L (fun O => M i (Φ O)) (fun O => M i (Ψ O)) (hA i) hr hL
      (fun j g => deg_meas (M i) _ (hΦ j g)) (fun j g => deg_meas (M i) _ (hΨ j g))
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, nn, ← map_sub, ← E_sum, hM] at this
    exact this
  | req q k ih =>
    intro n c r L Φ Ψ hA hr hL hΦ hΨ
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hA.1; omega⟩
    simp only [QAdv.val, ← E_mul]
    refine (hK q L (c + r) (fun a ψ => e * (k a.1).val (rdO H0 v) (fun s _ => s) K0 (fun o _ => f o) a.2 ψ)
      (fun a ψ => e * (k a.1).val (rdO H0 v) (fun s _ => s) K1 (fun o _ => f o) a.2 ψ) α
      (β + α * (n * ((T + N) * ε))) (γ + α * (n * ((T + N) * ε))) Φ Ψ hL hα
      (fun _ => by simp [val_zero2]) (fun _ => by simp [val_zero2]) hΦ hΨ
      fun r' L' Φ' Ψ' hL' h1 h2 => ih r' n c (r + 1) L' Φ' Ψ' (hA.2.2 _) (by omega) hL' h1 h2).trans ?_
    have : ((c + r : ℕ) : ℝ) ≤ T + N := by have := hA.2.1; exact_mod_cast (by omega : c + r ≤ T + N)
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this h0) hα
    have a := mul_le_mul_of_nonneg_right this (nn_nonneg Φ)
    have b := mul_le_mul_of_nonneg_right this (nn_nonneg Ψ)
    push_cast at *; linarith

theorem qouter_abs {cls : X → Sn} {Jv : Λ → Prop} {K0 K1 : (X → Y) × Λ → Rq → Law (Rc × (X → Y) × Λ)} {ε : ℝ}
    (h0 : 0 ≤ ε) (hK : ∀ q, QClose B cls Jv (fun s => K0 s q) (fun s => K1 s q) ε) (H0 : P0 → Val)
    (v : Λ → X → Y → Nn → Val) {T N : ℕ} (A : QAdv B (P0 ⊕ X × Nn) Val Rq Rc Bool) (hA : A.Samp T 0 N)
    (L) (hL : Jv L) (ψ : Vec B) (hψ : ‖ψ‖ = 1) :
    |((unif (X → Y)).E fun O => A.win (rdO H0 v) K0 (O, L) ψ)
      - (unif (X → Y)).E fun O => A.win (rdO H0 v) K1 (O, L) ψ| ≤ √(2 * (N * ((T + N) * ε))) := by
  have d : Dg cls (0 + 0) fun _ : X → Y => ψ := fun j g =>
    Submodule.subset_span ⟨∅, by simp, fun _ _ _ => rfl⟩
  have key : ∀ e : ℝ, |e| ≤ 1 → e * ((unif (X → Y)).E fun O => A.win (rdO H0 v) K0 (O, L) ψ)
      - e * ((unif (X → Y)).E fun O => A.win (rdO H0 v) K1 (O, L) ψ) ≤ √(2 * (N * ((T + N) * ε))) :=
    fun e he => le_sqrt_of (by positivity) fun t ht => by
      have := qouter h0 hK H0 v (fun o => if o = true then 1 else 0) (e := e) (α := 1 / (4 * t))
        (β := t / 2 + e / 2) (γ := t / 2 - e / 2) (by positivity)
        (fun o (a b : Vec B) => base_ineq he ht (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) a b)
        T N A N 0 0 L _ _ hA (by omega) hL d d
      simp only [nn, sub_self, norm_zero, hψ, E_const, E_mul] at this
      refine this.trans (le_of_eq ?_)
      field_simp; ring
  have a := key 1 (by simp)
  have b := key (-1) (by simp)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem samp_of {Pt : Type} (T C : ℕ) (A : QAdv B Pt Val Rq Rc Out) : ∀ d T' C' N N' t c, N ≤ N' →
    A.Total d T' C' N → A.Early T C t c → A.Samp (T + C) (t + c) N' := by
  induction A with
  | done o => intros; trivial
  | call x k ih => exact fun d T' C' N N' t c h ⟨C2, _, a⟩ b y => ih y d T' C2 N N' t (c + 1) h (a y) (b y)
  | req q k ih =>
    intro d T' C' N N' t c h ⟨N2, a1, a⟩ b
    simp only [if_true] at a1
    exact ⟨by omega, add_le_add b.1 b.2.1, fun r => ih r d T' C' N2 _ t c (by omega) (a r) (b.2.2 r)⟩
  | query Q k ih =>
    intro d T' C' N N' t c h ⟨d2, T2, _, _, a⟩ b
    have := ih d2 T2 C' N N' (t + Q.s) c h a b
    rwa [add_right_comm] at this
  | meas n M hM k ih => exact fun d T' C' N N' t c h a b i => ih i d T' C' N N' t c h (a i) (b i)

theorem win_map {Pt σ σ' : Type} {rd : σ → Pt → Val} {O : σ → Rq → Law (Rc × σ)} {rd' : σ' → Pt → Val}
    {O' : σ' → Rq → Law (Rc × σ')} (h : σ → σ') (hr : ∀ s, rd' (h s) = rd s)
    (hO : ∀ s q, O' (h s) q = (O s q).map fun a => (a.1, h a.2)) (A : QAdv B Pt Val Rq Rc Bool) :
    ∀ s ψ, A.win rd' O' (h s) ψ = A.win rd O s ψ := by
  unfold QAdv.win
  induction A with
  | done o => intro s ψ; rfl
  | call x k ih => intro s ψ; simp only [QAdv.val, hr, ih]
  | req q k ih => intro s ψ; simp only [QAdv.val, hO, E_map, ih]
  | query Q k ih => intro s ψ; simp only [QAdv.val, hr, ih]
  | meas n M hM k ih => intro s ψ; simp only [QAdv.val, ih]
end MaskedHiding
