import MaskedHiding.TrueCoinHops
import MaskedHiding.WitnessGameDefs
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law

section LineCount
variable {X Y B Out : Type} [Finite X] [Finite Y] [Nonempty Y]
theorem query_sd_expect {μ : ℝ} (h0 : 0 ≤ μ) (T : ℕ) (f : Out → ℝ) (f0 : ∀ o, 0 ≤ f o) (f1 : ∀ o, f o ≤ 1)
    (A : Alg X Y B Out) : ∀ (n c : ℕ) (Q : Finset X) g, A.Ok μ T n c → Q.card ≤ c →
      ((unif (X → Y)).E fun O => (A.run true (pw Q g O)).E f)
        - ((unif (X → Y)).E fun O => (A.run false (pw Q g O)).E f) ≤ n * (T * μ) := by
  induction A with
  | done o => intro n c Q g _ _; simp only [Alg.run, sub_self]; positivity
  | call x k ih =>
    intro n c Q g h hQ
    obtain ⟨ν, hν⟩ := reveal Q g x
    rw [hν fun O => ((Alg.call x k).run true O).E f, hν fun O => ((Alg.call x k).run false O).E f]
    refine E_sub_le _ fun y => ?_
    simp only [Alg.run, pw_ins]
    exact ih y n (c + 1) _ _ (h y) ((card_insert_le _ _).trans (by omega))
  | coin ν k ih =>
    intro n c Q g h hQ
    simp only [Alg.run, E_bind]
    rw [E_comm _ ν, E_comm _ ν]
    exact E_sub_le _ fun b => ih b n c Q g (h b) hQ
  | samp ν k ih =>
    intro n c Q g h hQ
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := h.1; omega⟩
    simp only [Alg.run, E_bind, if_true, Bool.false_eq_true, if_false]
    rw [E_comm _ ν, E_comm _ ν, ← E_sub]
    refine (E_mono _ (g := fun a => n * (T * μ) + ∑ x ∈ Q, if a.1 = x then 1 else 0) fun a => ?_).trans ?_
    · rw [sum_ite_eq]
      split_ifs with c1
      · have u := (unif (X → Y)).E_le fun O => (unif Y).E_le fun y =>
          ((k a).run true (Function.update (pw Q g O) a.1 y)).E_le f1
        have v := (unif (X → Y)).E_nonneg fun O => ((k a).run false (pw Q g O)).E_nonneg f0
        have : (0 : ℝ) ≤ n * (T * μ) := by positivity
        linarith
      · rw [E_comm]
        simp only [upd_pw]
        rw [← E_pw g c1 fun O => ((k a).run true O).E f, add_zero]
        exact ih a n c Q g (h.2.2.2 a) hQ
    · rw [E_add, E_const, E_sum]
      have := sum_le_card_nsmul Q (fun x => ν.E fun a => if a.1 = x then 1 else 0) μ fun x _ => h.2.2.1 x
      have b : (Q.card : ℝ) ≤ T := by exact_mod_cast hQ.trans h.2.1
      have := mul_le_mul_of_nonneg_right b h0
      rw [nsmul_eq_mul] at *
      push_cast; linarith

theorem query_sd_bound {μ : ℝ} (h0 : 0 ≤ μ) {T N : ℕ} (A : Alg X Y B Out) (h : A.Ok μ T N 0) :
    SD ((unif _).bind (A.run false)) ((unif _).bind (A.run true)) ≤ N * T * μ :=
  SD_le fun f f0 f1 => by
    have := query_sd_expect h0 T f f0 f1 A N 0 ∅ (fun _ => Classical.arbitrary Y) h (by simp)
    simpa only [pw_empty, E_bind, mul_assoc] using this
end LineCount

section wi
variable {Val Nn Sn St Wd Rc X P0 Out : Type} [LinearOrder Nn] {W Ω Msg J A V Z : X → Type}
  [∀ x, AddCommGroup (A x)] [∀ x, AddCommGroup (V x)] [∀ x, Fintype (J x)] [∀ x, Fintype (A x)]
  [∀ x, Finite (Z x)]
  (I : ∀ x, Iop (W x) (Ω x) (Msg x) Val Nn Sn St (J x) (A x) (V x))
  (K : (P0 → Val) → ∀ x, Hsh (Msg x) Val Nn St Wd (J x) (A x) (V x) (Z x) Rc)
theorem wi_true {m : X → ℝ} {e : ℝ} {N : ℕ} (hH : ∀ x, (I x).HypWI (m x)) (e0 : 0 ≤ e)
    (hn : ∀ x, Fintype.card (J x) * (Nat.card (Z x) * m x) ≤ e) (H) (𝒜 : Adv _ Val _ Rc Out)
    (hN : 𝒜.Reqs N) : SD (WI I K H false 𝒜) (WI I K H true 𝒜) ≤ √(2 * (N * e)) := by
  have d : ∀ b, DV (WI I K H b 𝒜) (𝒜.play (fun _ => H) (fun t q => iatt (I q.1) (K (fun p => H (.inl p)) q.1)
      ((I q.1).P (q.2 false).1) (fun t as x => (t, (I q.1).search as fun ν => H (.inr (x, ν)))) ()) ()) (N * e) := by
    intro b
    refine Adv.play_dv _ e0 (fun s q => ?_) 𝒜 N () hN
    rw [iatt_law _ _ _ ((I q.1).P (q.2 b).1) (I q.1).InP trivial _
      (fun t as x a hi e g => ⟨hi, search_pass _ e, g⟩)
      fun cs hi hl => (hH _).law _ _ cs (q.2 false).2 (q.2 b).2 hi hl]
    exact (att_dv _ _ (hH _).key (hH _).salt ((hH _).cols _ (q.2 b).2) _ _).mono (hn _)
  refine SD_le fun f f0 f1 => ?_
  have a := (d false).pinsker f f0 f1
  have b := (d true).pinsker f f0 f1
  have := chain4 (t := 0) a (abs_nonpos_iff.mpr (sub_self _)) (abs_nonpos_iff.mpr (sub_self _)) b
  rw [← two_sqrt]; simpa using this
end wi
end MaskedHiding
