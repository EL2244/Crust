import MaskedHiding.OuterCloseness
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {τ τ' An : Type}

theorem loop_map {F : τ → List An → τ × Option An} {F' : τ' → List An → τ' × Option An} (h : τ → τ')
    (ok : List An → Prop) (n : ℕ)
    (hF : ∀ t as, as.length < n → F' (h t) as = (h (F t as).1, (F t as).2)) :
    ∀ k t as, as.length + k = n → loop F' ok k (h t) as = (h (loop F ok k t as).1, (loop F ok k t as).2)
  | 0, _, _, _ => rfl
  | k + 1, t, as, e => by
    simp only [loop, hF t as (by omega)]
    rcases (F t as).2 with _ | a
    · rfl
    · simp only [Option.elim_some]
      split_ifs
      · exact loop_map h ok n hF k _ _ (by simp; omega)
      · rfl

def acc (F : τ → List An → τ × Option An) (ok : List An → Prop) (φ : List An → ℝ) :
    ℕ → τ → List An → ℝ
  | 0, _, _ => 0
  | k + 1, t, as => φ as + (F t as).2.elim 0 fun a =>
      if ok (a :: as) then acc F ok φ k (F t as).1 (a :: as) else 0

theorem acc_nonneg (F : τ → List An → τ × Option An) (ok) {φ : List An → ℝ} (h : ∀ as, 0 ≤ φ as) :
    ∀ k t as, 0 ≤ acc F ok φ k t as
  | 0, _, _ => le_rfl
  | k + 1, t, as => by
    refine add_nonneg (h _) ?_
    rcases (F t as).2 with _ | a
    · exact le_rfl
    · simp only [Option.elim_some]; split_ifs
      · exact acc_nonneg F ok h k _ _
      · exact le_rfl

theorem acc_add (F : τ → List An → τ × Option An) (ok) (φ ψ : List An → ℝ) :
    ∀ k t as, acc F ok (fun as => φ as + ψ as) k t as = acc F ok φ k t as + acc F ok ψ k t as
  | 0, _, _ => by simp [acc]
  | k + 1, t, as => by
    simp only [acc]
    rcases (F t as).2 with _ | a
    · simp
    · simp only [Option.elim_some]; split_ifs
      · rw [acc_add F ok φ ψ k]; ring
      · ring

theorem acc_late (F : τ → List An → τ × Option An) (ok) {φ : List An → ℝ} {i : ℕ}
    (h : ∀ as, as.length ≠ i → φ as = 0) : ∀ k t as, i < as.length → acc F ok φ k t as = 0
  | 0, _, _, _ => rfl
  | k + 1, t, as, hi => by
    simp only [acc, h as (by omega)]
    rcases (F t as).2 with _ | a
    · simp
    · simp [acc_late F ok h k _ (a :: as) (by simp; omega)]

/-- a term at step i + 1 that is bounded whatever step i answers -/
theorem acc_next (F : τ → List An → τ × Option An) (ok) {φ : List An → ℝ} {i : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ as, as.length ≠ i + 1 → φ as = 0)
    (h2 : ∀ t as a, as.length = i → (F t as).2 = some a → φ (a :: as) ≤ B) :
    ∀ k t as, as.length ≤ i + 1 → φ as ≤ B → acc F ok φ k t as ≤ B
  | 0, _, _, _, _ => hB
  | k + 1, t, as, hi, hφ => by
    simp only [acc]
    rcases e : (F t as).2 with _ | a
    · simpa using hφ
    · simp only [Option.elim_some]
      by_cases c : as.length = i + 1
      · simpa [acc_late F ok h k _ (a :: as) (by simp; omega)] using hφ
      · rw [h as c, zero_add]; split_ifs
        · refine acc_next F ok hB h h2 k _ _ (by simp; omega) ?_
          by_cases c' : as.length = i
          · exact h2 t as a c' e
          · rw [h _ (by simpa using c')]; exact hB
        · exact hB

section inner
variable {X Y Sn Λ : Type}
def G0 (Wf : Λ → List An → X → Y → Λ × Option An) (t : (X → Y) × Λ) (as : List An) (x : X) :
    ((X → Y) × Λ) × Option An := ((t.1, (Wf t.2 as x (t.1 x)).1), (Wf t.2 as x (t.1 x)).2)
def G1 (cls : X → Sn) (fr : ℕ → Prop) (Wf : Λ → List An → X → Y → Λ × Option An) (ρ : Sn → Y)
    (t : (X → Y) × Λ) (as : List An) (x : X) : ((X → Y) × Λ) × Option An :=
  G0 Wf (if fr as.length then Function.update t.1 x (ρ (cls x)) else t.1, t.2) as x

variable [Finite X] [Finite Y] [Nonempty Y] [Finite Sn]
theorem inner {cls : X → Sn} {Jv : Λ → Finset X → Prop} {fr : ℕ → Prop}
    {W0 W1 : Λ → List An → X → Y → Λ × Option An} {num : ℕ → Sn} {n : ℕ}
    (hnum : ∀ i < n, ∀ j < n, num i = num j → i = j)
    (hW : ∀ L Q as x l, Jv L Q → (fr as.length → x ∉ Q) → W1 L as x l = W0 L as x l)
    (hJ : ∀ L Q as x l, Jv L Q → Jv (W0 L as x l).1 (insert x Q))
    (p : List An → X) (hp : ∀ as, cls (p as) = num as.length) (ok : List An → Prop)
    (Q0 : Finset X) (T : ℕ) (hQ0 : Sm cls Q0 T)
    (F0 F1 : ((X → Y) × Λ) × List An × Option An → ℝ) (b : ℝ) (f0 : ∀ a, F0 a ≤ 1) (f1 : ∀ a, 0 ≤ F1 a)
    (b0 : 0 ≤ b)
    (hb : ∀ r Q' g' L', Sm cls Q' (T + 1) → Jv L' Q' →
      ((unif (X → Y)).E fun O => F0 ((pw Q' g' O, L'), r))
        - ((unif (X → Y)).E fun O => F1 ((pw Q' g' O, L'), r)) ≤ b) :
    ∀ k as (Q : Finset X) g (S : Finset Sn) h L, as.length + k = n →
      (∀ x ∈ Q, x ∈ Q0 ∨ ∃ j < as.length, cls x = num j) → Sm cls Q (T + 1) →
      (∀ c ∈ S, ∃ j < as.length, c = num j) → Jv L Q →
      ((unif (X → Y)).E fun O => F0 (loop (fun t as => G0 W0 t as (p as)) ok k (pw Q g O, L) as)) ≤ b +
        (unif (Sn → Y)).E fun ρ => (unif (X → Y)).E fun O =>
          F1 (loop (fun t as => G1 cls fr W1 (pw S h ρ) t as (p as)) ok k (pw Q g O, L) as) +
          acc (fun t as => G1 cls fr W1 (pw S h ρ) t as (p as)) ok
            (fun as => if fr as.length ∧ p as ∈ Q0 then 1 else 0) k (pw Q g O, L) as := by
  have φ0 : ∀ as : List An, (0 : ℝ) ≤ if fr as.length ∧ p as ∈ Q0 then 1 else 0 :=
    fun as => by split_ifs <;> norm_num
  intro k
  induction k with
  | zero =>
    intro as Q g S h L _ _ hQ _ hL
    simp only [loop, acc, add_zero, E_const]
    linarith [hb (as, none) Q g L hQ hL]
  | succ k ih =>
    intro as Q g S h L hk hI hQ hS hL
    have old : ∀ x ∈ Q, cls x = num as.length → x ∈ Q0 := fun x hx e => (hI x hx).resolve_right
      fun ⟨j, hj, e'⟩ => by have := hnum _ (by omega) _ (by omega) (e.symm.trans e'); omega
    have hQ' : Sm cls (insert (p as) Q) (T + 1) := by
      intro c; rw [filter_insert]; split_ifs with e
      · refine (card_insert_le _ _).trans (Nat.succ_le_succ ((card_le_card fun x hx => ?_).trans (hQ0 c)))
        rw [mem_filter] at hx ⊢
        exact ⟨old x hx.1 (by rw [hx.2, ← e, hp]), hx.2⟩
      · exact hQ c
    have tail : ∀ (y : Y) (S' : Finset Sn) h', (∀ c ∈ S', ∃ j < as.length + 1, c = num j) →
        ((unif (X → Y)).E fun O => F0 ((W0 L as (p as) y).2.elim
          ((pw (insert (p as) Q) (Function.update g (p as) y) O, (W0 L as (p as) y).1), as, none) fun a =>
          if ok (a :: as) then loop (fun t as => G0 W0 t as (p as)) ok k
            (pw (insert (p as) Q) (Function.update g (p as) y) O, (W0 L as (p as) y).1) (a :: as)
          else ((pw (insert (p as) Q) (Function.update g (p as) y) O, (W0 L as (p as) y).1), as, some a))) ≤ b +
        (unif (Sn → Y)).E fun ρ => (unif (X → Y)).E fun O =>
          F1 ((W0 L as (p as) y).2.elim
          ((pw (insert (p as) Q) (Function.update g (p as) y) O, (W0 L as (p as) y).1), as, none) fun a =>
          if ok (a :: as) then loop (fun t as => G1 cls fr W1 (pw S' h' ρ) t as (p as)) ok k
            (pw (insert (p as) Q) (Function.update g (p as) y) O, (W0 L as (p as) y).1) (a :: as)
          else ((pw (insert (p as) Q) (Function.update g (p as) y) O, (W0 L as (p as) y).1), as, some a)) +
          ((if fr as.length ∧ p as ∈ Q0 then 1 else 0) + (W0 L as (p as) y).2.elim 0 fun a =>
          if ok (a :: as) then acc (fun t as => G1 cls fr W1 (pw S' h' ρ) t as (p as)) ok
            (fun as => if fr as.length ∧ p as ∈ Q0 then 1 else 0) k
            (pw (insert (p as) Q) (Function.update g (p as) y) O, (W0 L as (p as) y).1) (a :: as) else 0) := by
      intro y S' h' hS'
      have hL' := hJ L Q as (p as) y hL
      have φ := φ0 as
      rcases (W0 L as (p as) y).2 with _ | a
      · simp only [Option.elim_none, E_add, E_const]
        linarith [hb (as, none) _ (Function.update g (p as) y) _ hQ' hL']
      · simp only [Option.elim_some]
        by_cases c : ok (a :: as)
        · simp only [if_pos c]
          refine (ih (a :: as) _ (Function.update g (p as) y) S' h' _ (by simp; omega) ?_ hQ' hS' hL').trans ?_
          · intro x hx
            rcases mem_insert.mp hx with rfl | hx
            · exact Or.inr ⟨as.length, by simp, hp as⟩
            · exact (hI x hx).imp id fun ⟨j, hj, e⟩ => ⟨j, by simp; omega, e⟩
          · refine add_le_add le_rfl (E_mono _ fun ρ => E_mono _ fun O => by linarith)
        · simp only [if_neg c, E_add, E_const]
          linarith [hb (as, some a) _ (Function.update g (p as) y) _ hQ' hL']
    have fin : ∀ (μ : Law Y) (u v : Y → ℝ), (∀ y, u y ≤ b + v y) → μ.E u ≤ b + μ.E v := fun μ u v e => by
      have := μ.E_mono e; rwa [E_add, E_const] at this
    by_cases c : fr as.length
    · by_cases hx : p as ∈ Q
      · refine (E_le _ fun O => f0 _).trans ?_
        have : (1 : ℝ) = (unif (Sn → Y)).E fun ρ => (unif (X → Y)).E fun O => 1 := by simp
        refine this.le.trans ?_
        refine le_add_of_nonneg_of_le b0 (E_mono _ fun ρ => E_mono _ fun O => le_add_of_nonneg_of_le (f1 _) ?_)
        simp only [acc]
        rw [if_pos ⟨c, old _ hx (hp as)⟩]
        refine le_add_of_nonneg_right (α := ℝ) ?_
        rcases (G1 cls fr W1 (pw S h ρ) (pw Q g O, L) as (p as)).2 with _ | a
        · exact le_rfl
        · simp only [Option.elim_some]; split_ifs
          · exact acc_nonneg _ _ φ0 _ _ _
          · exact le_rfl
      · have hc : cls (p as) ∉ S := fun m => by
          obtain ⟨j, hj, e⟩ := hS _ m
          have := hnum _ (by omega) _ (by omega) ((hp as).symm.trans e); omega
        rw [E_pw g hx fun O => F0 (loop (fun t as => G0 W0 t as (p as)) ok (k + 1) (O, L) as),
          E_pw h hc fun ρ => (unif (X → Y)).E fun O =>
          F1 (loop (fun t as => G1 cls fr W1 ρ t as (p as)) ok (k + 1) (pw Q g O, L) as) +
          acc (fun t as => G1 cls fr W1 ρ t as (p as)) ok
            (fun as => if fr as.length ∧ p as ∈ Q0 then 1 else 0) (k + 1) (pw Q g O, L) as]
        refine fin _ _ _ fun y => ?_
        have e1 : ∀ ρ O, G1 cls fr W1 (pw (insert (cls (p as)) S) (Function.update h (cls (p as)) y) ρ)
            (pw Q g O, L) as (p as) = ((pw (insert (p as) Q) (Function.update g (p as) y) O,
              (W0 L as (p as) y).1), (W0 L as (p as) y).2) := fun ρ O => by
          simp only [G1, G0, if_pos c, pw_ins, upd_pw, hW L Q as _ _ hL fun _ => hx]
        have e0 : ∀ O, G0 W0 (pw (insert (p as) Q) (Function.update g (p as) y) O, L) as (p as)
            = ((pw (insert (p as) Q) (Function.update g (p as) y) O,
              (W0 L as (p as) y).1), (W0 L as (p as) y).2) := fun O => by simp only [G0, pw_ins]
        simp only [loop, acc, e1, e0]
        refine tail y _ _ fun c' m => ?_
        rcases mem_insert.mp m with rfl | m
        · exact ⟨as.length, by omega, hp as⟩
        · obtain ⟨j, hj, e⟩ := hS _ m; exact ⟨j, by omega, e⟩
    · obtain ⟨μ, hμ⟩ := reveal Q g (p as)
      rw [hμ fun O => F0 (loop (fun t as => G0 W0 t as (p as)) ok (k + 1) (O, L) as)]
      have := fun ρ => hμ fun O =>
          F1 (loop (fun t as => G1 cls fr W1 (pw S h ρ) t as (p as)) ok (k + 1) (O, L) as) +
          acc (fun t as => G1 cls fr W1 (pw S h ρ) t as (p as)) ok
            (fun as => if fr as.length ∧ p as ∈ Q0 then 1 else 0) (k + 1) (O, L) as
      simp only [this]
      rw [E_comm (unif (Sn → Y)) μ]
      refine fin _ _ _ fun y => ?_
      have e1 : ∀ ρ O, G1 cls fr W1 (pw S h ρ)
          (pw (insert (p as) Q) (Function.update g (p as) y) O, L) as (p as)
          = ((pw (insert (p as) Q) (Function.update g (p as) y) O,
            (W0 L as (p as) y).1), (W0 L as (p as) y).2) := fun ρ O => by
        simp only [G1, G0, if_neg c, pw_ins, hW L Q as _ _ hL fun h => absurd h c]
      have e0 : ∀ O, G0 W0 (pw (insert (p as) Q) (Function.update g (p as) y) O, L) as (p as)
          = ((pw (insert (p as) Q) (Function.update g (p as) y) O,
            (W0 L as (p as) y).1), (W0 L as (p as) y).2) := fun O => by simp only [G0, pw_ins]
      simp only [loop, acc, e1, e0]
      exact tail y _ _ fun c' m => by obtain ⟨j, hj, e⟩ := hS _ m; exact ⟨j, by omega, e⟩
end inner
end MaskedHiding
