import MaskedHiding.FailingTestShare
open Finset Classical Module
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Finite F] [Finite K] [Algebra (ZMod 2) K]

theorem span_scale {k K ι : Type} [Field k] [Field K] [Algebra k K] {f g : ι → K} {a : K} (ha : a ≠ 0)
    (e : ∀ i, g i = a * f i) (h : Submodule.span k (Set.range f) = ⊤) :
    Submodule.span k (Set.range g) = ⊤ := by
  have : Submodule.span k (Set.range f) ≤ (Submodule.span k (Set.range g)).comap (LinearMap.mulLeft k a) :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, e i⟩)
  refine eq_top_iff.mpr fun x _ => ?_
  have b : a * (x / a) ∈ Submodule.span k (Set.range g) := this (h.ge (Submodule.mem_top (x := x / a)))
  rwa [mul_div_cancel₀ _ ha] at b

namespace Leaf
variable (P : Leaf F K)

omit [Finite K] in
theorem good (hF : Nat.card F = 2 ^ 16) {n : ℕ} (hn : P.q + 24 ≤ n) {h : ℕ → Ans K} (p : P.Passing n h) :
    P.Good n h := by
  unfold Good; intro s
  have o : ∀ l < 24, ∀ m, ¬ InL (s l m) := fun l hl => (p _ (by omega)).1
  have t : ∀ l < 24, P.Test l s (s l) := fun l hl => (p _ (by omega)).2 l rfl
  have l := fun m hm d i hi => P.lag_ne hF (m := m) hm d (o i hi 0)
  obtain ⟨a, -, c⟩ := eqI_ne fun l hl => o l (by omega)
  refine ⟨fun e => o 23 (by norm_num) 0 (by simp [InL, e]), (t 22 (by norm_num)).2.2.2.2.2.2.2.2.2.2 rfl,
    fun q hq => prod_ne_zero_iff.mpr fun j _ => P.lag_ne hF (by norm_num) _ ((p _ (by omega)).1 0),
    fun m i l b => eqv_ne _ (fun j => (p _ (i j).2).1 _) b, fun y₃ y₂ y₁ => ?_, ?_⟩
  · refine span_scale (a := P.Λ 5 y₃ (s 13 0) * P.Λ 4 y₂ (s 14 0) * P.Λ 4 y₁ (s 15 0) *
      eqv ![s 5 1, s 5 0, s 4 1, s 4 0, s 3 1] (fun _ => false) * eqv ![s 0 0] ![decide ((0 : Fin 2) = 1)])
      ?_ (fun i => ?_) ((t 16 (by norm_num)).2.2.2.2.1 rfl)
    · simp (disch := norm_num) only [ne_eq, mul_eq_zero, a, c, l, or_self, not_false_eq_true]
    · rw [eqI_eq, ρ]; ring
  · refine span_scale (a := P.Λ 5 0 (s 18 0) * P.Λ 4 0 (s 19 0) * P.Λ 2 0 (s 22 0))
      ?_ (fun i => ?_) ((t 21 (by norm_num)).2.2.2.2.2.2.2.2.2.1 rfl).1
    · simp (disch := norm_num) only [ne_eq, mul_eq_zero, l, or_self, not_false_eq_true]
    · rw [γ]; ring

omit [Finite F] [Finite K] in
theorem ok16 {h : ℕ → Ans K} {c : Ans K} (o : ∀ l, ¬ InL (c l))
    (t : P.N2 (Fin.cons (h (P.q + 3) 0) (r5 fun j => h (P.q + j))) (c 0)) : P.Ok (P.q + 16) h c :=
  ⟨o, fun j hj => by rw [show j = 16 by omega]; simp [Test, t]⟩

theorem next (hF : Nat.card F = 2 ^ 16) (hK : Nat.card K = 2 ^ 128) {i : ℕ} {h : ℕ → Ans K}
    (p : P.Passing i h) : ∃ c, P.Ok i h c := by
  by_cases hi : i = P.q + 16
  · subst hi
    have a := p (P.q + 3) (by omega)
    exact ⟨fun _ => h (P.q + 3) (Fin.succ (Fin.succ 0)), P.ok16 (fun _ => a.1 _) (((a.2 3 rfl).2.2.2.1 rfl).2 0)⟩
  · by_contra e
    have := P.share hF hK hi p
    rw [Pr_not, Pr_false _ (not_exists.mp e)] at this
    norm_num at this

theorem extend (hF : Nat.card F = 2 ^ 16) (hK : Nat.card K = 2 ^ 128) {i : ℕ} {h : ℕ → Ans K}
    (p : P.Passing i h) : ∀ m, ∃ h', (∀ l < i, h' l = h l) ∧ P.Passing (i + m) h'
  | 0 => ⟨h, fun _ _ => rfl, p⟩
  | m + 1 => by
    obtain ⟨h', e, p'⟩ := extend hF hK p m
    obtain ⟨c, hc⟩ := P.next hF hK p'
    exact ⟨Function.update h' (i + m) c, fun l hl => (Function.update_of_ne (by omega) _ _).trans (e l hl), p'.step P hc⟩

omit [Finite F] in
theorem run_supp : ∀ n h, (P.run n).w (some h) ≠ 0 → P.Passing n h
  | 0, _, _ => fun i hi => by omega
  | n + 1, h, e => by
    obtain ⟨o, ho, e⟩ := supp_bind e
    cases o with
    | none => cases supp_ret e
    | some g =>
      obtain ⟨x, hx, e⟩ := supp_map e
      cases x with
      | none => cases e
      | some x =>
        cases e
        exact (run_supp n g ho).step P (search_supp _ _ _ _ hx).2

def Bad (n : ℕ) (h : ℕ → Ans K) : Prop :=
  P.q + 3 < n ∧ P.Thin (Fin.cons (h (P.q + 3) 0) (r5 fun j => h (P.q + j)))

theorem no_nonce (hF : Nat.card F = 2 ^ 16) (hK : Nat.card K = 2 ^ 128) {i : ℕ} {h : ℕ → Ans K}
    (p : P.Passing i h) (b : ¬ P.Bad i h) :
    ((search (unif ((Fin (P.κ i) → Bool) × Ans K)) (fun x => (x.1 = fun _ => false) ∧ P.Ok i h x.2)
      (P.cap i)).Pr fun o => o = none) ≤ 1 / 2 ^ 369 := by
  rw [search_none]
  refine pow_small (Pr_le_one _ _) ?_
  rw [Pr_grind, cap]
  split_ifs with hi
  · subst hi
    have a : 1 / 2 ^ 17 ≤ (unif K).Pr (P.N2 (Fin.cons (h (P.q + 3) 0) (r5 fun j => h (P.q + j)))) :=
      not_lt.mp fun e => b ⟨by omega, e⟩
    rw [← Pr_coord (0 : Fin 8)] at a
    have := a.trans (Pr_le_or _ (r := P.Ok (P.q + 16) h) (fun c hc => by
      by_cases e : ∃ l, InL (c l)
      · exact Or.inl e
      · exact Or.inr (P.ok16 (not_exists.mp e) hc)) (Pr_out hK) le_rfl)
    rw [P.κ7]; norm_num at this ⊢; linarith
  · have := P.share hF hK hi p
    rw [Pr_not] at this
    push_cast
    rw [← mul_assoc, pow_add, mul_right_comm ((2 : ℝ) ^ P.κ i), mul_inv_cancel₀ (by positivity)]
    norm_num at this ⊢; linarith

theorem turn_bad (hF : Nat.card F = 2 ^ 16) (hK : Nat.card K = 2 ^ 128) {i : ℕ} {h : ℕ → Ans K}
    (p : P.Passing i h) (b : ¬ P.Bad i h) :
    ((search (unif ((Fin (P.κ i) → Bool) × Ans K)) (fun x => (x.1 = fun _ => false) ∧ P.Ok i h x.2)
      (P.cap i)).Pr fun o => ∃ x, o = some x ∧ P.Bad (i + 1) (Function.update h i x.2))
      ≤ if i = P.q + 3 then 1.001 / 2 ^ 166 else 0 := by
  have u : ∀ c, P.q + 3 ≤ i → (r5 fun j => Function.update h i c (P.q + j)) = r5 fun j => h (P.q + j) :=
    fun c hi => by simp (disch := omega) only [r5, Function.update_of_ne]
  split_ifs with hi
  · have s := search_some (unif ((Fin (P.κ i) → Bool) × Ans K))
      (fun x => (x.1 = fun _ => false) ∧ P.Ok i h x.2)
      (fun x => P.Bad (i + 1) (Function.update h i x.2)) (P.cap i)
    have r : sdim (r5 fun j => h (P.q + j)) = 32 := ((p (P.q + 2) (by omega)).2 2 rfl).2.2.1 rfl
    have a := (Pr_grind (P.κ i) _).le.trans
      (mul_le_mul_of_nonneg_left (P.thin_pass hK _ r) (by positivity))
    have s2 := s.trans ((Pr_le _ fun x hx => ⟨hx.1.1, by
      have := hx.2.2
      rwa [u _ hi.ge, ← hi, Function.update_self] at this, ((hx.1.2.2 3 hi).2.2.2.1 rfl).2⟩).trans a)
    rw [Pr_grind, mul_assoc, mul_le_mul_iff_right₀ (by positivity)] at s2
    have w := P.share hF hK (by omega) p
    rw [Pr_not] at w
    have w2 : 1 - 1 / 2 ^ 15 ≤ (unif (Ans K)).Pr (P.Ok i h) := by linarith
    have := (mul_le_mul_of_nonneg_right w2 (Pr_nonneg _ _)).trans s2
    rw [← le_div_iff₀' (by norm_num)] at this
    exact this.trans (by norm_num)
  · refine (Pr_false _ fun o ⟨x, _, h1, h2⟩ => b ⟨by omega, ?_⟩).le
    rwa [u _ (by omega), Function.update_of_ne (by omega)] at h2

theorem run_bad (hF : Nat.card F = 2 ^ 16) (hK : Nat.card K = 2 ^ 128) : ∀ n,
    ((P.run n).Pr fun o => o = none ∨ ∃ h, o = some h ∧ P.Bad n h)
      ≤ n * (1 / 2 ^ 369) + if P.q + 3 < n then 1.001 / 2 ^ 166 else 0
  | 0 => by simp [run, Pr, Bad]
  | n + 1 => by
    have ih := run_bad hF hK n
    have st : ((P.run (n + 1)).Pr fun o => o = none ∨ ∃ h, o = some h ∧ P.Bad (n + 1) h)
        ≤ ((P.run n).Pr fun o => o = none ∨ ∃ h, o = some h ∧ P.Bad n h)
          + (1 / 2 ^ 369 + if n = P.q + 3 then 1.001 / 2 ^ 166 else 0) := by
      have x0 : (0 : ℝ) ≤ 1 / 2 ^ 369 + if n = P.q + 3 then 1.001 / 2 ^ 166 else 0 := by
        split_ifs <;> positivity
      generalize hx : ((1 : ℝ) / 2 ^ 369 + if n = P.q + 3 then 1.001 / 2 ^ 166 else 0) = x at *
      rw [← E_const (P.run n) x, run]
      conv_rhs => rw [Pr, ← E_add]
      rw [Pr, E_bind]
      refine E_mono' _ fun o ho => ?_
      split_ifs with c
      · exact (Pr_le_one _ _).trans (by linarith)
      · cases o with
        | none => simp at c
        | some h =>
          have b : ¬ P.Bad n h := fun e => c (Or.inr ⟨h, rfl, e⟩)
          have p := P.run_supp n h ho
          rw [Option.elim_some, E_map, zero_add, ← hx]
          refine Pr_le_or _ (fun y hy => ?_) (P.no_nonce hF hK p b) (P.turn_bad hF hK p b)
          cases y with
          | none => exact Or.inl rfl
          | some y => exact Or.inr ⟨y, rfl, by simpa using hy⟩
    refine st.trans ((add_le_add ih le_rfl).trans ?_)
    push_cast
    generalize (1 : ℝ) / 2 ^ 369 = a
    have : (0 : ℝ) ≤ 1.001 / 2 ^ 166 := by positivity
    generalize (1.001 : ℝ) / 2 ^ 166 = b at *
    split_ifs <;> first | (exfalso; omega) | linarith

theorem stop_lt (hF : Nat.card F = 2 ^ 16) (hK : Nat.card K = 2 ^ 128) {n : ℕ} (hn : n < 80) :
    ((P.run n).Pr fun o => o = none) < 1 / 2 ^ 165 := by
  refine ((Pr_le _ fun o h => Or.inl h).trans (P.run_bad hF hK n)).trans_lt ?_
  have a : (n : ℝ) * (1 / 2 ^ 369) ≤ 80 * (1 / 2 ^ 200) :=
    mul_le_mul (by exact_mod_cast hn.le) (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ one_le_two (by norm_num))) (by positivity) (by norm_num)
  refine (add_le_add a le_rfl).trans_lt ?_
  split_ifs <;> norm_num
end Leaf
end MaskedHiding
