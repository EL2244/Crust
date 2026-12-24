import Extraction.Basic
/-! From strict-time bounds to a work factor. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems
variable {Ω : Type} [Fintype Ω] (μ : Law Ω) (ok : Ω → Prop) (time : Ω → ℕ)

/-- F[n] succeeds on the list of outcomes of F: repeat until a success, cut after n steps. -/
def Within : ℕ → List Ω → Prop
  | _, [] => False
  | n, a :: l => time a ≤ n ∧ (ok a ∨ Within (n - time a) l)
/-- Steps until the first success (or the end of the list). -/
noncomputable def uncut : List Ω → ℕ
  | [] => 0
  | a :: l => time a + if ok a then 0 else uncut l

theorem uncut_mean (m : ℕ) : μ.P ok * μ.Ex m (fun l => uncut ok time l) ≤ μ.E fun a => time a := by
  have t0 : 0 ≤ μ.E fun a => (time a : ℝ) := μ.E_nonneg fun _ => Nat.cast_nonneg _
  induction m with
  | zero => simpa [Law.Ex_zero, uncut] using t0
  | succ m ih =>
    have e : ∀ a, μ.Ex m (fun l => uncut ok time (a :: l)) =
        time a + (1 - ind (ok a)) * μ.Ex m (fun l => uncut ok time l) := by
      intro a
      by_cases h : ok a
      · simp [uncut, h, ind, Law.Ex_const]
      · simp only [uncut, h, if_false, ind_neg (not_false)]
        push_cast; rw [μ.Ex_add m (fun _ => time a), μ.Ex_const]; ring
    simp only [Law.Ex_succ, e, Law.E_add, Law.E_sub, Law.E_mul', Law.E_const]
    have h1 : μ.E (fun a => ind (ok a)) = μ.P ok := rfl
    rw [h1]; nlinarith [μ.P_le_one ok, μ.P_nonneg ok]
theorem lt_uncut (t1 : ∀ a, 1 ≤ time a) (l : List Ω) : ∀ n, n < l.length → ¬ Within ok time n l → n < uncut ok time l := by
  induction l with
  | nil => intro n h; simp at h
  | cons a l ih =>
    intro n h hw
    simp only [Within, not_and, not_or, List.length_cons, uncut] at h hw ⊢
    by_cases ht : time a ≤ n
    · have := ih (n - time a) (by have := t1 a; omega) (hw ht).2
      rw [if_neg (hw ht).1]; omega
    · omega
/-- δ · Σ_(n<m) Pr[F[n] fails] ≤ θ. -/
theorem tails (t1 : ∀ a, 1 ≤ time a) (m : ℕ) :
    μ.P ok * ∑ n ∈ range m, (1 - μ.Ex m fun l => ind (Within ok time n l)) ≤ μ.E fun a => time a := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (μ.P_nonneg ok)) (uncut_mean μ ok time m)
  have : ∀ n, (1 - μ.Ex m fun l => ind (Within ok time n l)) = μ.Ex m fun l => ind (¬ Within ok time n l) := by
    intro n; simp only [ind_not, Law.Ex_sub, Law.Ex_const]
  simp only [this]
  rw [← μ.Ex_sum]
  refine μ.Ex_mono m fun l hl => ?_
  rw [sum_ind, ← card_range (uncut ok time l)]
  exact_mod_cast card_le_card fun n hn => mem_range.mpr
    (lt_uncut ok time t1 l n (hl ▸ mem_range.mp (mem_filter.mp hn).1) (mem_filter.mp hn).2)

/-- First part of the work-factor lemma: δ W ≤ θ for every partial sum W. F takes at least one step, so m outcomes serve F[n], n < m. -/
theorem curve_to_work (t1 : ∀ a, 1 ≤ time a) (m : ℕ) (ψ : ℕ → ℝ)
    (h : ∀ n < m, μ.Ex m (fun l => ind (Within ok time n l)) ≤ ψ n) :
    μ.P ok * ∑ n ∈ range m, max 0 (1 - ψ n) ≤ μ.E fun a => time a := by
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun n hn => max_le ?_ ?_) (μ.P_nonneg ok)) (tails μ ok time t1 m)
  · have := μ.Ex_mono m (f := fun l => ind (Within ok time n l)) (g := fun _ => 1) fun _ _ => ind_le_one _
    rw [Law.Ex_const] at this; linarith
  · linarith [h n (mem_range.mp hn)]

omit [Fintype Ω] in
theorem Within.mono (l : List Ω) : ∀ {n m}, n ≤ m → Within ok time n l → Within ok time m l := by
  induction l with
  | nil => intro _ _ _ h; exact h
  | cons a l ih => intro n m h w; exact ⟨w.1.trans h, w.2.imp id (ih (by omega))⟩

/-- Second part of the work-factor lemma: draw n uniformly in 0..L, run F[n] and then F[L-n]. If this succeeds with probability at
most 1/2, then δ (L+1)/√2 ≤ θ. -/
theorem level_one (t1 : ∀ a, 1 ≤ time a) (L : ℕ)
    (h : (Law.uniform (Fin (L + 1))).E (fun n => μ.Ex (L + 1) fun l => μ.Ex (L + 1) fun l' =>
      ind (Within ok time n l ∨ Within ok time (L - n) l')) ≤ 1 / 2) :
    μ.P ok * ((L + 1) / √2) ≤ μ.E fun a => time a := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (μ.P_nonneg ok)) (tails μ ok time t1 (L + 1))
  set z : ℕ → ℝ := fun n => 1 - μ.Ex (L + 1) fun l => ind (Within ok time n l) with hz
  have z0 : ∀ n, 0 ≤ z n := fun n => sub_nonneg.mpr (Law.E_le _ fun _ => ind_le_one _)
  have anti : Antitone z := fun a b hab =>
    sub_le_sub_left (μ.Ex_mono _ fun l _ => ind_mono (Within.mono ok time l hab)) 1
  have e : ∀ p q : Prop, ind (p ∨ q) = 1 - (1 - ind p) * (1 - ind q) := by
    intro p q; by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]
  have L0 : (0 : ℝ) < L + 1 := by positivity
  have hp : (L + 1) / 2 ≤ ∑ n ∈ range (L + 1), z (L - n) * z n := by
    simp only [e, Law.Ex_sub, Law.Ex_const, Law.Ex_mul, mul_comm (1 - ind _) (1 - μ.Ex _ _), Law.E_sub, Law.E_const] at h
    simp only [Law.E, Law.uniform, ← mul_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h
    rw [Fin.sum_univ_eq_sum_range fun n => z (L - n) * z n, one_div_mul_eq_div, sub_le_comm, le_div_iff₀ L0] at h
    linarith
  have ch := AntivaryOn.card_mul_sum_le_sum_mul_sum (s := range (L + 1)) (f := fun n => z (L - n)) (g := z)
    fun a _ b _ hab => anti (Nat.sub_le_sub_left (le_of_not_ge fun hc => absurd (anti hc) (not_le.mpr hab)) L)
  rw [show ∑ n ∈ range (L + 1), z (L - n) = ∑ n ∈ range (L + 1), z n by simpa using sum_range_reflect z (L + 1),
    card_range] at ch
  push_cast at ch
  refine abs_le_of_sq_le_sq' ?_ (sum_nonneg fun n _ => z0 n) |>.2
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  nlinarith

end TapeTheorems
