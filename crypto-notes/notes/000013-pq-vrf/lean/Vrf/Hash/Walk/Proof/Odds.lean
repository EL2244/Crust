import Vrf.Hash.Walk.Proof.Loop
import Vrf.Hash.Walk.Proof.Tools
/-! The chance that one of n uniform lists of indices lies among Q exposed ones. -/
noncomputable section
namespace Vrf.Hash.Walk
open Classical Common Finset Quantum.Textbook
open scoped ENNReal
variable {Z : Type} [Fintype Z] [Nonempty Z] {t Q : ℕ}
theorem mean_prod {k : ℕ} (f : Fin k → Z → ℝ≥0∞) :
    mean (unif (Fin k → Z)) (fun z => ∏ j, f j (z j)) = ∏ j, mean (unif Z) (f j) := by
  induction k with
  | zero => simp
  | succ k ih => simp only [mean_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mean_mul, ih, mean_mul_const]
theorem ind_all {k : ℕ} (P : Fin k → Prop) : ind (∀ j, P j) = ∏ j, ind (P j) := by
  induction k with
  | zero => simp [ind]
  | succ k ih => rw [Fin.forall_fin_succ, ind_and, ih, Fin.prod_univ_succ]
/-- n independent trials of chance p ≤ r: n p ≤ (1 + n r) Pr[some trial succeeds]. -/
theorem some_trial (P : Z → Prop) (n : ℕ) {r : ℝ≥0∞} (h : mean (unif Z) (fun z => ind (P z)) ≤ r) :
    n * mean (unif Z) (fun z => ind (P z)) ≤ (1 + n * r) * mean (unif (Fin n → Z)) fun a => ind (∃ i, P (a i)) := by
  have a := mean_ind_add_not (unif Z) P
  have b := mean_ind_add_not (unif (Fin n → Z)) fun a => ∃ i, P (a i)
  simp only [not_exists, ind_all, mean_prod fun _ z => ind (¬ P z), prod_const, card_univ, Fintype.card_fin] at b
  have p1 := mean_ind_ne_top (unif Z) P
  have w1 := mean_ind_ne_top (unif (Fin n → Z)) fun a => ∃ i, P (a i)
  have q1 := mean_ind_ne_top (unif Z) fun z => ¬ P z
  generalize mean (unif Z) (fun z => ind (P z)) = p at *
  generalize mean (unif Z) (fun z => ind (¬ P z)) = q at *
  generalize mean (unif (Fin n → Z)) (fun a => ind (∃ i, P (a i))) = w at *
  refine le_trans ?_ (mul_le_mul_left (add_le_add_right (mul_le_mul_right h _) _) _)
  lift p to NNReal using p1; lift q to NNReal using q1; lift w to NNReal using w1
  have a' : (p : ℝ) + q = 1 := by exact_mod_cast a
  have b' : (w : ℝ) + q ^ n = 1 := by exact_mod_cast b
  have c : (q : ℝ) ^ n * (1 + n * p) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by have := p.2; linarith) n) (by positivity)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) (by have := p.2; nlinarith [mul_self_nonneg (p : ℝ)])
  have : (n * p : ℝ) ≤ (1 + n * p) * w := by rw [show (w : ℝ) = 1 - q ^ n by linarith]; linarith
  exact_mod_cast this
variable [NeZero t]
theorem hits_le (b : Fin Q → Fin t) : mean (unif (Fin t)) (fun u => ind (∃ a, b a = u)) ≤ Q / t := by
  have := mean_mem (univ.image b)
  simp only [mem_image, mem_univ, true_and] at this
  rw [this]; gcongr; exact card_image_le.trans (by simp)
theorem hits : mean (unif (Fin Q → Fin t)) (fun b => mean (unif (Fin t)) fun u => ind (∃ a, b a = u)) =
    1 - ((t - 1 : ℕ) / t) ^ Q := by
  rw [mean_comm]
  refine (congrArg _ (funext fun u => ?_)).trans (mean_const ..)
  rw [← mean_misses Q u, ← mean_ind_add_not (unif (Fin Q → Fin t)) fun b => ∀ i, b i ≠ u,
    ENNReal.add_sub_cancel_left (mean_ind_ne_top _ _)]
  simp
theorem odds (k n : ℕ) : n * (1 - ((t - 1 : ℕ) / t : ℝ≥0∞) ^ Q) ^ k ≤ (1 + n * (Q / t) ^ k) *
    mean (unif (Fin k → Fin Q → Fin t)) fun b => mean (unif (Fin n → Fin k → Fin t)) fun u => ind (∃ i, ∀ j, ∃ a, b j a = u i j) := by
  have one (b : Fin k → Fin Q → Fin t) : mean (unif (Fin k → Fin t)) (fun u => ind (∀ j, ∃ a, b j a = u j)) =
      ∏ j, mean (unif (Fin t)) fun v => ind (∃ a, b j a = v) := by
    simp only [ind_all]; exact mean_prod fun j v => ind (∃ a, b j a = v)
  rw [← mean_mul]
  refine le_trans (le_of_eq ?_) (mean_mono _ fun b _ => some_trial (fun u : Fin k → Fin t => ∀ j, ∃ a, b j a = u j) n ?_)
  · simp only [one, mean_mul]
    rw [mean_prod fun _ (b : Fin Q → Fin t) => mean (unif (Fin t)) fun v => ind (∃ a, b a = v), hits]; simp
  · rw [one]; exact (prod_le_prod' fun j _ => hits_le (b j)).trans (by simp)
omit [NeZero t] in
theorem G_one (a : Fin 1 → Fin t) (b : Fin Q → Fin t) : 1 ≤ G a b ↔ ¬ ∀ i, b i ≠ a 0 := by
  constructor
  · obtain ⟨C, -, e⟩ := exists_G a b
    rw [e, one_le_card]; rintro ⟨n, hn⟩ h
    obtain ⟨h1, ⟨c, hc, -⟩ | ⟨i, -, e⟩⟩ := mem_passes.1 hn
    · exact h1 (Subsingleton.elim c n ▸ hc)
    · exact h i (Subsingleton.elim n 0 ▸ e)
  · intro h; push Not at h; obtain ⟨i, e⟩ := h
    exact le_trans (one_le_card.2 ⟨0, mem_passes.2 ⟨by simp, .inr ⟨i, by simp, e⟩⟩⟩) (le_G a b (C := ∅) (by simp))
theorem one_query (Q k : ℕ) : survives t Q k 1 = (1 - (1 - 1 / t) ^ Q) ^ k := by
  have t0 : (0 : ℝ) < t := Nat.cast_pos.2 (NeZero.pos t)
  have p : (mean (table t Q 1) fun g => ind (1 ≤ g)).toReal = 1 - (1 - 1 / t) ^ Q := by
    have e (a : Fin 1 → Fin t) : mean (unif (Fin Q → Fin t)) (fun b => ind (1 ≤ G a b)) = 1 - ((t - 1 : ℕ) / t) ^ Q := by
      rw [← mean_misses Q (a 0), ← mean_ind_add_not (unif (Fin Q → Fin t)) fun b => ∀ i, b i ≠ a 0,
        ENNReal.add_sub_cancel_left (mean_ind_ne_top _ _)]; simp only [G_one]
    rw [mean_table, funext e, mean_const, ENNReal.toReal_sub_of_le (mean_misses Q (0 : Fin t) ▸ mean_ind_le_one _ _) ENNReal.one_ne_top]
    simp only [ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_natCast, Nat.cast_pred (NeZero.pos t)]
    congr 2; field_simp
  rw [survives, pr_mean, ← p, ← ENNReal.toReal_pow]; congr 1
  show sv t Q k 1 = _
  induction k with
  | zero => simp [sv, tables, ind]
  | succ k ih =>
    rw [sv_succ, pow_succ', ← ih, ← mean_mul_const]
    refine mean_congr _ fun g hg => ?_
    obtain rfl | rfl : g = 0 ∨ g = 1 := by have := table_le hg; omega
    · simp [sv_zero, ind]
    · simp [ind]
end Vrf.Hash.Walk
