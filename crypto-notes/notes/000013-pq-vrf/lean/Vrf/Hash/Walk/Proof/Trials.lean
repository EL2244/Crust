import Common.Tools.Mean
import Common.Laws
import Vrf.Hash.Walk.Statement.Process
noncomputable section
namespace Vrf.Hash.Walk
open Classical Common Finset Quantum.Textbook
open scoped ENNReal
variable {t : ℕ} [NeZero t]
theorem pr_mean {α : Type} (p : PMF α) (E : α → Prop) : pr p E = (mean p fun a => ind (E a)).toReal := by rw [mean_ind]; rfl
theorem mean_cons {α : Type} [Fintype α] [Nonempty α] {m : ℕ} (F : (Fin (m + 1) → α) → ℝ≥0∞) :
    mean (unif (Fin (m + 1) → α)) F = mean (unif α) fun v => mean (unif (Fin m → α)) fun u => F (Fin.cons v u) := by
  rw [unif_pi, unif_pi]; simp [each]
/-- `trials` in ℝ≥0∞. -/
def tr (t : ℕ) [NeZero t] (m : ℕ) (r : ℕ → ℕ) (z : ℕ) : ℝ≥0∞ := mean (unif (Fin m → Fin t)) fun u => ind (z ≤ #{n | (u n : ℕ) < r n})
theorem trials_eq (m : ℕ) (r : ℕ → ℕ) (z : ℕ) : trials t m r z = (tr t m r z).toReal := pr_mean _ _
theorem tr_ne_top (m : ℕ) (r : ℕ → ℕ) (z : ℕ) : tr t m r z ≠ ⊤ := mean_ind_ne_top _ _
theorem card_succ {m : ℕ} (P : Fin (m + 1) → Prop) [DecidablePred P] (z : ℕ) :
    z ≤ #{n | P n} ↔ (z - if P 0 then 1 else 0) ≤ #{n : Fin m | P n.succ} := by
  rw [card_filter, card_filter, Fin.sum_univ_succ]; omega
theorem tr_succ (m : ℕ) (r : ℕ → ℕ) (z : ℕ) :
    tr t (m + 1) r z = mean (unif (Fin t)) fun v => tr t m (fun n => r (n + 1)) (z - if (v : ℕ) < r 0 then 1 else 0) := by
  unfold tr; rw [mean_cons]
  refine congrArg _ (funext fun v => congrArg _ (funext fun u => ind_congr ?_))
  rw [card_succ]; simp
theorem tr_anti (m : ℕ) (r : ℕ → ℕ) {z z' : ℕ} (h : z ≤ z') : tr t m r z' ≤ tr t m r z :=
  mean_ind_mono _ fun _ _ e => h.trans e
theorem mean_mem (S : Finset (Fin t)) : mean (unif (Fin t)) (fun v => ind (v ∈ S)) = #S / t := by
  rw [mean_unif, Fintype.card_fin]; congr 1
  rw [sum_congr rfl fun v _ => show ind (v ∈ S) = if v ∈ S then 1 else 0 by simp [ind]]; simp
theorem mean_two (S : Finset (Fin t)) (b d : ℝ≥0∞) :
    mean (unif (Fin t)) (fun v => if v ∈ S then b + d else b) = b + d * (#S / t) := by
  rw [← mean_mem, ← mean_mul, add_comm b (mean _ _), ← mean_add_const]
  refine congrArg _ (funext fun v => ?_); by_cases h : v ∈ S <;> simp [ind, h, add_comm]
def low (t r : ℕ) : Finset (Fin t) := {v | (v : ℕ) < r}
omit [NeZero t] in
theorem card_low (r : ℕ) : #(low t r) = min t r := Fin.card_filter_val_lt
theorem mean_shift (g : ℕ → ℝ≥0∞) (hg : Antitone g) (z r : ℕ) (S : Finset (Fin t)) (h : #S ≤ r) :
    mean (unif (Fin t)) (fun v => g (z - if v ∈ S then 1 else 0)) ≤
      mean (unif (Fin t)) fun v => g (z - if (v : ℕ) < r then 1 else 0) := by
  obtain ⟨d, hd⟩ := exists_add_of_le (hg (Nat.sub_le z 1))
  have e (T : Finset (Fin t)) : mean (unif (Fin t)) (fun v => g (z - if v ∈ T then 1 else 0)) = g z + d * (#T / t) := by
    rw [← mean_two]; refine congrArg _ (funext fun v => ?_); by_cases h : v ∈ T <;> simp [h, hd]
  have := e (low t r)
  simp only [low, mem_filter, mem_univ, true_and] at this
  rw [e, this]
  have : #S ≤ #(low t r) := by rw [card_low]; exact le_min (by simpa using card_le_univ S) h
  unfold low at this; gcongr
/-- Trials whose sets of success depend on the earlier draws and have at most r n members. -/
theorem dom (m : ℕ) (r : ℕ → ℕ) (z : ℕ) (S : Fin m → (Fin m → Fin t) → Finset (Fin t))
    (past : ∀ n u u', (∀ i < n, u i = u' i) → S n u = S n u') (card : ∀ n u, #(S n u) ≤ r n) :
    mean (unif (Fin m → Fin t)) (fun u => ind (z ≤ #{n | u n ∈ S n u})) ≤ tr t m r z := by
  induction m generalizing r z with
  | zero => exact mean_ind_mono _ fun _ _ e => by simpa using e
  | succ m ih =>
    rw [mean_cons, tr_succ]
    refine le_trans (mean_mono _ fun v _ => ?_)
      (mean_shift (tr t m fun n => r (n + 1)) (fun _ _ => tr_anti _ _) z (r 0) (S 0 fun _ => 0) (card 0 _))
    refine le_trans (le_of_eq ?_) (ih (fun n => r (n + 1)) _ (fun n u => S n.succ (Fin.cons v u))
      (fun n u u' h => past _ _ _ fun i hi => ?_) fun n u => card n.succ _)
    · refine congrArg _ (funext fun u => ind_congr ?_)
      rw [card_succ, past 0 _ (fun _ => 0) fun i hi => absurd hi (Fin.not_lt_zero i)]; simp
    · cases i using Fin.cases with
      | zero => rfl
      | succ i => exact h i (Fin.succ_lt_succ_iff.1 hi)

theorem mean_step (r : ℕ) {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (f : Fin t → ℝ≥0∞)
    (h : ∀ v, f v ≤ .ofReal (b + if (v : ℕ) < r then d else 0)) : mean (unif (Fin t)) f ≤ .ofReal (b + r / t * d) := by
  calc _ ≤ mean (unif (Fin t)) fun v => if v ∈ low t r then .ofReal b + .ofReal d else .ofReal b :=
        mean_mono _ fun v _ => (h v).trans_eq (by
          by_cases e : (v : ℕ) < r <;> simp [low, e, ENNReal.ofReal_add hb hd])
    _ ≤ _ := by
      rw [mean_two, ENNReal.ofReal_add hb (by positivity), mul_comm (r / t : ℝ), ENNReal.ofReal_mul hd,
        ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 (NeZero.pos t)), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, card_low]
      gcongr; exact min_le_right _ _
theorem pow_step {μ p : ℝ} (hμ : 0 ≤ μ) (hp : 0 ≤ p) (z : ℕ) : μ ^ (z + 1) + (z + 1) * p * μ ^ z ≤ (μ + p) ^ (z + 1) := by
  induction z with
  | zero => simp
  | succ z ih =>
    rw [pow_succ (μ + p)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity))
    have : 0 ≤ (z + 1) * p * μ ^ z * p := by positivity
    push_cast; rw [pow_succ μ (z + 1), pow_succ μ z]; nlinarith
theorem tr_zero (r : ℕ → ℕ) (z : ℕ) : tr t 0 r (z + 1) = 0 := by simp [tr, ind]
theorem tr_fact (m : ℕ) (r : ℕ → ℕ) (z : ℕ) :
    tr t m r z ≤ .ofReal ((∑ n ∈ range m, (r n : ℝ) / t) ^ z / z.factorial) := by
  induction m generalizing r z with
  | zero => cases z with
    | zero => exact (mean_ind_le_one _ _).trans (by simp)
    | succ z => simp [tr_zero]
  | succ m ih => cases z with
    | zero => exact (mean_ind_le_one _ _).trans (by simp)
    | succ z =>
      set μ := ∑ n ∈ range m, (r (n + 1) : ℝ) / t with hμ
      have h0 : 0 ≤ μ := by positivity
      rw [tr_succ, sum_range_succ', ← hμ]
      refine (mean_step (r 0) (b := μ ^ (z + 1) / (z + 1).factorial) (d := μ ^ z / z.factorial) (by positivity) (by positivity) _
        fun v => (ih _ _).trans (ENNReal.ofReal_le_ofReal ?_)).trans (ENNReal.ofReal_le_ofReal ?_)
      · split
        · exact le_add_of_nonneg_left (by positivity)
        · simp [hμ]
      · refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (pow_step h0 (p := r 0 / t) (by positivity) z) (by positivity))
        rw [Nat.factorial_succ]; push_cast; field_simp
theorem tr_exp (m : ℕ) (r : ℕ → ℕ) (z : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    tr t m r z ≤ .ofReal (Real.exp (s * ∑ n ∈ range m, (r n : ℝ) / t) / (1 + s) ^ z) := by
  have one (m : ℕ) (r : ℕ → ℕ) : tr t m r 0 ≤ .ofReal (Real.exp (s * ∑ n ∈ range m, (r n : ℝ) / t) / (1 + s) ^ 0) :=
    (mean_ind_le_one _ _).trans (ENNReal.one_le_ofReal.2 (by simpa using by positivity))
  induction m generalizing r z with
  | zero => cases z with
    | zero => exact one _ _
    | succ z => simp [tr_zero]
  | succ m ih => cases z with
    | zero => exact one _ _
    | succ z =>
      set μ := ∑ n ∈ range m, (r (n + 1) : ℝ) / t with hμ
      rw [tr_succ, sum_range_succ', ← hμ]
      refine (mean_step (r 0) (b := Real.exp (s * μ) / (1 + s) ^ (z + 1)) (d := s * (Real.exp (s * μ) / (1 + s) ^ (z + 1)))
        (by positivity) (by positivity) _ fun v => (ih _ _).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))).trans
        (ENNReal.ofReal_le_ofReal ?_)
      · split
        · rw [Nat.add_sub_cancel, ← hμ, pow_succ]; field_simp
        · simp [hμ]
      · have := Real.add_one_le_exp (s * (r 0 / t))
        rw [mul_add, Real.exp_add, mul_div_right_comm]
        have h : 0 ≤ Real.exp (s * μ) / (1 + s) ^ (z + 1) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left this h]
theorem trials_bounds : Trials := fun t m z _ r μ h => by
  have h0 : 0 ≤ ∑ n ∈ range m, (r n : ℝ) / t := by positivity
  rw [trials_eq]
  refine ⟨ENNReal.toReal_le_of_le_ofReal (by have := h0.trans h; positivity) ((tr_fact m r z).trans (ENNReal.ofReal_le_ofReal ?_)),
    fun s hs => ENNReal.toReal_le_of_le_ofReal (by positivity) ((tr_exp m r z hs).trans (ENNReal.ofReal_le_ofReal ?_))⟩ <;> gcongr
theorem means : Means := fun t Q m => by
  refine ⟨by simp [mul_div_assoc], ?_⟩
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
end Vrf.Hash.Walk
