import ShamirLeakage.Leakage.Adaptive
import ShamirLeakage.Leakage.ManyParties

/-!
# Adaptive adversaries at a constant ratio, and repairing Reed–Solomon codes (Section 5)

Once the points are translated so that the lost symbol is the value at `0`, a repair scheme is an adaptive adversary who
recovers the secret.
-/

namespace ShamirLeakage

open Filter Polynomial Real Resilience

/-- Theorem 8.5 at a constant ratio. -/
theorem adaptive_constant_ratio : AdaptiveConstantRatio := by
  intro α hα
  obtain ⟨a, resilient⟩ := adaptive_leakage
  obtain ⟨d, c, hd, hc, ample⟩ := eventually_ample a hα
  refine ⟨9 * c / d, by positivity, ?_⟩
  filter_upwards [ample, eventually_le_mul_log hc 1] with n ample log t θ ratio le p _ z hz Ω coins A budget
  intro view s s'
  obtain ⟨k, dealer, ample⟩ := ample t θ ratio
  have questions : 9 * c / d * n * logb 2 n ≤ c * logb 2 n * k :=
    calc _ = c * logb 2 n * (9 * n / d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀' (by positivity)).2 (by exact_mod_cast ample.steps))
        (by linarith)
  refine (resilient n t θ k d _ le dealer ample.pos ample.steps log ample.large p z hz Ω coins A
    (fun ω s x hx => (budget ω s x hx).imp_right (·.trans questions)) s s').trans ?_
  calc _ ≤ exp 3 * exp (-k / (48 * 16 ^ (c * logb 2 n))) :=
        mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 3]) (exp_pos _).le
    _ ≤ _ := by rw [← exp_add, exp_le_exp, neg_div]; linarith [ample.negligible]

/-- A sharing of `s` at the translated points is a codeword whose lost symbol is `s`. -/
theorem Resilience.exists_codeword_of_sharing {F : Type} [Field F] [Fintype F] {n t : ℕ} (pos : 1 ≤ t) {z₀ s : F}
    {z x : Fin n → F} (hx : x ∈ (shamir t (fun i => z i - z₀) s).support) :
    ∃ f : F[X], f.natDegree < t ∧ f.eval z₀ = s ∧ x = fun i => f.eval (z i) := by
  rw [shamir_eq] at hx
  obtain ⟨g, hg, rfl⟩ := Law.mem_support_map.1 hx
  have deg : (X * g).natDegree ≤ t - 1 :=
    mem_degreeLT_succ.1 (mul_mem_degreeLT (mem_support_randomPoly.1 hg) (by rw [natDegree_X, add_comm]))
  refine ⟨taylor (-z₀) (X * g + C s), by rw [natDegree_taylor, natDegree_add_C]; omega, ?_, _root_.funext fun i => ?_⟩
  · rw [taylor_eval]
    simp
  · rw [taylor_eval, ← sub_eq_add_neg, eval_add, eval_mul, eval_X, eval_C, add_comm]

/-- Repair takes `Ω(n log n)` bits. -/
theorem repair_bandwidth : RepairBandwidth := by
  intro α hα
  obtain ⟨c, hc, resilient⟩ := adaptive_constant_ratio α hα
  refine ⟨c, hc, ?_⟩
  filter_upwards [resilient, eventually_gt_atTop 0] with n resilient hn t ratio le p _ z₀ z hz other A decode repairs
  by_contra! cheap
  have pos : 1 ≤ t := (Nat.cast_pos (α := ℝ)).1 (lt_of_lt_of_le (by positivity) ratio)
  have secure := resilient t 0 (by simpa using ratio) le p (fun i => z i - z₀)
    ⟨fun i j same => hz (sub_left_inj.1 same), fun i => sub_ne_zero.2 (other i)⟩ Unit (.pure ()) (fun _ => A)
    (fun _ s x hx => by
      obtain ⟨f, deg, -, rfl⟩ := exists_codeword_of_sharing pos hx
      exact ⟨by simp [(repairs f deg).1], (cheap f deg).le⟩) 0 1
  have recovers (s : ZMod p) : ∀ x ∈ (shamir t (fun i => z i - z₀) s).support, decode (A.bits x) = s := fun x hx => by
    obtain ⟨f, deg, rfl, rfl⟩ := exists_codeword_of_sharing pos hx
    exact (repairs f deg).2
  have test := (statDist_le_iff.1 secure).pr_le fun view => decode view.2.2 = 0
  simp only [Law.pure_bind, Law.pr_map] at test
  rw [Law.pr_eq_one_iff.2 (recovers 0), Law.pr_eq_zero_iff.2 fun x hx => by simp [recovers 1 x hx], zero_add,
    ← exp_zero, exp_le_exp] at test
  linarith [(by positivity : 0 < (n : ℝ) ^ (0.9 : ℝ))]

end ShamirLeakage
