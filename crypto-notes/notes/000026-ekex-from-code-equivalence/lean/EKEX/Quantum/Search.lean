import EKEX.Quantum.Prefix
import EKEX.Quantum.Math.Sinc
import EKEX.Cost.Sizes

/-! # Amplitude amplification, and search with an unknown probability of success

A circuit answers or not. If we know how often it answers, one amplification makes an answer likely. If we know only a lower bound, we make
trials of lengths `M / 2, M / 4, …`. They all fail with probability `∏ cos² (M θ / 2ⁱ) = (sin (M θ) / (M θ))²`. -/

noncomputable section
namespace EKEX
open Complexity Shared.Quantum
open Real (sin cos sinc)
set_option exponentiation.threshold 3000
variable {G : GateSet} {α β : Type} [Bits α] [Bits β] {T : ℝ} {K : LongHash → α → Law (Option β)} [Faithful β]

/-- The result is an answer that `μ` can give. -/
def AnswerOf (μ : Law (Option β)) (o : Option β) : Prop := o ≠ none ∧ o ∈ μ.support

/-- Amplification also magnifies the errors of the samplers, but impossible results stay negligible. -/
theorem Quantum.amplify_odd (h : Quantum G K T) (large : 2 ^ 60 ≤ T) (t : ℕ) (small : (2 * t + 1) * T ≤ 2 ^ 900) :
    ∃ K' : LongHash → α → Law (Option β), Quantum G K' (1.001 * (2 * t + 1) * T) ∧ ∀ H x θ, (K H x).pr (· ≠ none) = sin θ ^ 2 →
      sin ((2 * t + 1) * θ) ^ 2 - 1 / 2 ^ 100 ≤ (K' H x).pr (AnswerOf (K H x)) ∧ (K' H x).pr (· ∉ (K H x).support) ≤ 1 / 2 ^ 100 := by
  classical
  letI := longModel G
  obtain ⟨g, q, ⟨R, h, close⟩, size⟩ := h
  obtain ⟨g0, q0⟩ := h.nonneg
  have m0 : (0 : ℝ) ≤ 2 * t + 1 := by positivity
  obtain ⟨good, bit, flag⟩ : ∃ good : Raw (Option β) → Bool, HasCirc good 0 ∧ ∀ o, good (bits o) ↔ o ≠ none :=
    ⟨fun r => r (.inl ()) = 1, IsProj.hasCirc fun _ => .inl ⟨⟨.inl (), ()⟩, funext fun r =>
      (by decide : ∀ b : F2, b = if decide (b = 1) then 1 else 0) (r (.inl ()))⟩,
      fun | none => iff_of_false Bool.false_ne_true (fun ne => ne rfl) | some _ => iff_of_true rfl (Option.some_ne_none _)⟩
  obtain ⟨R', h, amplified⟩ := h.amplify bit t
  obtain ⟨decode, decodes⟩ : ∃ decode : Raw (Option β) → Option β, ∀ o, decode (bits o) = o := ⟨_, Function.leftInverse_invFun Faithful.inj⟩
  have impossible H x (E : Raw (Option β) → Prop) (never : ∀ o ∈ (K H x).support, ¬E (bits o)) :
      (R' H (bits x)).pr E ≤ (2 * t + 1) ^ 2 * (g ^ 2 / 2 ^ 2000) := by
    obtain ⟨φ, angle⟩ := exists_angle (R H (bits x)) (good ·)
    have before := (close H x).pr_le E
    rw [Law.pr_map, Law.pr_eq_zero_iff.2 never, zero_add] at before
    refine le_trans ?_ (mul_le_mul_of_nonneg_left before (sq_nonneg _))
    rw [Law.pr_eq_sum, Law.pr_eq_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => (amplified H _ φ angle r).1
  have tiny : ((2 * t + 1) * g) ^ 2 ≤ (2 ^ 900) ^ 2 :=
    pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left (by linarith) m0).trans small) 2
  refine ⟨fun H x => (R' H (bits x)).map decode, ⟨_, _, ⟨R', h, fun H x => ?_⟩, ?_⟩, fun H x θ answers => ⟨?_, ?_⟩⟩
  · refine (close_map_map (R' H (bits x)) id fun r => bits (decode r)).mono ((impossible H x _ fun o _ => by simp [decodes]).trans ?_)
    rw [← mul_div_assoc, ← mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) m0) 2) (by positivity)
  · linarith [mul_le_mul_of_nonneg_left (by linarith : g + q + 2 ^ 8 ≤ 1.001 * T) (Nat.cast_nonneg t)]
  · obtain ⟨φ, angle⟩ := exists_angle (R H (bits x)) (good ·)
    have rate := close H x (good ·)
    have before := (close H x).symm.pr_le fun r => good r ∧ AnswerOf (K H x) (decode r)
    simp only [Law.pr_map, flag, angle, answers] at rate
    rw [Law.pr_map, Law.pr_congr_support (K H x) (F := (· ≠ none)) fun o mem => by simp only [flag, decodes, AnswerOf, mem, and_true, and_self],
      answers] at before
    have after : gain t φ ^ 2 * ((R H (bits x)).pr fun r => good r ∧ AnswerOf (K H x) (decode r)) ≤
        ((R' H (bits x)).map decode).pr (AnswerOf (K H x)) := by
      refine le_of_eq_of_le ?_ (Law.pr_mono (R' H (bits x)) (E := fun r => good r ∧ AnswerOf (K H x) (decode r)) fun _ => And.right)
      rw [Law.pr_eq_sum, Law.pr_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r mem => ((amplified H _ φ angle r).2 (Finset.mem_filter.1 mem).2.1).symm
    have lipschitz := (abs_le.1 ((abs_amplified_sub_le (2 * t + 1) φ θ).trans (mul_le_mul_of_nonneg_left rate (sq_nonneg _)))).1
    push_cast at lipschitz
    rw [← gain_mul_sin t φ] at lipschitz
    linarith [mul_le_mul_of_nonneg_left before (sq_nonneg (gain t φ)), mul_le_mul_of_nonneg_left (abs_le.1 rate).2 (sq_nonneg (gain t φ)),
      mul_le_mul_of_nonneg_right (gain_sq_le t φ) (sq_nonneg g)]
  · exact (impossible H x (decode · ∉ (K H x).support) fun o mem => by rwa [decodes, not_not]).trans (by linarith)

/-- **Amplitude amplification.** -/
theorem Quantum.amplify {m : ℕ} (h : Quantum G K T) (large : 2 ^ 60 ≤ T) (odd : Odd m) (small : m * T ≤ 2 ^ 900) :
    ∃ K' : LongHash → α → Law (Option β), Quantum G K' (1.001 * m * T) ∧
      ∀ H x θ, (K H x).pr (· ≠ none) = sin θ ^ 2 → sin (m * θ) ^ 2 - 1 / 2 ^ 100 ≤ (K' H x).pr (AnswerOf (K H x)) := by
  obtain ⟨t, rfl⟩ := odd
  rw [show ((2 * t + 1 : ℕ) : ℝ) = 2 * t + 1 by simp] at small ⊢
  obtain ⟨K', quantum, amplified⟩ := h.amplify_odd large t small
  exact ⟨K', quantum, fun H x θ answers => (amplified H x θ answers).1⟩

/-- `n` trials of halving lengths, each rounded to an odd number. The result is the first answer. -/
theorem Quantum.trials (h : Quantum G K T) (large : 2 ^ 60 ≤ T) (n : ℕ) {M : ℝ} (pos : 0 < M) (short : M ≤ 2 ^ n) (small : M * T ≤ 2 ^ 890)
    (modest : T ≤ 2 ^ 890) :
    ∃ K' : LongHash → α → Law (Option β), Quantum G K' (1.001 * (M + n) * T + (n + 1) * (2 ^ 14 * (len α + len (Option β)))) ∧
      ∀ H x θ, (K H x).pr (· ≠ none) = sin θ ^ 2 → 0 < θ → θ ≤ 1 / 2 ^ 41 →
        (K' H x).pr (¬AnswerOf (K H x) ·) ≤ sinc (M * θ) ^ 2 + (n + 1) / 2 ^ 40 := by
  induction n generalizing M with
  | zero =>
    refine ⟨_, (quantum_of_circuit (IsProj.const none).hasCirc le_rfl).mono ?_, fun H x θ _ θ0 hθ => (Law.pr_le_one _ _).trans ?_⟩
    · push_cast
      linarith [mul_pos pos (by linarith : 0 < T), Nat.cast_nonneg (α := ℝ) (len α), Nat.cast_nonneg (α := ℝ) (len (Option β))]
    · have := mul_le_mul_of_nonneg_right short θ0.le
      push_cast; linarith [one_sub_le_sinc_sq (mul_pos pos θ0) (by linarith)]
  | succ n ih =>
    classical
    obtain ⟨M, rfl⟩ : ∃ half, M = 2 * half := ⟨M / 2, by ring⟩
    have T0 : 0 ≤ T := by linarith
    have M0 : 0 < M := by linarith
    obtain ⟨t, below, above⟩ : ∃ t : ℕ, t ≤ M / 2 ∧ M / 2 < t + 1 := ⟨_, Nat.floor_le (by linarith), Nat.lt_floor_add_one _⟩
    have length := mul_le_mul_of_nonneg_right below T0
    obtain ⟨first, quantum, amplified⟩ := h.amplify_odd large t (by linarith)
    obtain ⟨rest, quantum', ih⟩ := ih M0 (by rw [pow_succ] at short; linarith) (by linarith)
    have choose : HasCirc (fun z : (α × Option β) × Option β => z.1.2.or z.2) (4 * (len α + len (Option β))) :=
      ((HasCirc.ite ((IsProj.id.fst.snd.bit (β := Option β) (Sum.inl ())).hasCirc (s := 0)) (IsProj.id.fst.snd.hasCirc (s := 0))
        (IsProj.id.snd.hasCirc (s := 0))).mono (by omega)).congr fun ⟨⟨_, o⟩, _⟩ => by cases o <;> rfl
    refine ⟨fun H x => (first H x).bind fun o => (rest H x).map o.or, (quantum.bind ((quantum'.ignore .fst).bind
      (quantum_of_circuit choose (by simp only [Complexity.len_prod]; omega)))).mono (by push_cast; linarith), fun H x θ answers θ0 hθ => ?_⟩
    obtain ⟨likely, possible⟩ := amplified H x θ answers
    have both : ((first H x).bind fun o => (rest H x).map o.or).pr (¬AnswerOf (K H x) ·) ≤
        (first H x).pr (¬AnswerOf (K H x) ·) * (rest H x).pr (¬AnswerOf (K H x) ·) + (first H x).pr (· ∉ (K H x).support) := by
      rw [Law.pr_bind, (first H x).pr_eq, (first H x).pr_eq, ← Law.ex_mul_const, ← Law.ex_add]
      refine Law.ex_mono _ fun o => ?_
      have := (rest H x).pr_nonneg (¬AnswerOf (K H x) ·)
      by_cases mem : o ∈ (K H x).support
      · cases o <;> simp [Law.pr_map, AnswerOf, mem]
      · rw [ite_eq_left mem, ite_eq_left fun h => mem h.2]; exact (Law.pr_le_one _ _).trans (by linarith)
    have rounded : |(2 * t + 1) * θ - M * θ| ≤ θ := by
      rw [← sub_mul, abs_mul, abs_of_pos θ0]; exact mul_le_of_le_one_left θ0.le (abs_le.2 ⟨by linarith, by linarith⟩)
    have fails : (first H x).pr (¬AnswerOf (K H x) ·) ≤ cos (M * θ) ^ 2 + 3 / 2 ^ 42 := by
      rw [Law.pr_not]; linarith [cos_sq_le_add ((2 * t + 1) * θ) (M * θ), Real.cos_sq' ((2 * t + 1) * θ)]
    rw [mul_assoc, sinc_two_mul (mul_pos M0 θ0), mul_pow]; push_cast
    linarith [mul_le_mul_of_nonneg_right fails ((rest H x).pr_nonneg (¬AnswerOf (K H x) ·)), (rest H x).pr_le_one (¬AnswerOf (K H x) ·),
      mul_le_mul_of_nonneg_left (ih H x θ answers θ0 hθ) (sq_nonneg (cos (M * θ))),
      mul_le_mul_of_nonneg_right (Real.cos_sq_le_one (M * θ)) (by positivity : (0 : ℝ) ≤ n + 1)]

/-- **Search with an unknown probability of success** (the paper's ψ₀). -/
theorem Quantum.search {M : ℝ} (h : Quantum G K T) (large : 2 ^ 60 ≤ T) (pos : 1 ≤ M) (small : M * T ≤ 2 ^ 890) :
    ∃ K' : LongHash → α → Law (Option β), Quantum G K' ((1.001 * M + 2000) * T + 2 ^ 40 * (len α + len β)) ∧
      ∀ H x a, (K H x).pr (· ≠ none) ≤ 1 / 2 ^ 84 → 0 < a → a ^ 2 ≤ M ^ 2 * (K H x).pr (· ≠ none) →
        min 0.952 (1 - (sin a / a) ^ 2) - 1 / 2 ^ 30 ≤ (K' H x).pr (AnswerOf (K H x)) := by
  have M0 : 0 < M := by linarith
  obtain ⟨K', quantum, fails⟩ := h.trials large 830 M0 (by linarith [mul_le_mul_of_nonneg_left large M0.le]) small
    ((le_mul_of_one_le_left (by linarith) pos).trans small)
  refine ⟨K', quantum.mono ?_, fun H x a rare a0 enough => ?_⟩
  · have : (len (Option β) : ℝ) ≤ 1 + len β := by exact_mod_cast Size.len_option le_rfl
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) (len α), Nat.cast_nonneg (α := ℝ) (len β)]
  obtain ⟨s, s0, answers⟩ : ∃ s, 0 ≤ s ∧ (K H x).pr (· ≠ none) = s ^ 2 := ⟨_, Real.sqrt_nonneg _, (Real.sq_sqrt (Law.pr_nonneg _ _)).symm⟩
  rw [answers] at rare enough
  have tiny : s ≤ 1 / 2 ^ 42 := by linarith [sq_nonneg (s - 1 / 2 ^ 42)]
  have reach : a ≤ M * s := (le_abs_self a).trans (abs_le_of_sq_le_sq (by linarith) (by positivity))
  have sine : sin (Real.arcsin s) = s := Real.sin_arcsin (by linarith) (by linarith)
  have reach := reach.trans (mul_le_mul_of_nonneg_left (sine.ge.trans (Real.sin_le (Real.arcsin_nonneg.2 s0))) M0.le)
  have fails := fails H x (Real.arcsin s) (by rw [sine, answers]) (lt_of_mul_lt_mul_left (by linarith) M0.le)
    ((Real.arcsin_le_iff_le_sin' ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_d4]⟩).2
      (by linarith [Real.sin_gt_sub_cube (x := 1 / 2 ^ 41) (by positivity)]))
  rw [Law.pr_not] at fails; push_cast at fails
  rw [← Real.sinc_of_ne_zero a0.ne']
  rcases le_max_iff.1 (sinc_sq_le a0 reach) with late | early
  · linarith [min_le_left 0.952 (1 - sinc a ^ 2)]
  · linarith [min_le_right 0.952 (1 - sinc a ^ 2)]

end EKEX
