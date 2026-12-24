import Vrf.Aborts.Proof.Top
/-! # The bound, with the constant 2 and ν + 1 -/
noncomputable section
namespace Vrf.Aborts
open Classical Common Qrom
open Vrf.Core (work)
open Quantum.Reset (le_of_all_t)
variable {Z X Y Req S Vd W : Type} {V : Z → Type} [Fintype Y] [Nonempty Y]
variable {point : Req → S → X} {shown : Vd → Bool} {F G : Prover Y Req S Vd} {sim : Req → PMF (Vd × Option (X × Y))}
variable {E : Env Z V} {first : Prog Z V W} {rest : W → Player V X Y Req Vd}

theorem sqrt_le_tangent {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) : 2 * √x ≤ t + x / t := by
  rw [← sub_le_iff_le_add', le_div_iff₀ ht]
  nlinarith [Real.sq_sqrt hx, sq_nonneg (√x - t)]
/-- a is the price of reprogramming, b and c those of hiding, and A their common bound. -/
theorem roots {D a b c A ν : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (ν0 : 0 ≤ ν) (one : D ≤ 1) (ha : a ≤ A)
    (hb : (√c + 2 * √b) ^ 2 ≤ A * ν) (h : ∀ t > 0, ∀ t' > 0, D ≤ t / 2 + t' + (a / t / 2 + a / 2 + b / t' + c)) :
    D ≤ 2 * √(A * (ν + 1)) := by
  have A0 := a0.trans ha
  have h₁ : D - a / 2 - c - 2 * √(1 * b) ≤ 2 * √(1 / 2 * (a / 2)) := le_of_all_t (by norm_num) (by positivity) fun t ht => by
    have := le_of_all_t (a := D - a / 2 - c - (1 / 2 * t + a / 2 / t)) zero_le_one b0 fun t' ht' => by
      have := h t ht t' ht'
      rw [div_right_comm] at this; linarith
    linarith
  rw [one_mul, show 1 / 2 * (a / 2) = (1 / 2) ^ 2 * a by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)] at h₁
  have M2 := Real.sq_sqrt (show 0 ≤ A * (ν + 1) by positivity)
  have M0 := Real.sqrt_nonneg (A * (ν + 1))
  generalize √(A * (ν + 1)) = M at *
  by_contra! big
  have sa := Real.sq_sqrt a0
  have sc := Real.sq_sqrt c0
  have ra := Real.sqrt_nonneg a
  have rb := Real.sqrt_nonneg b
  have rc := Real.sqrt_nonneg c
  generalize √a = x at *
  generalize √b = y at *
  generalize √c = z at *
  have sum : x ^ 2 + (z + 2 * y) ^ 2 ≤ M ^ 2 := by nlinarith
  have zM : z ≤ M := by nlinarith
  have cz : c ≤ z := by nlinarith
  have xM : a ≤ M / 2 := by nlinarith
  have : x + (z + 2 * y) ≤ 3 / 2 * M := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (x - (z + 2 * y))]) (by positivity) |>.2
  linarith

theorem sharp {good : W → Prop} {ε : W → ℝ} {e η₁ η₂ : ℝ} {hidden : Finset Vd} {q d h n : ℕ} (hE : Quantum.Tabled E all)
    (hh : ∀ v, ¬ shown v → v ∈ hidden) (c : ∀ w, Counted free hashes 1 q d h (rest w))
    (calls : ∀ w, Law.Calls (· matches .attempt _) (rest w) n) (e0 : 0 ≤ e) (h₁ : 0 ≤ η₁) (h₂ : 0 ≤ η₂)
    (he : mean (E.law first) (fun w => if good w then .ofReal (ε w) else 0) ≤ .ofReal e)
    (only : ∀ w, good w → Only (Ok point shown F G sim (ε w) η₁ η₂) (rest w)) :
    let gap := |real point E first rest F - simulated E first rest sim|
    let base := Core.mass (E.law first) {w | ¬ good w} + (η₁ + η₂) * attempts E first rest sim
    gap ≤ base + 2 * √((work q d h + n) * (hidden.card + 1) * n * e) ∧ (q = 0 → gap ≤ base + (h + n) * (hidden.card + 1) * n * e) := by
  intro gap base
  refine ⟨?_, ?_⟩
  · obtain ⟨q', c, lq, lw⟩ : ∃ q' : ℕ, (∀ w, Counted free hashes 1 q' d h (rest w)) ∧ q' ≤ q ∧ q' ≤ q * d := by
      rcases d with _ | d
      exacts [⟨0, fun w => counted_flat (c w), zero_le, zero_le⟩, ⟨q, c, le_rfl, Nat.le_mul_of_pos_right _ d.succ_pos⟩]
    have lq : (q' : ℝ) ≤ q := by exact_mod_cast lq
    have lw : (q' : ℝ) + h ≤ work q d h := by
      have : (q' : ℝ) ≤ q * d := by exact_mod_cast lw
      have u := Real.sq_sqrt (show (0 : ℝ) ≤ q * d by positivity)
      have v := Real.sq_sqrt (show (0 : ℝ) ≤ h by positivity)
      rw [work]; nlinarith [mul_nonneg (Real.sqrt_nonneg (h : ℝ)) (Real.sqrt_nonneg ((q : ℝ) * d)), Nat.cast_nonneg (α := ℝ) q']
    have b0 : 0 ≤ base := by simp only [base, Core.mass, attempts]; positivity
    have w0 := work_nonneg q d h
    rw [← sub_le_iff_le_add', show (work q d h + n) * (hidden.card + 1) * n * e = (work q d h + n) * (n * e) * (hidden.card + 1) by ring]
    refine roots (a := (q' + (h + n)) * (n * e)) (b := q' * d * (n * (hidden.card * e))) (c := h * (n * (hidden.card * e)))
      (by positivity) (by positivity) (by positivity) (by positivity) ?_ (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) ?_ fun t ht t' ht' => ?_
    · have r : 0 ≤ real point E first rest F := Env.pr_nonneg _ _
      have r' : real point E first rest F ≤ 1 := Env.pr_le_one _ _
      have s : 0 ≤ simulated E first rest sim := ENNReal.toReal_nonneg
      have s' : simulated E first rest sim ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using event_le_one _ _)
      have : gap ≤ 1 := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
      linarith
    · calc _ ≤ (√(h * (n * (hidden.card * e))) + 2 * √(q * d * (n * (hidden.card * e)))) ^ 2 := by gcongr
        _ = work q d h * (n * e) * hidden.card := by rw [← work_mul (by positivity)]; ring
        _ ≤ _ := by gcongr; simp
    · refine sub_le_iff_le_add'.2 ((linear (u := t / 2 + t') (v := n * (q' + (h + n)) / t / 2 + n * (q' + (h + n)) / 2 +
        q' * d * (n * hidden.card) / t' + h * (n * hidden.card)) hE hh c calls e0 h₁ h₂ he only (by positivity) (by positivity)
        fun ε' y p0 hy _ => ?_).trans_eq (by ring))
      have u := sqrt_le_tangent (show 0 ≤ n * (q' + (h + n)) * ε' by positivity) ht
      have v := sqrt_le_tangent (show 0 ≤ q' * d * (n * (hidden.card * ε')) by positivity) ht'
      ring_nf at u v hy ⊢
      linarith
  · rintro rfl
    refine (linear (u := 0) (v := (h + n) * (hidden.card + 1) * n) hE hh c calls e0 h₁ h₂ he only le_rfl (by positivity)
      fun ε' y p0 _ hy => ?_).trans_eq (by rw [zero_add])
    have : 0 ≤ n * n * (hidden.card * ε') := by positivity
    simp only [Nat.cast_zero, zero_mul, Real.sqrt_zero]
    nlinarith [hy rfl]
end Vrf.Aborts
