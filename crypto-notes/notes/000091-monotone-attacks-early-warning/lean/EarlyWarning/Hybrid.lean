import EarlyWarning.Hybrid.Instances
import EarlyWarning.Hybrid.Time
import EarlyWarning.Search

/-!
# The hybrid argument (Section 9.1)

An algorithm that lists the secret gives a chain of 30 distinguishers. The security proof follows the square root of their
acceptance probabilities along the chain. The test on the exchange follows the probabilities themselves.
-/

noncomputable section
namespace EarlyWarning
open Hybrid

/-- **Lemma 9.2.** The algorithm is given the matrix in place of the oracle `G`, and `82.9 * 2 ^ 30` takes the place of `T₁`. -/
theorem Finder.exists_hybrids {ops} {B : Finder} {T Q : ℝ} (time : Samples ops B T) (few : B.ListsAtMost Q) {v : ℕ} (hv : v ≤ t) :
    ∃ p : ℕ → ℝ, p 0 = B.finds v ∧ p 30 ≤ Q / M ^ K ∧ ∀ ℓ < 30, ∃ D : TopRows → Law Bool,
      Samples ops D (T + 82.9 * 2 ^ 30) ∧ (χ v).ex (acceptsSyndrome D) = p ℓ ∧ acceptsUniform D = p (ℓ + 1) := by
  have := J_eq
  have same {a b a' b' : ℕ} (ha : a = a' := by omega) (hb : b = b' := by omega) : hybrid B v a b = hybrid B v a' b' := by rw [ha, hb]
  refine ⟨fun ℓ => hybrid B v (min ℓ J) (ℓ - J), (same).trans (hybrid_zero B v), (same).trans_le (hybrid_last B v few), fun ℓ _ => ?_⟩
  by_cases recipient : ℓ < J
  · exact ⟨_, samples_onRecipient time hv ⟨ℓ, recipient⟩, (onRecipient_syndrome ..).trans (same (a := ℓ)),
      (onRecipient_uniform ..).trans (same (a := ℓ + 1))⟩
  · exact ⟨_, samples_onSender time hv ⟨ℓ - J, by omega⟩, (onSender_syndrome ..).trans (same (b := ℓ - J)),
      (onSender_uniform ..).trans (same (b := ℓ - J + 1))⟩

theorem le_of_small_steps {p : ℕ → ℝ} {n : ℕ} {c : ℝ} (h : ∀ ℓ < n, p ℓ ≤ p (ℓ + 1) + c) : p 0 ≤ p n + n * c := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; linarith [ih fun ℓ _ => h ℓ (by omega), h n n.lt_succ_self]

/-- There are more than `2 ^ 153` secrets. -/
theorem div_secrets_le {Q : ℝ} (h : 0 ≤ Q) : Q / M ^ K ≤ Q / 2 ^ 153 :=
  div_le_div_of_nonneg_left h (by positivity) (by norm_num [M_eq, K_eq])

/-- Under the assumption, the secret is hard to list. This is Step 3 of the proof of Theorem 9.1. -/
theorem Finder.finds_le {ops} (hard : DecodingCosts ops (2 ^ 162)) {B : Finder} {T : ℝ} (time : Samples ops B T)
    (few : B.ListsAtMost T) (long : 2 ^ 38 ≤ T) : B.finds t ≤ 0.2 * T / 2 ^ 128 := by
  obtain ⟨p, first, last, steps⟩ := B.exists_hybrids time few le_rfl
  have nonneg : 0 ≤ T := le_trans (by positivity) long
  obtain ⟨c, hc⟩ : ∃ c, c = 77 * (1.4 * T) / 2 ^ 147 := ⟨_, rfl⟩
  have step (ℓ) (h : ℓ < 30) : √(p ℓ) ≤ √(p (ℓ + 1)) + √c := by
    obtain ⟨D, time, real, uniform⟩ := steps ℓ h
    rw [← real, ← uniform, hc]
    exact sqrt_accepts_le hard (time.runsIn.mono (by rw [size_bool]; norm_num at long ⊢; linarith)) (by linarith)
  have guessing : √(p 30) ≤ √c := Real.sqrt_le_sqrt (last.trans ((div_secrets_le nonneg).trans (by rw [hc]; norm_num; linarith)))
  have total : √(p 0) ≤ 31 * √c := by
    have := le_of_small_steps (p := fun ℓ => √(p ℓ)) step
    push_cast at this
    linarith
  calc B.finds t ≤ (31 * √c) ^ 2 := first ▸ (Real.sqrt_le_iff.1 total).2
    _ = 31 ^ 2 * c := by rw [mul_pow, Real.sq_sqrt (by rw [hc]; positivity)]
    _ ≤ 0.2 * T / 2 ^ 128 := by rw [hc]; norm_num; linarith

/-- If the secret is listed much more often than by guessing, then one of the distinguishers has a large advantage. -/
theorem Finder.exists_distinguisher {ops} {B : Finder} {T Q ε : ℝ} (time : Samples ops B T) (few : B.ListsAtMost Q) {v : ℕ}
    (hv : v ≤ t) (often : Q / M ^ K + 30 * ε < B.finds v) : ∃ D, RunsIn ops D (T + 83 * 2 ^ 30) ∧ ε < distinguishes D v := by
  obtain ⟨p, first, last, steps⟩ := B.exists_hybrids time few hv
  obtain ⟨ℓ, h, large⟩ : ∃ ℓ < 30, p (ℓ + 1) + ε < p ℓ := by
    by_contra! small
    have := le_of_small_steps small
    push_cast at this
    linarith
  obtain ⟨D, time, real, uniform⟩ := steps ℓ h
  refine ⟨_, (time.comp_wiring topRows isWiring_topRows).runsIn.mono (by rw [size_bool]; norm_num; linarith), ?_⟩
  rw [distinguishes_topRows, real, uniform]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

end EarlyWarning
