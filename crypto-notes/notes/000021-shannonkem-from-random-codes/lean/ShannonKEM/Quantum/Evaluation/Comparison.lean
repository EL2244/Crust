import ShannonKEM.QuantumSecurity
import ShannonKEM.Statements.Quantum
/-!
# The comparison with key search

The three bounds of `QuantumSecurity.lean`, for `t² = 2^j γ'`. What remains for each parameter set is a
list of inequalities between numbers. The solver is tuned separately for deep and for shallow attackers, and
for `t` above and below some `2^-s`. Below it the steps are larger, but the attacker has fewer queries.
-/
noncomputable section
namespace ShannonKEM.KEM.QuantumLevel
set_option exponentiation.threshold 600
variable {L : QuantumLevel} {pA pB : SD} {S most margin : ℕ} {deep : Bool} {r : Resources}
  {t u v low high δA δB : ℝ}

/-- The level with other decoding problems. -/
abbrev withProblems (L : QuantumLevel) (pA pB : SD) : QuantumLevel :=
  { L with keyProblem := pA, slotProblem := pB }

/-- With this margin, the key steps cost `δA t` and the slot steps `δB t`, if key search succeeds with
probability `t²` and `t` lies between `low` and `high`. -/
def HasSteps (L : QuantumLevel) (pA pB : SD) (most margin : ℕ) (deep : Bool) (low high δA δB : ℝ) : Prop :=
  (most ≤ 2 ^ 20 ∧ 0 < δA ∧ 0 < δB) ∧ ∀ (X : L.params.Implementation) {S r u v t} {j D : ℕ}, S ≤ most →
    L.Spends deep r u v → r.depth ≤ 2 * D → (L.withProblems pA pB).Assumption (margin + j) D →
    2 ^ j * (u + v) = t ^ 2 → 0 < t ∧ low ≤ t ∧ t ≤ high → HybridSteps X S r.observed (δA * t) (δB * t)

/-- In all four cases the steps are so small that `fits deep y high δA δB` holds, where the attacker has at most
`2 ^ y` queries and `t ≤ high`. The bounds on the steps hold up to `room * high`. -/
def StepsFit (L : QuantumLevel) (pA pB : SD) (most margin : ℕ) (room : ℝ)
    (fits : Bool → ℕ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ deep, ∃ s : ℕ,
    (∃ δA δB, L.HasSteps pA pB most margin deep (1 / 2 ^ s) room δA δB ∧
      fits deep (L.queryBits deep) 1 δA δB) ∧
    ∃ δA δB, L.HasSteps pA pB most margin deep 0 (room / 2 ^ s) δA δB ∧
      fits deep (L.queryBits deep - s) (1 / 2 ^ s) δA δB

section
variable (hL : L.IsSpecified) (facts : L.Facts)
include hL

theorem StepsFit.at {room fits} (h : L.StepsFit pA pB most margin room fits)
    (spends : L.Spends deep r u v) {j : ℕ}
    (total : 2 ^ j * (u + v) = t ^ 2) (t0 : 0 < t) (t1 : t ≤ 1) : ∃ low high δA δB y,
      L.HasSteps pA pB most margin deep low (room * high) δA δB ∧ low ≤ t ∧ t ≤ high ∧ r.queries ≤ 2 ^ y ∧
        fits deep y high δA δB := by
  have queries := (spends.mul (one_le_pow₀ (n := j) one_le_two)).queries_le hL (by linarith) t0.le t1
  obtain ⟨s, ⟨δA, δB, large⟩, δA', δB', small⟩ := h deep
  rcases le_total (1 / 2 ^ s) t with above | below
  · exact ⟨_, 1, δA, δB, _, by rw [mul_one]; exact large.1, above, t1,
      queries.trans (mul_le_of_le_one_right (by positivity) t1), large.2⟩
  · refine ⟨0, 1 / 2 ^ s, δA', δB', _, by rw [mul_one_div]; exact small.1, t0.le, below, queries.trans ?_, small.2⟩
    refine (mul_le_mul_of_nonneg_left below (by positivity)).trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)

include facts

theorem HasSteps.setting (h : L.HasSteps pA pB most margin deep low high δA δB) (X : L.params.Implementation)
    (hS : S ≤ most) {j D : ℕ} (spends : L.Spends deep r u v) (shallow : r.depth ≤ 2 * D)
    (hard : (L.withProblems pA pB).Assumption (margin + j) D) (total : 2 ^ j * (u + v) = t ^ 2)
    (range : 0 < t ∧ low ≤ t ∧ t ≤ high) : Setting X S deep r (2 ^ j * u) (2 ^ j * v) t δA δB :=
  ⟨hL, facts, hS.trans h.1.1, ⟨range.1, h.1.2⟩, spends.mul (one_le_pow₀ one_le_two), by linarith,
    h.2 X hS spends shallow hard total range⟩

omit hL facts in
private theorem exists_root (E : L.Attacker S) (j : ℕ) (small : 2 ^ j * γ' E ≤ 1) :
    ∃ deep r u v t, E.Within r ∧ L.Spends deep r u v ∧ r.depth = D' E ∧ 2 ^ j * (u + v) = t ^ 2 ∧
      (0 < t ∧ t ≤ 1) ∧ 2 ^ j * γ' E = t ^ 2 := by
  obtain ⟨deep, r, u, v, hE, spends, total, depth⟩ := exists_spends E
  have pos : 0 < γ' E := total ▸ spends.pos
  have square := (Real.sq_sqrt (show 0 ≤ 2 ^ j * γ' E by positivity)).symm
  exact ⟨deep, r, u, v, _, hE, spends, depth, total ▸ square,
    ⟨by positivity, (Real.sqrt_le_sqrt small).trans_eq Real.sqrt_one⟩, square⟩

/-- **General attackers, one ciphertext.** -/
theorem general (steps : L.StepsFit pA pB 1 margin 1 fun _ _ high δA δB =>
    2 * (δA + δB) + 1 / 100 ≤ 1 ∧ (2 * (δA + δB) + 1 / 100) * high ≤ 1 / 2) :
    (L.withProblems pA pB).ResistsGeneralAttackers 1 margin := by
  intro (X : L.params.Implementation) S hS (E : L.Attacker S) j hard small
  obtain ⟨deep, r, u, v, t, hE, spends, depth, total, ⟨t0, t1⟩, square⟩ := exists_root E j small
  obtain ⟨low, high, δA, δB, y, steps, above, below, -, fits⟩ := steps.at hL spends total t0 t1
  have h := steps.setting hL facts X hS (D := D' E) spends (by linarith [spends.depth]) hard total
    ⟨t0, above, by linarith⟩
  show _ ≤ min (1 / 2) √(2 ^ j * γ' E)
  rw [square, Real.sqrt_sq t0.le]
  exact (h.one_ciphertext hE hS t1).trans (le_min
    ((mul_le_mul_of_nonneg_left below (by linarith [h.pos.2])).trans fits.2)
    (mul_le_of_le_one_left t0.le fits.1))

/-- **General attackers, 2^20 ciphertexts.** -/
theorem general_many (steps : L.StepsFit pA pB (2 ^ 20) margin 1 fun deep y high δA δB =>
    let factor := (7 / 10 * y + 9 / 2) * (104 / 100 * L.guess deep + 1024 * δB) + 2 * δA + 1 / 500
    1024 * δB * high ≤ 1 / 160 ∧ factor ≤ 1 ∧ factor * high ≤ 1 / 2) :
    (L.withProblems pA pB).ResistsGeneralAttackers (2 ^ 20) margin := by
  intro (X : L.params.Implementation) S hS (E : L.Attacker S) j hard small
  obtain ⟨deep, r, u, v, t, hE, spends, depth, total, ⟨t0, t1⟩, square⟩ := exists_root E j small
  obtain ⟨low, high, δA, δB, y, steps, above, below, queries, thin, fits⟩ := steps.at hL spends total t0 t1
  have h := steps.setting hL facts X hS (D := D' E) spends (by linarith [spends.depth]) hard total
    ⟨t0, above, by linarith⟩
  obtain ⟨-, δA0, δB0⟩ := h.pos
  have g0 := L.guess_pos deep
  show _ ≤ min (1 / 2) √(2 ^ j * γ' E)
  rw [square, Real.sqrt_sq t0.le]
  exact (h.many_ciphertexts hE t1 ((mul_le_mul_of_nonneg_left below (by positivity)).trans thin) queries).trans
    (le_min ((mul_le_mul_of_nonneg_left below (by positivity)).trans fits.2)
      (mul_le_of_le_one_left t0.le fits.1))

/-- **One-circuit attackers**, on up to `σ²` ciphertexts. -/
theorem one_circuit (σ : ℝ) (count : 0 < σ ∧ most ≤ σ ^ 2)
    (steps : L.StepsFit pA pB most margin 2 fun deep y high δA δB =>
      let k := 104 / 100 + 34 * (σ * δB * high)
      (1212 / 1000 * y + 77 / 10) *
        (1001 / 1000 * (1006 / 1000 * (k * L.guess deep + σ * δB) + 2 * δA) ^ 2 + 1 / 7000) +
          2 ^ L.lam / 2 ^ 276 ≤ 1) :
    (L.withProblems pA pB).ResistsOneCircuitAttackers most margin := by
  intro (X : L.params.Implementation) S hS (E : L.Attacker S) j hard one
  show X.advantage E.accepts ≤ 2 ^ j * γ' E
  rcases le_total 1 (2 ^ j * γ' E) with large | small
  · exact (advantage_le_one X E).trans large
  obtain ⟨deep, r, u, v, t, hE, spends, depth, total, ⟨t0, t1⟩, square⟩ := exists_root E j small
  obtain ⟨low, high, δA, δB, y, steps, above, below, queries, fits⟩ := steps.at hL spends total t0 t1
  have h := steps.setting hL facts X hS (D := D' E) spends (by linarith [spends.depth]) hard total
    ⟨t0, above, by linarith⟩
  have both := steps.setting hL facts X hS (D := D' E) (t := 2 * t) spends.doubled (by rw [← depth]; rfl) hard
    (by linarith) ⟨by linarith, by linarith, by linarith⟩
  have bound := h.one_circuit hE both one ⟨count.1, (Nat.cast_le.2 hS).trans count.2⟩ t1
    (k := 104 / 100 + 34 * (σ * δB * high))
    (by linarith [mul_le_mul_of_nonneg_left below (mul_pos count.1 h.pos.2.2).le]) queries
  dsimp only at fits
  linarith [mul_le_mul_of_nonneg_right fits (sq_nonneg t), h.total ▸ h.spends.allowance]

end

/-- **One level lower.** Each level divides the chance of key search by 2^64. -/
theorem ResistsGeneralAttackers.lower {lower : QuantumLevel}
    (h : L.ResistsGeneralAttackers most margin)
    (apart : lower.lam + 64 ≤ L.lam ∧ lower.η + 64 ≤ L.η ∧ lower.twoβ + 64 ≤ L.twoβ) :
    L.MatchesLowerLevel lower most margin := by
  intro X S hS E j hj hard
  have divide {x : ℝ} (x0 : 0 ≤ x) {a b : ℕ} (h : a + 64 ≤ b) : x / 2 ^ b ≤ x / 2 ^ a / 2 ^ 64 := by
    rw [div_div, ← pow_add]
    exact div_le_div_of_nonneg_left x0 (by positivity) (pow_le_pow_right₀ one_le_two h)
  have smaller : γ' E ≤ lower.keySearch (T' E) E.gates (D' E) / 2 ^ 64 := by
    rw [keySearch, add_div, ← min_div_div_right (by positivity)]
    exact add_le_add (divide (by positivity) apart.1)
      (min_le_min (divide (by positivity) apart.2.1) (divide (by positivity) apart.2.2))
  have γ0 : 0 ≤ lower.keySearch (T' E) E.gates (D' E) := by unfold keySearch; positivity
  generalize lower.keySearch (T' E) E.gates (D' E) = γ at smaller γ0
  have j0 : (0 : ℝ) < 2 ^ j := by positivity
  replace smaller := mul_le_mul_of_nonneg_left smaller j0.le
  rcases le_total 1 γ with large | small
  · linarith [advantage_le_one X E]
  have product := mul_le_mul (pow_le_pow_right₀ (one_le_two (α := ℝ)) hj) small γ0 (by positivity)
  refine (h X S hS E j hard (by linarith)).trans ((min_le_right _ _).trans ?_)
  rw [← Real.sqrt_sq (show 0 ≤ γ + 2 ^ j / 2 ^ 66 by positivity)]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (γ - 2 ^ j / 2 ^ 66)])

end ShannonKEM.KEM.QuantumLevel
