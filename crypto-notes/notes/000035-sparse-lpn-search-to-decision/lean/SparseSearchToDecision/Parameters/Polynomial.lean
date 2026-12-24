import Shared.Complexity.PolyTime
import SparseSearchToDecision.Parameters.Hardness

/-!
# Polynomial hardness (Theorems 3.2 and 3.3)

Take `b = n ^ β` for a small `β`. Then every constant `L` is affordable, and the reduction runs in polynomial time. So
if search is hard, then an efficient distinguisher is weak for every constant `L`, and Lemma 9.1 bounds its advantage.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Filter

variable {k t L : ℕ} {σ γ β : ℝ} {model : Positions} {ε : ℕ → ℝ}

/-- The exponents `β` of `b` that a loss of `n ^ γ` pays for. -/
structure SmallExponent (γ β : ℝ) : Prop where
  pos : 0 < β
  lt_one : β < 1
  le : β ≤ γ / 2

theorem exists_smallExponent (γ_pos : 0 < γ) : ∃ β : ℚ, SmallExponent γ β := by
  obtain ⟨β, pos, lt⟩ := exists_rat_btwn (lt_min one_pos (half_pos γ_pos))
  exact ⟨β, pos, (lt_min_iff.1 lt).1, (lt_min_iff.1 lt).2.le⟩

theorem SmallExponent.affordable (h : SmallExponent γ β) (C t : ℕ) (L_pos : 0 < L) :
    ∀ᶠ n : ℕ in atTop, ∀ m, n ≤ m → C * L ^ (t + 2) * m ^ 2 ≤ n ^ t →
      Affordable C t n m (polynomialBase β n) L ((n : ℝ) ^ (2 * γ / 3)) (power n γ) := by
  obtain ⟨β_pos, lt_one, le⟩ := h
  have γ_pos : 0 < γ := by linarith
  have base : ∀ᶠ n in atTop, 2 ≤ polynomialBase β n ∧ polynomialBase β n ≤ n := by growth
  have samples : ∀ᶠ n : ℕ in atTop,
      C * ((polynomialBase β n + (n : ℝ) ^ (2 * γ / 3)) * L ^ 3 * Nat.log 2 n) ≤ power n γ := by growth
  filter_upwards [eventually_ge_atTop C, base, samples] with n large ⟨two_le_b, b_le⟩ samples m many sparse
  exact ⟨⟨large, by omega, L_pos, two_le_b, b_le, sparse⟩, samples⟩

theorem SmallExponent.affordable_power (h : SmallExponent γ β) (C : ℕ) (L_pos : 0 < L) (one_le : 1 ≤ σ)
    (below : σ < t / 2) : ∀ᶠ n : ℕ in atTop,
      Affordable C t n (power n σ) (polynomialBase β n) L ((n : ℝ) ^ (2 * γ / 3)) (power n γ) := by
  have sparse : ∀ᶠ n in atTop, C * L ^ (t + 2) * power n σ ^ 2 ≤ n ^ t := by growth
  filter_upwards [h.affordable C t L_pos, sparse] with n affordable sparse
  exact affordable _ (le_power one_le n) sparse

/-! ## Circuits -/

section
variable {P : ℕ → Predicate k} {Hard : (ℕ → ℕ) → Prop}

/-- If search is hard, then circuits of polynomial size are weak for every constant `L`. -/
theorem Reduces.weak (reduces : Reduces model P t σ γ Hard) (hard : ∀ c : ℕ, Hard (· ^ c)) (one_le : 1 ≤ σ)
    (below : σ < t / 2) (small : SmallExponent γ β) (L_pos : 0 < L) (c : ℕ) :
    ∀ᶠ n in atTop, ∀ [NeZero n] (D : Samples n (power n σ) k → F2), HasCirc D (n ^ c) →
      Weak model (P n) t (polynomialBase β n) L (deterministic D) := by
  obtain ⟨C, reduces⟩ := reduces
  filter_upwards [reduces _ (fun _ _ le => Nat.pow_le_pow_left le _) (hard (c + C * L + 2)),
    small.affordable_power C L_pos one_le below, eventually_ge_atTop 2] with n rulesOut affordable two _ D circuit
  exact rulesOut _ L (n ^ c) D affordable (by pow_bound) circuit

end

/-- **Theorems 3.2 and 3.3**, for circuits, in either model. -/
theorem looksRandom_of_hard (one_le : 1 ≤ σ) (below : σ < t / 2) (γ_pos : 0 < γ)
    (overlap : BoundsOverlap model k t σ ε) : ∃ C : ℝ,
    ∀ {P : ℕ → Predicate k} {Hard : (ℕ → ℕ) → Prop}, Reduces model P t σ γ Hard → (∀ c : ℕ, Hard (· ^ c)) →
      LooksRandom (hypergraphs k σ model) P (WithAdvantage fun n => C * ε n) ∧
      ∀ w, GirthBound t σ w → LooksRandom ((hypergraphs k σ model).givenGirth t w) P Polynomially := by
  have three := three_le_of_exponent one_le below
  obtain ⟨β, small⟩ := exists_smallExponent γ_pos
  obtain ⟨L, L_pos, C, bound⟩ := advantage_le_of_weak three small.pos overlap
  refine ⟨C, fun reduces hard => ⟨fun c => ?_, fun w girth c => ?_⟩⟩
  · filter_upwards [bound, reduces.weak hard one_le below small L_pos c] with n bound weak _
    exact pseudorandomGiven_planted_iff.2 fun D circuit => bound _ _ (weak D circuit)
  · obtain ⟨δ, δ_small, short⟩ := girth.exists_exponent three
    obtain ⟨L, L_pos, bound⟩ := advantage_given_girth_le_of_weak model k three small.pos δ_small c
    filter_upwards [bound w short (girth.1.eventually_ge_atTop _), reduces.weak hard one_le below small L_pos c]
      with n bound weak _
    rw [Nat.cast_pow]
    exact pseudorandomGiven_planted_iff.2 fun D circuit => bound _ _ (weak D circuit)

/-- A constant girth is enough for the advantage `n ^ -c`. -/
theorem looksRandom_given_constant_girth (model : Positions) (k c : ℕ) (one_le : 1 ≤ σ) (below : σ < t / 2)
    (γ_pos : 0 < γ) : ∃ w : ℕ,
    ∀ {P : ℕ → Predicate k} {Hard : (ℕ → ℕ) → Prop}, Reduces model P t σ γ Hard → (∀ c : ℕ, Hard (· ^ c)) →
      LooksRandom ((hypergraphs k σ model).givenGirth t fun _ => w) P (WithAdvantage fun n => 1 / n ^ c) := by
  obtain ⟨β, small⟩ := exists_smallExponent γ_pos
  obtain ⟨L, L_pos, bound⟩ := advantage_given_girth_le_of_weak (σ := σ) (δ := 0) model k
    (three_le_of_exponent one_le below) small.pos (by linarith) c
  refine ⟨L + 1, fun reduces hard degree => ?_⟩
  filter_upwards [bound (fun _ => L + 1) (.const _) (.of_forall fun _ => le_rfl),
    reduces.weak hard one_le below small L_pos degree] with n bound weak _
  exact pseudorandomGiven_planted_iff.2 fun D circuit => bound _ _ (weak D circuit)

/-! ## Probabilistic polynomial time -/

/-- For a rational exponent, `n ^ σ` is an integer root of an integer power, so it can be computed. -/
theorem polyTime_power {σ : ℚ} (nonneg : (0 : ℝ) ≤ σ) : PolyTime fun n => power n σ := by
  have numerator : (σ : ℝ) * σ.den = σ.num.toNat := by
    rw [← Int.cast_natCast σ.num.toNat, Int.toNat_of_nonneg (Rat.num_nonneg.2 (mod_cast nonneg))]
    exact_mod_cast σ.mul_den_eq_num
  have root (n : ℕ) : power n σ = Nat.nthRoot σ.den (n ^ σ.num.toNat) := eq_of_forall_le_iff fun a => by
    have power_nonneg := Real.rpow_nonneg n.cast_nonneg σ
    rw [power, Nat.le_floor_iff power_nonneg, Nat.le_nthRoot_iff σ.den_nz,
      ← pow_le_pow_iff_left₀ a.cast_nonneg power_nonneg σ.den_nz, ← Real.rpow_mul_natCast n.cast_nonneg, numerator,
      Real.rpow_natCast]
    norm_cast
  rw [funext root]
  polytime

variable {σ β : ℚ} {η : ℕ → ℝ}

/-- If search is hard for uniform algorithms, then uniform distinguishers are weak for every constant `L`. -/
theorem UniformlySearchHard.weak (hard : UniformlySearchHard (hypergraphs k (σ + γ) model) η) (rate : NoiseRate γ η)
    (one_le : (1 : ℝ) ≤ σ) (below : (σ : ℝ) < k / 2) (small : SmallExponent γ β) (L_pos : 0 < L)
    {D : ∀ n, Samples n (power n σ) k → Law F2} (efficient : PPT D) :
    ∀ᶠ n in atTop, ∀ [NeZero n], Weak model (noisyXor (η n)) k (polynomialBase β n) L (D n) := by
  obtain ⟨C, reduction⟩ := exists_solver_ppt (three_le_of_exponent one_le below)
  have base : PolyTime (polynomialBase β) := by
    have := polyTime_power small.pos.le
    polytime
  obtain ⟨solver, fast, succeeds⟩ :=
    reduction (power · σ) (polynomialBase β) (power · (σ + γ)) L D (polyTime_power (by linarith)) base efficient
  filter_upwards [hard solver fast, rate, small.affordable_power C L_pos one_le below, eventually_ge_atTop 5]
    with n fails ⟨nonneg, bias⟩ affordable large _
  obtain ⟨lt_half, quiet⟩ := noise_bounds (NeZero.pos n) bias
  refine not_le.1 fun advantage => (half_lt_success large).not_ge (le_trans ?_ fails)
  exact succeeds model n (η n) affordable.inRange nonneg lt_half advantage
    (affordable.enough_samples le_rfl (le_power one_le n) (power_mul_power_le (NeZero.pos n)) (by positivity) quiet)

/-- **Theorem 3.2**, for probabilistic polynomial time, in either model. -/
theorem uniformlyLooksRandom_of_hard (one_le : (1 : ℝ) ≤ σ) (below : (σ : ℝ) < k / 2) (γ_pos : 0 < γ)
    (overlap : BoundsOverlap model k k σ ε) : ∃ C : ℝ,
    ∀ η, NoiseRate γ η → UniformlySearchHard (hypergraphs k (σ + γ) model) η →
      UniformlyLooksRandom (hypergraphs k σ model) (noisyXor ∘ η) (fun n => C * ε n) ∧
      ∀ w, GirthBound k σ w → ∀ c : ℕ,
        UniformlyLooksRandom ((hypergraphs k σ model).givenGirth k w) (noisyXor ∘ η) fun n => 1 / n ^ c := by
  have three := three_le_of_exponent one_le below
  obtain ⟨β, small⟩ := exists_smallExponent γ_pos
  obtain ⟨L, L_pos, C, bound⟩ := advantage_le_of_weak three small.pos overlap
  refine ⟨C, fun η rate hard => ⟨fun D efficient => ?_, fun w girth c D efficient => ?_⟩⟩
  · filter_upwards [bound, hard.weak rate one_le below small L_pos efficient] with n bound weak _
    exact bound _ _ weak
  · obtain ⟨δ, δ_small, short⟩ := girth.exists_exponent three
    obtain ⟨L, L_pos, bound⟩ := advantage_given_girth_le_of_weak model k three small.pos δ_small c
    filter_upwards [bound w short (girth.1.eventually_ge_atTop _), hard.weak rate one_le below small L_pos efficient]
      with n bound weak _
    exact bound _ _ weak

end SparseSearchToDecision
