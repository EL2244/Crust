import OneHardCode.WorstCase.Decoder
import Shared.Probability.Concentration.Binomial
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Estimates

/-!
# The parameters of Theorem 1.2

The two halves of the proof meet at one constant `δ`, the fraction of the parities that a predictor may read or get wrong.
The decoder needs some small `δ`, and the distinguisher provides every `δ`.
-/

noncomputable section
namespace OneHardCode.WorstCase
open Complexity Cryptography Matrix Fintype Filter Real

variable {n : ℕ} {a c α γ δ η : ℝ}

/-- There is a predictor with `δ n` mistakes for the sum of two errors of rate `α`. Its size and the inverse of its probability of
success are at most `exp (8 δ n α)`. -/
def HasPredictor (n : ℕ) (α δ : ℝ) : Prop :=
  ∃ size p, Nonempty (Predictor (bernoulliBits (Fin n) (2 * α * (1 - α))) ⌊δ * n⌋₊ size p) ∧
    size ≤ exp (8 * δ * (n * α)) ∧ 2 / exp (8 * δ * (n * α)) ≤ p

/-- Chernoff's bound. -/
theorem pr_heavy {x : ℝ} (η0 : 0 ≤ η) (η1 : η ≤ 1) (far : 6 * (n * η) ≤ x) :
    ((bernoulliBits (Fin n) η).pr fun v => ¬hammingNorm v ≤ x) ≤ 2 ^ (-x) :=
  (Law.pr_mono _ fun _ => le_of_not_ge).trans
    ((subPoisson_hammingNorm (Fin n) η0 η1).six_times (by simpa using far) (le_trans (by positivity) far))

theorem mean_weight (n0 : 0 < n) : n * (n : ℝ) ^ (a - 1) = (n : ℝ) ^ a := by
  have : (0 : ℝ) < n := Nat.cast_pos.2 n0
  rw [rpow_sub this, rpow_one]; field_simp

/-! ## A very hard code, or a predictor -/

/-- Leaving out the heavy errors costs one bit of security. -/
theorem veryHardCode_of_bernoulli {r t : ℕ} {code : Law (Mat r n)} (η0 : 0 ≤ η) (η1 : η ≤ 1) (mean : n * η ≤ 2 * (n : ℝ) ^ a)
    (rows : c * n ≤ r) (t0 : 0 < t) (lower : c * (n : ℝ) ^ a + 1 ≤ t) (upper : t ≤ 12 * (n : ℝ) ^ a)
    (secret : syndromes code (bernoulliBits (Fin n) η) ≈[2 ^ t, 1 / 2 ^ t] code.prod (unif _)) : VeryHardCodeOfLength a c 12 n := by
  unfold VeryHardCodeOfLength
  generalize (n : ℝ) ^ a = w at *
  have two {x : ℝ} (h : x ≤ t) : (2 : ℝ) ^ x ≤ 2 ^ t := (rpow_le_rpow_of_exponent_le one_le_two h).trans_eq (rpow_natCast _ _)
  have heavy : ((bernoulliBits (Fin n) η).pr fun v => ¬hammingNorm v ≤ 12 * w) ≤ 1 / 2 ^ t := by
    rw [one_div, ← rpow_natCast, ← rpow_neg two_pos.le]
    exact (pr_heavy η0 η1 (by linarith)).trans (rpow_le_rpow_of_exponent_le one_le_two (by linarith))
  have possible : 0 < (bernoulliBits (Fin n) η).pr fun v => hammingNorm v ≤ 12 * w := by
    have : (1 : ℝ) / 2 ^ t < 1 := (div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two t0.ne')
    rw [Law.pr_not] at heavy
    linarith
  have halved : 1 / 2 ^ t + 1 / 2 ^ t ≤ (2 : ℝ) ^ (-(c * w)) := le_of_eq_of_le (b := (2 : ℝ) ^ (1 - t : ℝ))
    (by rw [rpow_sub two_pos, rpow_natCast, rpow_one]; ring) (rpow_le_rpow_of_exponent_le one_le_two (by linarith))
  exact ⟨_, code, (bernoulliBits (Fin n) η).cond fun v => hammingNorm v ≤ 12 * w, rows,
    fun e he => ((Law.mem_support_cond possible).1 he).2,
    ((Close.bind code fun H => ((close_cond _ _).mono heavy).symm.map _).indist.trans secret).mono
      (Nat.floor_le_of_le (by exact_mod_cast two (by linarith : c * w ≤ t))) halved⟩

/-- A distinguisher with `t` bits of advantage gives a predictor. The constant `μ` is the number of positions in a block for
each of its rows. -/
theorem hasPredictor_of_distinguisher {ν t μ : ℕ} {f : (Fin ν → Fin t → Str n) × (Fin ν → Str t) → ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1)
    (decay : (1 - δ / 8) ^ μ ≤ 1 / 2 ^ 5) (large : 16 ≤ n) (long : 2 ≤ δ * n) (hn : n ≤ 2 ^ t) (ν0 : 0 < ν) (m0 : 0 < μ * t)
    (reads : ν * (μ * t) ≤ ⌊δ * n⌋₊) (budget : (2 * μ + 50) * t ≤ 8 * δ * (n * α)) (circuit : IsBias f (2 ^ t))
    (wins : ∀ G, 1 / 2 ^ t < preference f (bernoulliBits (Fin n) (2 * α * (1 - α))) G) : HasPredictor n α δ := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero ν := ⟨ν0.ne'⟩
  have t0 : 0 < t := Nat.pos_of_mul_pos_left m0
  have few : ν * (μ * t) ≤ 2 ^ t := (reads.trans (Nat.floor_le_of_le (mul_le_of_le_one_left n.cast_nonneg δ1))).trans hn
  have r0 : 0 ≤ 1 - δ / 8 := by linarith
  have cheap {k : ℕ} (h : k ≤ (2 * μ + 50) * t) : (2 : ℝ) ^ k ≤ exp (8 * δ * (n * α)) := by
    refine (pow_le_pow_left₀ two_pos.le exp_one_gt_two.le k).trans ?_
    rw [← exp_nat_mul, exp_le_exp, mul_one]
    exact le_trans (by exact_mod_cast h) budget
  refine ⟨_, _, exists_predictor f r0 (by linarith) (large.trans hn) hn ((Nat.le_mul_of_pos_right ν m0).trans few)
    ((Nat.le_mul_of_pos_left _ ν0).trans few) ?_ reads ?_ circuit wins, ?_, ?_⟩
  · rw [pow_mul, pow_right_comm 2, ← _root_.one_div_pow]
    exact pow_le_pow_left₀ (pow_nonneg r0 _) decay t
  · linarith only [mul_nonneg n.cast_nonneg (sq_nonneg δ), Nat.lt_floor_add_one (δ * n), long]
  · push_cast
    rw [← pow_mul]
    exact cheap (by linarith only [Nat.zero_le (μ * t)])
  · rw [div_le_div_iff₀ (exp_pos _) (by positivity), one_mul]
    refine le_of_eq_of_le ?_ (cheap (k := 2 * (μ * t) + t * 7 + 1) (by linarith only [t0]))
    rw [pow_succ' 2, pow_add 2 (2 * (μ * t)), pow_mul 2 2, pow_mul 2 t]
    norm_num

/-- **The first half.** At every large length there is a very hard code, or else a predictor with as few mistakes as we like. -/
theorem code_or_predictor (a0 : 0 < a) (a1 : a < 1) (δ0 : 0 < δ) (δ1 : δ ≤ 1) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, VeryHardCodeOfLength a c 12 n ∨ HasPredictor n ((n : ℝ) ^ (a - 1)) δ := by
  obtain ⟨μ, decay⟩ := exists_pow_lt_of_lt_one (x := (1 / 2 ^ 5 : ℝ)) (y := 1 - δ / 8) (by norm_num) (by linarith)
  have μ0 : 0 < μ := Nat.pos_of_ne_zero fun e => by norm_num [e] at decay
  obtain ⟨τ, τ0, hτ⟩ : ∃ τ : ℝ, 0 < τ ∧ (2 * μ + 50) * τ = δ := ⟨δ / (2 * μ + 50), by positivity, by field_simp⟩
  have large : ∀ᶠ n : ℕ in atTop,
    16 ≤ n ∧ (n : ℝ) ^ a ≤ n / 8 ∧ 2 ≤ δ * n ∧ 2 ≤ τ * (n : ℝ) ^ a ∧ n ≤ (2 : ℝ) ^ (τ * (n : ℝ) ^ a) := by growth
  refine ⟨τ / 2, by positivity, large.mono fun n ⟨big, sparse, long, secure, short⟩ => ?_⟩
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have weight := mean_weight (a := a) (n := n) (by omega)
  have α0 : 0 < (n : ℝ) ^ (a - 1) := by positivity
  generalize (n : ℝ) ^ (a - 1) = α at *
  have α1 : α ≤ 1 / 8 := le_of_mul_le_mul_left (by linarith only [weight, sparse]) n0
  -- There are `t` bits of security, and as many blocks of `t` rows as the predictor can read.
  obtain ⟨t, lower, upper⟩ : ∃ t : ℕ, τ * (n : ℝ) ^ a ≤ t ∧ t ≤ 2 * (τ * (n : ℝ) ^ a) :=
    ⟨_, Nat.le_ceil _, by linarith only [secure, Nat.ceil_lt_add_one (two_pos.le.trans secure)]⟩
  have t0 : 0 < t := (Nat.cast_pos (α := ℝ)).1 (by linarith only [secure, lower])
  have budget : (2 * μ + 50) * t ≤ 2 * δ * (n : ℝ) ^ a :=
    (mul_le_mul_of_nonneg_left upper (by positivity)).trans_eq (by rw [← hτ]; ring)
  obtain ⟨ν, reads, rows⟩ : ∃ ν, ν * (μ * t) ≤ ⌊δ * n⌋₊ ∧ τ / 2 * n ≤ (ν * t : ℕ) := by
    refine ⟨_, Nat.div_mul_le_self _ _, le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 μ0)⟩
    have := (Nat.cast_lt (α := ℝ)).2 (Nat.lt_mul_div_succ ⌊δ * n⌋₊ (Nat.mul_pos μ0 t0))
    push_cast at this ⊢
    linarith [Nat.lt_floor_add_one (δ * n), mul_le_mul_of_nonneg_left sparse δ0.le, congrArg (· * (n : ℝ)) hτ, mul_pos τ0 n0]
  have w0 : 0 < (n : ℝ) ^ a := by positivity
  refine (hard_code_or_distinguisher (bernoulliBits (Fin n) (2 * α * (1 - α))) ν t (2 ^ t) (1 / 2 ^ t)).imp ?_ ?_
  · rintro ⟨code, secret⟩
    exact veryHardCode_of_bernoulli (mul_nonneg (by positivity) (by linarith only [α1]))
      (by linarith only [α1, mul_self_nonneg α]) (by linarith only [weight, mul_nonneg n0.le (mul_self_nonneg α)]) rows t0
      (by linarith only [secure, lower])
      (by linarith only [budget, w0, mul_le_of_le_one_left w0.le δ1, (by positivity : (0 : ℝ) ≤ μ * t)]) secret
  · rintro ⟨f, circuit, wins⟩
    have hn : n ≤ 2 ^ t := by
      exact_mod_cast short.trans ((rpow_le_rpow_of_exponent_le one_le_two lower).trans_eq (rpow_natCast _ _))
    exact hasPredictor_of_distinguisher δ0 δ1 decay.le big long hn
      (Nat.pos_of_mul_pos_right (Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) rows))) (Nat.mul_pos μ0 t0) reads
      (by rw [weight]; linarith only [budget, mul_pos δ0 w0]) circuit
      fun G => lt_of_le_of_lt (le_mul_of_one_le_left (by positivity) one_le_two) (wins G)

/-! ## A predictor gives a decoder -/

/-- The decoder at one length. It uses `J` blocks, and erases positions at the rate `σ`. -/
theorem HasPredictor.decoder {J q : ℕ} {σ : ℝ} (h : HasPredictor n α δ) (J0 : 0 < J) (q0 : 0 < q) (α0 : 0 ≤ α) (δ0 : 0 < δ)
    (δ1 : δ ≤ 1) (σ0 : 0 < σ) (σ1 : σ ≤ 1) (avoid : CannotAvoid q (position α σ) Prod.fst symbol) (large : 16 + J ≤ n)
    (sparse : (128 * q + 12) * α ≤ δ) (short : n ≤ exp (8 * δ * (n * α))) (cheap : δ * (32 * (2 * (4 * q * J + 16) : ℕ)) ≤ c) :
    ∃ decoder : Mat n n × Str n → Str n, HasCirc decoder ⌊(2 : ℝ) ^ (c * (n * α))⌋₊ ∧
      ∀ H, IndependentColumns H (n / J + 1 + J * (⌊2 * (n * σ)⌋₊ + 1 + 5 * ⌊δ * n⌋₊)) →
        ((bernoulliBits (Fin n) α).pr fun b => decoder (H, H *ᵥ b) ≠ b) ≤ (2 * J + 1) / exp (8 * δ * (n * α)) := by
  obtain ⟨size, p, ⟨predictor⟩, fits, succeeds⟩ := h
  have : NeZero J := ⟨J0.ne'⟩
  have qα : 0 ≤ q * α := by positivity
  have α1 : α ≤ 1 / 12 := by linarith only [sparse, qα, δ1]
  obtain ⟨Z, lower, upper⟩ : ∃ Z : ℕ, exp (8 * δ * (n * α)) ≤ Z ∧ Z ≤ exp (8 * δ * (n * α)) ^ 2 := by
    have two : 2 ≤ exp (8 * δ * (n * α)) := le_trans (by exact_mod_cast (by omega : 2 ≤ n)) short
    exact ⟨_, Nat.le_ceil _, by
      linarith only [two, Nat.ceil_lt_add_one (two_pos.le.trans two), mul_le_mul_of_nonneg_left two (two_pos.le.trans two)]⟩
  have inverse : (1 / Z : ℝ) ≤ 1 / exp (8 * δ * (n * α)) := one_div_le_one_div_of_le (exp_pos _) lower
  have power (k : ℕ) {x : ℝ} (h : 32 * k * δ * (n * α) ≤ x) : (Z : ℝ) ^ k ≤ 2 ^ x := by
    refine (pow_le_pow_left₀ Z.cast_nonneg upper k).trans ?_
    rw [← pow_mul, ← exp_nat_mul, rpow_def_of_pos two_pos, exp_le_exp]
    have half : 1 / 2 ≤ log 2 := by linarith only [log_two_gt_d9]
    push_cast
    linarith only [h, mul_le_mul_of_nonneg_right half (le_trans (by positivity) h)]
  have tail (η) (η0 : 0 ≤ η) (le : η ≤ 2 * α) :
      ((bernoulliBits (Fin n) η).pr fun v => ¬hammingNorm v ≤ ⌊δ * n⌋₊) ≤ ((1 / Z : ℝ) ^ 4) ^ q := by
    have far : 6 * η ≤ δ := by linarith only [le, sparse, qα]
    have rare : 128 * q * α ≤ 1 := by linarith only [sparse, α0, δ1]
    simp only [Nat.le_floor_iff (by positivity : 0 ≤ δ * n)]
    refine (pr_heavy η0 (by linarith only [le, α1]) (by linarith only [mul_le_mul_of_nonneg_left far n.cast_nonneg])).trans ?_
    rw [rpow_neg two_pos.le, ← pow_mul, one_div, inv_pow]
    exact inv_anti₀ (pow_pos ((exp_pos _).trans_le lower) _)
      (power _ (by push_cast; linarith only [mul_le_mul_of_nonneg_left rare (by positivity : 0 ≤ δ * n)]))
  have clean : (1 / Z : ℝ) ≤ (1 - 2 * α) ^ (⌊δ * n⌋₊ + ⌊δ * n⌋₊) := by
    refine inverse.trans (le_trans ?_ (exp_neg_two_mul_le_one_sub_pow (by positivity) (by linarith only [α1]) _))
    rw [one_div, ← Real.exp_neg, exp_le_exp, Nat.cast_add]
    linarith only [mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ δ * n)) α0]
  have hn : n ≤ Z := Nat.cast_le.1 (short.trans lower)
  obtain ⟨decoder, circuit, decodes⟩ := predictor.decoder (J := J) (a := ⌊2 * (n * σ)⌋₊ + 1) (by omega) hn (by omega)
    (Nat.cast_le.1 (fits.trans lower)) ((mul_le_mul_of_nonneg_left inverse two_pos.le).trans (by rwa [mul_one_div]))
    α0 (by linarith only [α1]) σ0.le σ1 avoid q0 (by push_cast; exact Nat.lt_floor_add_one _) clean tail
  refine ⟨decoder, circuit.mono (Nat.le_floor ?_), fun H independent => (decodes H independent).trans ?_⟩
  · rw [Nat.cast_pow]
    exact power _ (by linarith only [mul_le_mul_of_nonneg_right cheap (by positivity : 0 ≤ n * α)])
  · exact (mul_le_mul_of_nonneg_left inverse (by positivity)).trans_eq (mul_one_div _ _)

/-- **The second half.** If `δ` is small enough, a predictor gives a decoder for every code of distance `γ n`. -/
theorem decoder_of_predictor (a0 : 0 < a) (a1 : a < 1) (γ0 : 0 < γ) (c0 : 0 < c) (C : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, HasPredictor n ((n : ℝ) ^ (a - 1)) δ →
      ¬WorstCaseCodeIsHard n (γ * n) ((n : ℝ) ^ (a - 1)) ⌊(2 : ℝ) ^ (c * (n : ℝ) ^ a)⌋₊ ((n : ℝ) ^ (-C)) := by
  -- The distance fixes the blocks and the erasures, these fix the power `q`, and `δ` comes last.
  obtain ⟨J, J0, hJ⟩ := (show ∀ᶠ J : ℕ in atTop, 0 < J ∧ 4 ≤ γ * J by growth).exists
  obtain ⟨σ, σ0, half, rare⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 2 ∧ σ ≤ γ / (16 * J) :=
    ⟨min _ _, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨q, q0, α₀, α₀0, avoid⟩ := one_position σ0 half
  obtain ⟨δ, δ0, less, cheap⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ σ ∧ δ ≤ c / (32 * (2 * (4 * q * J + 16) : ℕ)) :=
    ⟨min _ _, by positivity, min_le_left _ _, min_le_right _ _⟩
  rw [le_div_iff₀ (by positivity)] at rare cheap
  have σ1 : σ ≤ 1 := by linarith only [half]
  have rate : a - 1 < 0 := by linarith only [a1]
  have large : ∀ᶠ n : ℕ in atTop, 16 + J ≤ n ∧ 4 * (J + 1) ≤ γ * n ∧ (n : ℝ) ^ (a - 1) ≤ α₀ ∧
    (128 * q + 12) * (n : ℝ) ^ (a - 1) ≤ δ ∧ n ≤ exp (8 * δ * (n : ℝ) ^ a) ∧
    (2 * J + 1) * (n : ℝ) ^ C ≤ exp (8 * δ * (n : ℝ) ^ a) := by growth
  refine ⟨δ, δ0, less.trans σ1, large.mono fun n ⟨big, long, small, sparse, short, likely⟩ predictor hard => ?_⟩
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have α0 : 0 ≤ (n : ℝ) ^ (a - 1) := by positivity
  rw [← mean_weight (a := a) (by omega)] at short likely hard
  obtain ⟨decoder, circuit, decodes⟩ :=
    predictor.decoder J0 q0 α0 δ0 (less.trans σ1) σ0 σ1 (avoid _ α0 small) big sparse short cheap
  obtain ⟨H, distance, fails⟩ := hard decoder circuit
  refine fails.not_ge ((decodes H (.of_distance distance ?_)).trans ?_)
  · have blocks : (J * (n / J : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n J
    push_cast
    linarith only [long, mul_pos γ0 n0, mul_le_mul_of_nonneg_left blocks γ0.le, mul_le_mul_of_nonneg_right hJ (n / J).cast_nonneg,
      mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ δ * n)) J.cast_nonneg,
      mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ 2 * (n * σ))) J.cast_nonneg,
      mul_le_mul_of_nonneg_right rare n0.le, mul_le_mul_of_nonneg_right less (by positivity : (0 : ℝ) ≤ J * n)]
  · rwa [rpow_neg n0.le, ← one_div, div_le_div_iff₀ (exp_pos _) (by positivity), one_mul]

end OneHardCode.WorstCase
