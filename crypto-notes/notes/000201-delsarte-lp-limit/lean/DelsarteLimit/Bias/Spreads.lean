import DelsarteLimit.Statements
import DelsarteLimit.Bias.Dilation
import DelsarteLimit.Excess.Uniformity
import Shared.Probability.Fourier.CharacterSums

/-! # A bias at one frequency gives a bias at every frequency (Lemma 12.1)

A bias between `S` and `T` makes the Fourier transform of `T` large on many differences of `S`. It is then large on much
of a translate of any dilate of `S`, and dilating `S` changes the frequency. -/

noncomputable section

open Finset Filter ComplexConjugate

namespace DelsarteLimit

variable {p N : ℕ} [NeZero p] {S T : Finset (Fin N → ZMod p)} {m : ZMod p}

/-- The definition of a bias, with the paper's `e_p` written as `ZMod.stdAddChar`. -/
theorem biasAtLeast_iff {b : ℝ} : BiasAtLeast m S T b ↔
    ∃ f g : (Fin N → ZMod p) → ℂ, (∀ x, ‖f x‖ ≤ 1) ∧ (∀ y, ‖g y‖ ≤ 1) ∧
      b ≤ ‖∑ x ∈ S, ∑ y ∈ T, f x * g y * ZMod.stdAddChar (m * (x ⬝ᵥ y))‖ / (#S * #T) := by
  simp only [BiasAtLeast, ZMod.stdAddChar_eq_exp_val]

/-- The paper's `φ`: the absolute value of the Fourier transform of `T`. -/
def spectrum (m : ZMod p) (T : Finset (Fin N → ZMod p)) (x : Fin N → ZMod p) : ℝ :=
  ‖∑ y ∈ T, ZMod.stdAddChar (m * (x ⬝ᵥ y))‖ / #T

/-- The best phase on `S` cancels the phase of the sum over `T`. -/
theorem exists_phase {α : Type*} (S : Finset α) (z : α → ℂ) :
    ∃ f : α → ℂ, (∀ x, ‖f x‖ ≤ 1) ∧ ‖∑ x ∈ S, f x * z x‖ = ∑ x ∈ S, ‖z x‖ := by
  choose f unit cancels using fun x => Complex.exists_norm_eq_mul_self (z x)
  refine ⟨f, fun x => (unit x).le, ?_⟩
  simp only [← cancels, ← Complex.ofReal_sum]
  exact Complex.norm_of_nonneg (by positivity)

/-- A bias makes `φ` often large on the differences of `S`. The Cauchy–Schwarz inequality removes the phases. -/
theorem coherent_of_le {Q : ℝ} {f g : (Fin N → ZMod p) → ℂ} (hT : T.Nonempty) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hg : ∀ y, ‖g y‖ ≤ 1) (h : #S * #T ≤ Q * ‖∑ x ∈ S, ∑ y ∈ T, f x * g y * ZMod.stdAddChar (m * (x ⬝ᵥ y))‖) :
    Coherent (spectrum m T) Q S := by
  have pos : (0 : ℝ) < #T := by exact_mod_cast hT.card_pos
  -- The phase `g` goes when we take the absolute value of the sum over `S`.
  let z (y : Fin N → ZMod p) := ∑ x ∈ S, f x * ZMod.stdAddChar (m * (x ⬝ᵥ y))
  have triangle : ‖∑ x ∈ S, ∑ y ∈ T, f x * g y * ZMod.stdAddChar (m * (x ⬝ᵥ y))‖ ≤ ∑ y ∈ T, ‖z y‖ := by
    rw [sum_comm]
    refine norm_sum_le_of_le _ fun y _ => ?_
    simp only [mul_right_comm _ (g y), ← sum_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hg y)
  -- The phase `f` goes when we expand its square, and sum over `T` first.
  have expand : ((∑ y ∈ T, ‖z y‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ S, ∑ b ∈ S, f a * conj (f b) * ∑ y ∈ T, ZMod.stdAddChar (m * ((a - b) ⬝ᵥ y)) := by
    simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, z, map_sum, sum_mul_sum]
    refine sum_comm.trans (sum_congr rfl fun a _ => sum_comm.trans (sum_congr rfl fun b _ => ?_))
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [sub_dotProduct, mul_sub, AddChar.map_sub_eq_mul_conj, map_mul (starRingEnd ℂ)]
    ring
  have squares : ∑ y ∈ T, ‖z y‖ ^ 2 ≤ #T * ∑ a ∈ S, ∑ b ∈ S, spectrum m T (a - b) := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real, expand, mul_sum]
    refine norm_sum_le_of_le _ fun a _ => ?_
    rw [mul_sum]
    refine norm_sum_le_of_le _ fun b _ => ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, spectrum, mul_div_cancel₀ _ pos.ne']
    exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (hf a) (norm_nonneg _) (hf b))
  have cauchy_schwarz := ((pow_le_pow_left₀ (norm_nonneg _) triangle 2).trans sq_sum_le_card_mul_sum_sq).trans
    (mul_le_mul_of_nonneg_left squares pos.le)
  refine le_of_mul_le_mul_left ?_ (pow_pos pos 2)
  linarith [pow_le_pow_left₀ (by positivity) h 2, mul_le_mul_of_nonneg_left cauchy_schwarz (sq_nonneg Q)]

theorem isSpectrum_spectrum (hT : T.Nonempty) (m : ZMod p) : IsSpectrum (spectrum m T) := by
  have pos : (0 : ℝ) < #T := by exact_mod_cast hT.card_pos
  refine ⟨fun x => div_nonneg (norm_nonneg _) pos.le,
    fun x => (div_le_one pos).2 ((norm_sum_le _ _).trans (by simp [AddChar.norm_apply])), fun Q S large => ?_⟩
  obtain ⟨f, hf, e⟩ := exists_phase S fun x => ∑ y ∈ T, ZMod.stdAddChar (m * (x ⬝ᵥ y))
  refine coherent_of_le (g := fun _ => 1) hT hf (by simp) ?_
  simp only [mul_one, ← mul_sum]
  rw [e, mul_sum, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun x hx => (one_le_div pos).1 (by rw [mul_div_assoc]; exact large x hx)

/-- Dilating `S` by `k` multiplies the frequency by `k`, and translating it only changes the phase on `T`. -/
theorem LargeOnDilate.biasAtLeast {k : ℕ} {K : ℝ} (h : LargeOnDilate (spectrum m T) k K S) (hS : S.Nonempty)
    (hK : 0 < K) : BiasAtLeast (m * k : ZMod p) S T K⁻¹ := by
  have pos : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  obtain ⟨v, hv⟩ := h
  obtain ⟨f, hf, e⟩ := exists_phase S fun x => ∑ y ∈ T, ZMod.stdAddChar (m * ((k • x - v) ⬝ᵥ y))
  refine biasAtLeast_iff.2 ⟨f, fun y => ZMod.stdAddChar (-(m * (v ⬝ᵥ y))), hf, fun y => (AddChar.norm_apply _ _).le, ?_⟩
  have shift (x y : Fin N → ZMod p) : -(m * (v ⬝ᵥ y)) + m * k * (x ⬝ᵥ y) = m * ((k • x - v) ⬝ᵥ y) := by
    rw [sub_dotProduct, smul_dotProduct, nsmul_eq_mul]
    ring
  simp only [mul_assoc (f _), ← AddChar.map_add_eq_mul, shift, ← mul_sum]
  rw [e, mul_comm (#S : ℝ), ← div_div, le_div_iff₀ pos, inv_mul_le_iff₀ hK, sum_div]
  exact hv

/-- Lemma 12.1 with its parameters explicit. -/
theorem BiasAtLeast.spread [Fact p.Prime] {Q : ℝ} {H n : ℕ} (h : BiasAtLeast m S T Q⁻¹) (hm : m ≠ 0)
    (hQ : 4 * (p * N + 1) ≤ Q) (hH : Q ^ 3 ^ (n + 1) ≤ H) (room : p ^ N < H ^ n) :
    BiasAtLeast 1 S T ((H : ℝ) ^ (25 * p + 32))⁻¹ := by
  have four : 4 ≤ Q := by linarith [(by positivity : (0 : ℝ) ≤ p * N)]
  have Q_pos : 0 < Q := by linarith
  have one_le : (1 : ℝ) ≤ H := (one_le_pow₀ (by linarith)).trans hH
  obtain ⟨f, g, hf, hg, large⟩ := biasAtLeast_iff.1 h
  have bias_pos := (inv_pos.2 Q_pos).trans_le large
  have hS : S.Nonempty := nonempty_iff_ne_empty.2 fun e => by simp [e] at bias_pos
  have hT : T.Nonempty := nonempty_iff_ne_empty.2 fun e => by simp [e] at bias_pos
  rw [le_div_iff₀ (by exact_mod_cast Nat.mul_pos hS.card_pos hT.card_pos), inv_mul_le_iff₀ Q_pos] at large
  have card : Fintype.card (Fin N → ZMod p) = p ^ N := by simp
  have hL : Fintype.card (Fin N → ZMod p) < 2 ^ (p * N + 1) := by
    have := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := p)).le N
    rw [card]
    exact lt_of_le_of_lt (by rwa [pow_mul]) (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self (p * N)))
  -- Dilate `S` by the inverse of `m`, which is less than `p`.
  have hφ := isSpectrum_spectrum hT m
  have dilate : LargeOnDilate (spectrum m T) m⁻¹.val (H ^ (25 * p + 32)) S :=
    ((coherent_of_le hT hf hg large).largeOnDilate hφ hS hL (by exact_mod_cast hQ) four hH (card ▸ room)).mono hφ
      (pow_le_pow_right₀ one_le (by have := m⁻¹.val_lt; omega))
  have lowest := dilate.biasAtLeast hS (pow_pos (by linarith) _)
  rwa [ZMod.natCast_zmod_val, mul_inv_cancel₀ hm] at lowest

omit [NeZero p] in
theorem BiasAtLeast.mono {a b : ℝ} (h : BiasAtLeast m S T b) (le : a ≤ b) : BiasAtLeast m S T a :=
  let ⟨f, g, hf, hg, h⟩ := h
  ⟨f, g, hf, hg, le.trans h⟩

open Real in
/-- **Lemma 12.1.** Take `Q = e^(ζ N)` and `H = ⌈e^(η N)⌉`. -/
theorem bias_spreads : BiasSpreads := by
  intro p hp γ hγ
  have := Fact.mk hp
  have p_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  -- First `η`, so that we can afford the loss; then the number `n` of rounds; and last `ζ`.
  obtain ⟨η, hη, rfl⟩ : ∃ η > (0 : ℝ), γ = (25 * p + 32) * (2 * η) :=
    ⟨γ / (25 * p + 32) / 2, by positivity, by field_simp⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (p / η)
  rw [div_lt_iff₀ hη] at hn
  obtain ⟨ζ, hζ, e⟩ : ∃ ζ > (0 : ℝ), η = 3 ^ (n + 1) * ζ := ⟨η / 3 ^ (n + 1), by positivity, by field_simp⟩
  refine ⟨ζ, hζ, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_poly_le_exp (4 * (p + 1)) 1 hζ, eventually_poly_le_exp 2 0 hη]
    with N N_pos linear two S T m hm h
  have hQ : 4 * (p * N + 1) ≤ exp (ζ * N) := by linarith [N.cast_nonneg (α := ℝ)]
  have power : exp (ζ * N) ^ 3 ^ (n + 1) = exp (η * N) := by rw [← exp_nat_mul, e]; push_cast; rw [mul_assoc]
  have pos := exp_pos (η * N)
  obtain ⟨H, lower, upper⟩ : ∃ H : ℕ, exp (η * N) ≤ H ∧ H ≤ exp (η * N) * exp (η * N) :=
    ⟨_, Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one pos.le, mul_le_mul_of_nonneg_left two pos.le]⟩
  have room : (p : ℝ) ^ N < H ^ n :=
    calc _ < exp (n * η) ^ N := pow_lt_pow_left₀ (by linarith [add_one_le_exp (n * η)]) p_pos.le (by omega)
      _ = exp (η * N) ^ n := by rw [← exp_nat_mul, ← exp_nat_mul]; congr 1; ring
      _ ≤ _ := pow_le_pow_left₀ pos.le lower n
  have loss : (H : ℝ) ^ (25 * p + 32) ≤ exp ((25 * p + 32) * (2 * η) * N) :=
    (pow_le_pow_left₀ H.cast_nonneg upper _).trans_eq (by rw [← exp_add, ← exp_nat_mul]; push_cast; congr 1; ring)
  rw [neg_mul, exp_neg] at h ⊢
  exact (h.spread hm hQ (power.trans_le lower) (by exact_mod_cast room)).mono
    (inv_anti₀ (pow_pos (pos.trans_le lower) _) loss)

end DelsarteLimit
