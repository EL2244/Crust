import NumberPartitioning.Background.Quantum.FourierTransform
import NumberPartitioning.Background.Quantum.NearbyFrequencies
import NumberPartitioning.Background.Polynomial

/-!
# Fourier sampling modulo `q`

This is the quantum part of Lemma 5.1. The paper puts `a` in uniform superposition and applies an approximate Fourier
transform modulo `q`. Since only the probabilities of the outcomes matter, we follow Shor instead: `a` runs through the
numbers below a large power of two, the transform is the exact one modulo that power, and the outcome is rounded. This loses
a constant factor.
-/

noncomputable section
namespace NumberPartitioning
open Matrix Complexity Cryptography Shared.Quantum
open ZMod (stdAddChar)
open scoped FourierTransform

/-- The amplitudes after a uniform superposition has been multiplied by `G` and transformed. -/
theorem fourierTransform_mulVec {t : ℕ} (G : ℕ → ℂ) (j : Str t) :
    (fourierTransform t *ᵥ fun x => G (num x) * uniformKet (Str t) x) j =
      (∑ n ∈ Finset.range (2 ^ t), 𝐞 (n * num j / (2 ^ t : ℕ)) * G n) / (2 ^ t : ℕ) := by
  have scale : (((√2)⁻¹ : ℝ) : ℂ) ^ t * (((√2)⁻¹ : ℝ) : ℂ) ^ t = (2 ^ t)⁻¹ := by rw [← mul_pow, invSqrtTwo_mul_self, inv_pow]
  rw [Finset.sum_range, ← (binEquiv t).symm.sum_comp, Finset.sum_div, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Nat.cast_pow, Nat.cast_ofNat, fourierTransform, of_apply, uniformKet_str]
  rw [show ((binEquiv t).symm x).val = num x from rfl, div_eq_mul_inv (_ : ℂ), ← scale]
  ring

/-- If `G (x, a)` is an amplitude, a circuit that reads `x` can output each frequency with a probability comparable to the
squared Fourier coefficient. -/
theorem sampling_from_an_amplitude : ∃ c : ℕ, ∀ (X : Type) [Bits X] [Faithful X] [Fintype X] [DecidableEq X] (m q s : ℕ)
    [NeZero q] (G : X × ZMod q → ℂ), 2 ≤ m → q ≤ 2 ^ m → len X < s → (∀ v, ‖G v‖ ≤ 1) → HasAmplitude G s →
    ∃ A : X → Law (ZMod q), HasQuantumCirc A (s * m ^ c) ∧
      ∀ x y, ‖(unif (ZMod q)).cex fun a => G (x, a) * stdAddChar (y * a)‖ ^ 2 / 4 - 1 / 2 ^ m ≤ (A x).mass y := by
  apply Exists.intro
  intro X _ _ _ _ m q s _ G hm hq input bounded amplitude
  have large : 8 * 2 ^ m * q ≤ 2 ^ (2 * m + 3) := (Nat.mul_le_mul_left _ hq).trans (le_of_eq (by ring))
  have twice : 2 * q ≤ 2 ^ (2 * m + 3) := (Nat.mul_le_mul_right q (by have := Nat.two_pow_pos m; omega)).trans large
  have fits : q ≤ 2 ^ (2 * m + 3) := (Nat.le_mul_of_pos_left q two_pos).trans twice
  -- Prepare a uniform superposition, multiply it by `G`, transform it, measure, and round.
  have reduce := (hasCirc_wiring (IsProj.id (α := X × Str (2 * m + 3))).fst).prodMk
    ((hasCirc_num_cast fits le_rfl).comp_proj IsProj.id.snd)
  have state := ((prepares_uniform_bits (2 * m + 3)).mul (amplitude.comp reduce)).mulVec (applies_fourierTransform _)
  obtain ⟨outcome, size, likely⟩ := state.measure
  have round := hasCirc_mul_add_div fits (hasNatCirc_num le_rfl) (.const fits) (.const fits) le_rfl
  refine ⟨_, (size.map enoughGates round).mono ?_, fun x y => ?_⟩
  · polynomial [input.le, len_zmod_le hq]
  obtain ⟨j, lt, rounds, shows⟩ := exists_nearby_frequency (fun a => bounded (x, a)) twice y
  have error : (6 * q / (2 ^ (2 * m + 3) : ℕ) : ℝ) ≤ 1 / 2 ^ m := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by linarith [Nat.zero_le (2 ^ m * q)] : 6 * q * 2 ^ m ≤ 1 * 2 ^ (2 * m + 3))
  have measured := likely x (bin _ j)
  rw [fourierTransform_mulVec fun n => G (x, n), num_bin lt] at measured
  refine ((sub_le_sub_left error _).trans (shows.trans measured)).trans (Law.mass_le_pr (outcome x) ?_)
  simp only [num_bin lt, rounds, ZMod.natCast_zmod_val]

/-- **Fourier sampling.** Let `g` be a quantum test that reads `x` and a pair `(a, b)`. Running it forwards and backwards
makes its acceptance probability an amplitude. So for each `h`, a circuit can output every `y` with a probability comparable
to the square of the Fourier coefficient at `(y, h)`. -/
theorem fourier_sampling : ∃ c : ℕ, ∀ (X : Type) [Bits X] [Faithful X] [Finite X] [Nonempty X] (m q p s : ℕ) [NeZero q]
    [NeZero p] (g : X × ZMod q × ZMod p → Law F2) (h : ZMod p), 1000 ≤ m → q ≤ 2 ^ m → p ≤ 8 * m → 1 ≤ s → len X ≤ s →
    HasQuantumCirc g s → ∃ A : X → Law (ZMod q), HasQuantumCirc A (s * m ^ c) ∧ ∀ x y,
      ‖(unif (ZMod q × ZMod p)).cex fun v =>
        (g (x, v)).mass 1 * (ZMod.stdAddChar (y * v.1) * ZMod.stdAddChar (-(h * v.2)))‖ ^ 2 / 16 - 1 / 2 ^ m ≤
          (A x).mass y := by
  obtain ⟨c, sampling⟩ := sampling_from_an_amplitude
  apply Exists.intro
  intro X _ _ _ _ m q p s _ _ g h hm hq small pos input test
  classical
  have := Fintype.ofFinite X
  have hp : p ≤ 2 ^ m := by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 6 := ⟨m - 6, by omega⟩
    have : n < 2 ^ n := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  have accepts := HasAmplitude.mass (test.comp enoughGates (g := fun v : (X × ZMod q) × ZMod p => (v.1.1, v.1.2, v.2))
    (hasCirc_wiring (by fun_prop))) 1
  have phase := (hasAmplitude_stdAddChar hp).comp (X := (X × ZMod q) × ZMod p)
    (hasCirc_neg hp (hasCirc_mul hp (hasCirc_wiring (.const h)) (hasCirc_wiring IsProj.id.snd)))
  have amplitude := ((accepts.mul phase).mean hp).mono (Nat.le_add_right _ (len X + 1))
  have bounded (v : X × ZMod q) : ‖(unif (ZMod p)).cex fun b => (g (v.1, v.2, b)).mass 1 * stdAddChar (-(h * b))‖ ≤ 1 :=
    (Law.norm_cex_le _ _).trans <| Law.ex_le_const _ fun b => by
      simpa [abs_of_nonneg (Law.mass_nonneg _ _)] using Law.mass_le_one (g (v.1, v.2, b)) 1
  obtain ⟨A, size, samples⟩ := sampling X m q _ _ (by omega) hq (Nat.lt_add_left _ (Nat.lt_add_one _)) bounded amplitude
  refine ⟨A, size.mono ?_, fun x y => (sub_le_sub_right ?_ _).trans (samples x y)⟩
  · polynomial [input, len_zmod_le hq, len_zmod_le hp]
  refine (div_le_div_of_nonneg_left (sq_nonneg _) four_pos (by norm_num)).trans (le_of_eq (congrArg (‖·‖ ^ 2 / 4) ?_))
  rw [unif_prod, Law.cex_bind]
  refine Law.cex_congr _ fun a => ?_
  rw [Law.cex_map, ← Law.cex_mul_const]
  exact Law.cex_congr _ fun b => by ring

end NumberPartitioning
