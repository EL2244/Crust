import QuantumMerkle.Security.Correctness
import QuantumMerkle.Security.Formats
import QuantumMerkle.Security.ProtocolMatrix
import QuantumMerkle.Security.Resampling

/-! # The bounds on the error and the advantage (Theorems 3.3 and 6.1) -/

namespace QuantumMerkle
variable {ℓ t : ℕ}

instance (S : Setup ℓ) : Nonempty S.Point := ⟨.key none fun _ => (0, 0)⟩

/-- **Theorem 6.1(c).** The execution can be sampled with the transcript first (Lemma 5.8), each frame has an adversary matrix
(Lemma 5.9), and Bob rarely aborts (5.2). So Lemma 6.3 applies, and it remains to choose `ρ`. -/
theorem Setup.secure_copies (S : Setup ℓ) (large : 12 ≤ ℓ) (pos : 0 < t) (T : ℕ) :
    (S.protocol.copies t).Secure T ((3200 * T / (t * (2 ^ ℓ) ^ 2) + 110 * (leaves ℓ : ℝ) ^ 2 / 2 ^ ℓ) ^ t) := by
  have k0 : (0 : ℝ) < leaves ℓ := Nat.cast_pos.2 (Nat.two_pow_pos _)
  have m0 : (0 : ℝ) < 2 ^ ℓ := by positivity
  have t0 : (0 : ℝ) < t := Nat.cast_pos.2 pos
  have rare := (S.runs.pr_mono fun _ => Or.inl).trans (S.pr_abort_le large)
  rw [S.runs_eq] at rare
  have bound (ρ : ℝ) (hρ : ρ ∈ Set.Ioc 0 1) := S.resampling.secure_copies (by positivity) (by positivity) hρ
    (Setup.Frame.exists_adversaryMatrix large) rare pos T
  generalize (leaves ℓ : ℝ) = k at k0 bound
  generalize (2 : ℝ) ^ ℓ = m at m0 bound
  have x0 : 0 ≤ T / (t * m ^ 2) := by positivity
  have y0 : 0 < k ^ 2 / m := by positivity
  simp only [mul_div_assoc _ (k ^ 2), mul_div_assoc (3200 : ℝ)] at bound ⊢
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 34 ^ 2 * (T / (t * m ^ 2)) + k ^ 2 / m := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by linarith
  rcases le_total 1 ρ with trivial | small
  · exact Protocol.secure_one.mono (one_le_pow₀ (by linarith))
  have exponent : (34 / m) ^ 2 * T / ρ ≤ t * 1 := by
    have : (34 / m) ^ 2 * T = t * (34 ^ 2 * (T / (t * m ^ 2))) := by field_simp
    rw [div_le_iff₀ ρ0, this, mul_one]
    exact mul_le_mul_of_nonneg_left (by linarith) t0.le
  have base : 0 ≤ 35 * (k ^ 2 / m) + ρ + 2 * (2 * (k ^ 2 / m)) := by linarith
  refine (bound ρ ⟨ρ0, small⟩).mono ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 exponent) (pow_nonneg base t)).trans ?_)
  rw [Real.exp_nat_mul, ← mul_pow]
  refine pow_le_pow_left₀ (mul_nonneg base (Real.exp_pos 1).le) ?_ t
  linarith [mul_le_mul_of_nonneg_left Real.exp_one_lt_d9.le base]

/-- **Theorem 6.1(b) and (c).** -/
theorem copies_bounds : CopiesBounds := fun ℓ large S t pos =>
  ⟨S.protocol.error_copies_le.trans ((mul_le_mul_of_nonneg_left (S.error_le large) t.cast_nonneg).trans_eq (by ring)),
    S.secure_copies large pos⟩

/-- **Theorem 3.3(b) and (c).** -/
theorem construction_bounds : ConstructionBounds := fun ℓ large S =>
  ⟨S.error_le large, fun T => (S.secure_copies large one_pos T).of_one_copy.mono (by rw [pow_one, Nat.cast_one, one_mul])⟩

end QuantumMerkle
