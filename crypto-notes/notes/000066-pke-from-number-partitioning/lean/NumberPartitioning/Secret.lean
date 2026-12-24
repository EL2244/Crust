import NumberPartitioning.Definitions.Encryption
import NumberPartitioning.Background.Calls
import NumberPartitioning.Secret.UniformKeys
import NumberPartitioning.Secret.Coefficients
import NumberPartitioning.Secret.Hybrids
import NumberPartitioning.Background.Arithmetic
import NumberPartitioning.Background.Polynomial
import NumberPartitioning.Background.Quantum.FourierSampling

/-!
# Finding the secret (Lemma 5.1)

An adversary tells honest keys from uniform ones. By a hybrid argument it notices a single honest entry. Its behaviour then
has a large Fourier coefficient at a frequency `(h s, h)`, and one round of Fourier sampling finds `h s`.

The circuits take advice, so the prime, the place of the entry, the other copies and the number `h` are fixed by averaging.
-/

noncomputable section
namespace NumberPartitioning
open Complexity Cryptography Shared.Quantum Parameters

/-- Encrypting under `R` given keys takes `R poly(m)` gates. -/
theorem hasCirc_viewOf : ∃ c : ℕ, ∀ (P : Parameters) (q : Modulus P.m) (β : F2) (choices : P.Choices),
    HasCirc (fun keys : Fin P.R → P.Key q => P.viewOf β choices keys) (P.R * P.m ^ c) := by
  apply Exists.intro
  intro P q β choices
  have := q.lt.le
  have := P.p_le_two_pow
  have := P.R_pos
  have := P.two_le_m
  apply HasCirc.mono
  · simp only [viewOf, publicKey, write, ciphertext, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum]
    circuit [hasCirc_bin_val]
  · polynomial [P.w_le]

/-- **The hybrid argument.** A circuit that is given an honest key and one more pair notices whether the pair is another
entry for the same secret, or is uniform. -/
theorem noticing_one_entry : ∃ c : ℕ, ∀ (P : Parameters) (E : P.Scheme) (B : ℕ), P.InRange B → P.IsRounding E →
    BrokenAtSize E B → ∃ (q : Modulus P.m) (test : P.Key q × P.Pair q → Law F2), HasQuantumCirc test (B * P.m ^ c) ∧
      2 / (B : ℝ) ^ 4 < |P.meanChange fun key v => (test (key, v)).mass 1| := by
  obtain ⟨c, encrypting⟩ := hasCirc_viewOf
  apply Exists.intro
  rintro P E B range rounding ⟨D, size, breaks⟩
  have B_pos : (0 : ℝ) < B := Nat.cast_pos.2 range.pos
  obtain ⟨q, β, choices, all_keys⟩ := tells_keys_from_uniform range rounding breaks
  have copies : (Fintype.card (Fin P.R) : ℝ) * (1 / (4 * B ^ 2)) ≤ 1 / B / 4 := by
    rw [Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 range.R_le) (by positivity)).trans (le_of_eq (by field_simp))
  obtain ⟨r, others, one_key⟩ := exists_hybrid_of_independent (P.honestKey q) (unif _)
    (fun keys => (D (P.viewOf β choices keys)).mass 1) (copies.trans_lt all_keys)
  have entries : (Fintype.card P.Index : ℝ) * (2 / B ^ 4) ≤ 1 / (4 * B ^ 2) := by
    have : 4 * P.w * (2 * P.m) ≤ B * B :=
      Nat.mul_le_mul (by have := P.two_mul_w_le; have := range.two_mul_m_le; omega) range.two_mul_m_le
    have : (4 * P.w * (2 * P.m) : ℝ) ≤ B * B := by exact_mod_cast this
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right (by linarith : _ ≤ (B * B / 8 : ℝ)) (by positivity)).trans
      (le_of_eq (by field_simp; ring))
  rw [unif_fun P.Index] at one_key
  obtain ⟨j, T, rest, one_entry⟩ := exists_hybrid (unif (ZMod q)) P.entry (unif _)
    (fun key => (D (P.viewOf β choices (Function.update others r key))).mass 1) (entries.trans_lt one_key)
  refine ⟨q, fun v => D (P.viewOf β choices (Function.update others r (splice j T rest v.1 v.2))), ?_, one_entry⟩
  have wiring : IsProj fun v : P.Key q × P.Pair q => Function.update others r (splice j T rest v.1 v.2) := by
    unfold splice Finset.piecewise
    fun_prop
  apply (size.comp enoughGates ((encrypting P q β choices).comp_proj wiring)).mono
  have := range.pos
  have := P.two_le_m
  polynomial [range.R_le, P.w_le, len_zmod_le P.p_le_two_pow]

/-- The losses of the hybrid argument and of Fourier sampling leave a chance of `B ^ (-9)`. -/
theorem Parameters.InRange.enough_left {P : Parameters} {B : ℕ} (range : P.InRange B) :
    1 / (B : ℝ) ^ 9 ≤ (1 / (2 * P.k * B ^ 4)) ^ 2 / 16 - 1 / 2 ^ P.m := by
  have B_pos : (0 : ℝ) < B := Nat.cast_pos.2 range.pos
  have k_pos : (0 : ℝ) < P.k := Nat.cast_pos.2 P.k_pos
  have k_small : 128 * P.k ^ 2 ≤ B := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero P.k_pos.ne'
    have := P.m_large
    calc 128 * P.k ^ 2 ≤ P.m * (2 ^ j) ^ 2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (hj ▸ Nat.lt_two_pow_self) 2)
      _ ≤ P.m * P.m ^ j := by rw [← pow_mul, pow_mul']; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) j)
      _ ≤ B := by rw [← pow_succ', ← Nat.succ_eq_add_one, ← hj]; exact range.pow_le
  have negligible := range.negligible 1 9
  rw [Nat.cast_one, one_mul] at negligible
  have twice : 2 * (1 / (B : ℝ) ^ 9) ≤ (1 / (2 * P.k * B ^ 4)) ^ 2 / 16 := by
    have k_small : 128 * (P.k : ℝ) ^ 2 ≤ B := by exact_mod_cast k_small
    have bound := div_le_div_of_nonneg_left (div_pos two_pos (pow_pos B_pos 8)).le (by positivity) k_small
    refine le_trans (le_of_eq ?_) (bound.trans (le_of_eq ?_)) <;> ring
  linarith

/-- **Lemma 5.1.** A circuit of size `B poly(m)` outputs the secret from the public key of one copy, with probability at
least `B ^ (-9)`. -/
theorem finding_the_secret : ∃ c : ℕ, ∀ (P : Parameters) (E : P.Scheme) (B : ℕ),
    P.InRange B → P.IsRounding E → BrokenAtSize E B → ∃ (q : Modulus P.m) (A : P.Key q → Law (ZMod q)),
      HasQuantumCirc A (B * P.m ^ c) ∧ 1 / (B : ℝ) ^ 9 ≤ P.recoveryRate A := by
  obtain ⟨c₁, hybrid⟩ := noticing_one_entry
  obtain ⟨c₂, sampling⟩ := fourier_sampling
  apply Exists.intro
  intro P E B range rounding broken
  have B_pos : (0 : ℝ) < B := Nat.cast_pos.2 range.pos
  have k_pos : (0 : ℝ) < P.k := Nat.cast_pos.2 P.k_pos
  obtain ⟨q, test, size, change⟩ := hybrid P E B range rounding broken
  obtain ⟨h, unit, large⟩ := P.exists_large_coefficient (δ := 1 / (2 * P.k * B ^ 4))
    (lt_of_eq_of_lt (by field_simp; ring) change)
  obtain ⟨A, sizeA, samples⟩ := sampling (P.Key q) P.m q P.p (B * P.m ^ c₁ + len (P.Key q) + 1) test h
    P.m_large q.lt.le P.p_le (by omega) (by omega) (size.mono (by omega))
  refine ⟨q, fun key => (A key).map fun y => (h : ZMod q)⁻¹ * y, ?_, range.enough_left.trans ?_⟩
  · apply (sizeA.map enoughGates (hasCirc_mul q.lt.le (hasCirc_wiring (.const _)) (hasCirc_wiring .id))).mono
    have := range.pos
    have := P.two_le_m
    polynomial [P.w_le, len_zmod_le P.p_le_two_pow, len_zmod_le q.lt.le]
  · let G (k : P.Key q × ZMod q) : ℝ := ‖P.coefficient (fun v => (test (k.1, v)).mass 1) (h * k.2) h‖
    have square : (1 / (2 * P.k * B ^ 4)) ^ 2 ≤ (P.keyGen q).ex fun k => G k ^ 2 :=
      (pow_le_pow_left₀ (by positivity) large.le 2).trans (Law.ex_sq_le _ G)
    have found : ((P.keyGen q).ex fun k => G k ^ 2 / 16 - 1 / 2 ^ P.m) ≤
        P.recoveryRate fun key => (A key).map fun y => (h : ZMod q)⁻¹ * y :=
      Law.ex_mono _ fun k => (samples k.1 (h * k.2)).trans
        (Law.mass_le_pr (A k.1) (E := fun y => (h : ZMod q)⁻¹ * y = k.2) (inv_mul_cancel_left₀ unit _))
    rw [Law.ex_sub, Law.ex_div_const, Law.ex_const] at found
    linarith

end NumberPartitioning
