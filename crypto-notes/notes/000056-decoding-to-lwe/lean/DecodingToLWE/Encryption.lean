import DecodingToLWE.Encryption.Correctness
import DecodingToLWE.Encryption.Messages
import DecodingToLWE.Encryption.SmallDimension

/-! # Encryption below the square root (Theorem 12.4)

The secrets of the scheme have only `w` ones, so decryption adds up only 2 w errors, and a ratio of modulus to noise below √n is
enough (`Correctness`). The scheme is secure as soon as LWE with a regular secret and `l` error-free samples is hard
(`Pseudorandom`, `Messages`). That follows from decoding, by the main theorem, and also from LWE in dimension w / 2
(`SmallDimension`). -/

noncomputable section
namespace DecodingToLWE.SchemeParameters
open Complexity Cryptography Filter Real
variable {𝒜 : Attackers} (p : SchemeParameters)

/-- **Decryption fails with negligible probability.** -/
theorem correct : Polynomially fun n _ δ =>
    ∀ μ : _ → Str (p.l n), ((p.scheme n).gen.ex fun keys => (p.scheme n).error keys (μ keys)) ≤ δ := fun c => by
  obtain ⟨ε, -, sizes⟩ := p.sizes
  filter_upwards [sizes, Scheme.eventually_negligible 1 c] with n h negligible μ
  obtain ⟨-, -, hw, hl⟩ := h.le_dimension
  have even : 2 ∣ 2 ^ p.J n := dvd_pow_self 2 fun zero => absurd h.two_le_modulus (by rw [zero]; decide)
  have width : 0 < p.s n * √(p.w n) := mul_pos (two_pos.trans_le h.two_le_width) (sqrt_pos.2 (Nat.cast_pos.2 h.weight_pos))
  exact (Scheme.correct even h.weight_pos width (fun _ => exists_set_of_regular h.weight_pos hw) μ).trans
    (negligible _ _ (hl.trans (pow_one n).ge) h.room_for_noise)

/-- The problem on which the security of the scheme rests: LWE with its secrets and errors, and `l` error-free samples. -/
def problem (n : ℕ) := regularLWE (2 ^ p.J n) n n (p.s n * √(p.w n)) (p.w n) (p.l n)

/-- If that problem is hard, then the public key and the ciphertext are pseudorandom, and so they hide the message. -/
theorem secure (hard : Polynomially fun n => 𝒜.DecisionHard (p.problem n)) : SchemeIsSecure 𝒜 p := fun c => by
  obtain ⟨ε, -, sizes⟩ := p.sizes
  filter_upwards [sizes, hard ((c + 1) * 100)] with n h hard
  obtain ⟨two, hq, -, hl⟩ := h.le_dimension
  simp only [pow_mul n] at hard
  exact Scheme.chosen_plaintexts h.two_le_modulus (by positivity) (by poly) (by poly) (by poly) (by poly) (by poly) hard

/-- **The first proof.** The problem is a case of Theorem 6.4 (b). -/
theorem secure_of_powersOfTwo (lwe : LWEModuloPowersOfTwo 𝒜) : SchemeIsSecure 𝒜 p := p.secure fun c => by
  obtain ⟨ε, pos, sizes⟩ := p.sizes
  filter_upwards [sizes, lwe ε pos 1 c] with n h hard
  obtain ⟨-, hq, -, -⟩ := h.le_dimension
  have wide : 1 ≤ p.s n * √(p.w n) :=
    one_le_mul_of_one_le_of_one_le (one_le_two.trans h.two_le_width) (one_le_sqrt.2 (Nat.one_le_cast.2 h.weight_pos))
  exact (hard (p.J n) n _ (by simpa using h.modulus) (pow_one n).ge wide).2 _ _ h.weight (h.weight_le_modulus.trans hq)
    h.message_le

/-- **The second proof.** The problem is also hard if LWE in dimension w / 2 is. -/
theorem secure_of_small_dimension
    (lwe : Polynomially fun n => 𝒜.DecisionHard (gaussianLWE (2 ^ p.J n) (p.w n / 2) n (p.s n))) : SchemeIsSecure 𝒜 p := by
  refine p.secure fun c => ?_
  obtain ⟨ε, pos, sizes⟩ := p.sizes
  -- Against attackers of size `n ^ (c + 2)`, the reduction is a program of cost `n ^ a`.
  obtain ⟨a, cost⟩ : ∃ a, ∀ n : ℕ, (n ^ (c + 2)) ^ 2000 ≤ n ^ a := ⟨_, fun n => (pow_mul n _ _).ge⟩
  filter_upwards [sizes, lwe (a * 100 * 100), Scheme.eventually_heavy pos (a * 100 * 8), Scheme.eventually_negligible 2 (c + 2)]
    with n h hard heavy negligible
  obtain ⟨two, -, hw, hl⟩ := h.le_dimension
  have small := negligible (n * p.w n) ((p.s n / 2) ^ 2) (by poly)
    (pow_le_pow_left₀ (by linarith [h.two_le_log]) (by linarith [h.width]) 2)
  rw [Nat.cast_mul, mul_assoc] at small
  have halves : (1 / (n ^ (c + 2) : ℕ) + 1 / (n ^ (c + 2) : ℕ) : ℝ) ≤ 1 / (n ^ c : ℕ) := by
    simpa only [one_div, Nat.cast_ofNat, two_mul] using
      mul_inv_le_inv (F := 2) (L := n ^ (c + 2)) (L' := n ^ c) (by positivity) (by poly)
  have rows : n + p.l n ≤ n ^ (c + 2) := by poly
  have smaller : n ^ c ≤ n ^ (c + 2) := by poly
  simp only [pow_mul n] at hard heavy
  exact Attackers.Indist.mono (Scheme.regularLWE_of_small_dimension h rows (cost n) (heavy _ h.weight) hard) smaller
    ((add_le_add small le_rfl).trans halves)

end DecodingToLWE.SchemeParameters
