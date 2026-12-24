import BlockCiphers.SchemeSecurity.HintProblem.BlocksFromDealer
import CircuitMinimization.Sums.LocalSums.Iteration
import CircuitMinimization.Sums.LocalSums.Schedule

/-! # Summing many bits by reading few words

A decoder that reads every word can add up the bits (ReadAll). Shares reduce a sum of q bits to a few sums of about q^(1 - 1/m) bits
(Shares), and a stage turns a local sum for these into one for the q bits (Stage). After O(Δ₀²) stages so few bits are left that the decoder
can read them all (Iteration).

The paper carries the two-outcome ciphertexts through every stage. Here the stages know only tables whose words depend on one bit each, and
the ciphertexts come in once, afterwards. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace CircuitMinimization.Sums
open Pke Finset
open Pke.Kdm (Str)

/-- **Local sums.** With keys of at most 2^Δ₀ bits and a generator of size 2^Δ₁, a sum of 2^ρ bits can be made a hidden bit at a cost of
2^O(ρ), with a decoder that reads only 2^O(Δ₁ Δ₀²) words. -/
theorem local_sum : ∃ c, ∀ (C : Cipher) {E Δ₀ Δ₁ ρ : ℕ}, Kdm.Gen' C.lam C.S C.ε E → C.lam ≤ 2 ^ Δ₀ → Δ₀ ≤ Δ₁ → C.t ≤ 2 ^ Δ₁ →
    E ≤ 2 ^ Δ₁ → Δ₁ * Δ₀ ^ 2 ≤ ρ → ρ ≤ C.lam → ∀ (D : Type) [Fintype D] [Nonempty D], Fintype.card D ≤ 2 ^ ρ →
    Nonempty (LocalSum C D (2 ^ (c * ρ)) (2 ^ (c * (Δ₁ * Δ₀ ^ 2))) (c * ρ) (2 ^ (c * ρ))) := by
  obtain ⟨b, block⟩ := Kdm.blockStatement'
  obtain ⟨c, stages⟩ := stages
  refine ⟨45 + (5 * b + 45) * c, fun C E Δ₀ Δ₁ ρ generator hlam hΔ ht hE hN hρ D _ _ few => ?_⟩
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have long := C.long_keys
  have five : 4 < Δ₀ := (Nat.pow_lt_pow_iff_right one_lt_two).1 (by omega)
  -- The polynomials of the shares have m variables, and there are m Δ₀ stages.
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.clog 2 (3 * C.lam) := ⟨_, rfl⟩
  have m_le : m ≤ 2 * Δ₀ := by rw [hm, two_mul]; exact Nat.clog_le_of_le_pow (mul_le_pow_add (by omega) hlam)
  have four : 3 < m :=
    (Nat.pow_lt_pow_iff_right one_lt_two).1 (lt_of_lt_of_le (by omega) (hm ▸ Nat.le_pow_clog one_lt_two (3 * C.lam)))
  have growth : Δ₁ * (m * Δ₀) ≤ 2 * (Δ₁ * Δ₀ ^ 2) :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ m_le)).trans (le_of_eq (by ring))
  have Δ_le : Δ₁ * 5 ^ 2 ≤ Δ₁ * Δ₀ ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left five 2)
  generalize Δ₁ * Δ₀ ^ 2 = N at *
  have cube : m * (m * Δ₀) ≤ 4 * N :=
    (Nat.mul_le_mul_right _ (show m ≤ 2 * Δ₁ by omega)).trans (by rw [mul_assoc]; omega)
  have square : m * m ≤ N := by have := Nat.mul_le_mul_left (m * m) five; rw [mul_assoc m m Δ₀] at this; omega
  obtain ⟨ν, first, last, total, each⟩ := schedule four square cube hN (hρ.trans hlam)
  have hlam' := hlam.trans (pow hΔ)
  -- Each stage makes at most 2 e copies of the next one.
  obtain ⟨e, he⟩ : ∃ e, e = 12 * C.lam ^ 3 * E := ⟨_, rfl⟩
  have positive : 0 < e := he ▸ Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) generator.one_le
  have factor : 8 * e + 1 ≤ 2 ^ (6 * Δ₁) := by
    have e_le := he.trans_le (mul_le_pow_add (mul_le_pow_add (show 12 ≤ 2 ^ Δ₁ by omega) (pow_le_pow_mul hlam' 3)) hE)
    exact le_trans (by omega) ((mul_le_pow_add (show 9 ≤ 2 ^ Δ₁ by omega) e_le).trans (pow (by omega)))
  have factors : (8 * e + 1) ^ (m * Δ₀) ≤ 2 ^ (12 * N) := (pow_le_pow_mul factor _).trans (pow (by rw [mul_assoc]; omega))
  have tables : (2 * e) ^ (m * Δ₀) * 2 ^ (m * ν (m * Δ₀)) ≤ 2 ^ (12 * N + 4 * N) :=
    mul_le_pow_add ((Nat.pow_le_pow_left (by omega) _).trans factors) (pow last)
  have moderate {i : ℕ} (h : i ≤ 5 * (b * ρ) + 45 * ρ) : 2 ^ i ≤ 2 ^ ((5 * b + 45) * ρ) := pow (by rwa [add_mul, mul_assoc])
  have blocks (r : ℕ) (_ : r < m * Δ₀) (D : Type) [Fintype D] [Nonempty D] (few : Fintype.card D ≤ 2 ^ (m * ν r)) :
      ∃ B : Kdm.Block C.lam D C.S C.ε, B.Small (2 ^ (m * ν (r + 1))) (2 ^ (2 * ν r + 1)) e (2 ^ ((5 * b + 45) * ρ)) := by
    obtain ⟨one, le, size, positions⟩ := each r
    obtain ⟨B, small⟩ := block generator m (ν r) hm one (le.trans hρ) D few
    have exponent : b * m * ν r + (Δ₁ + Δ₁) * b ≤ 5 * (b * ρ) + 45 * ρ :=
      calc _ = b * (m * ν r + 2 * Δ₁) := by ring
        _ ≤ b * (5 * ρ) := Nat.mul_le_mul_left b (by omega)
        _ ≤ _ := by rw [mul_left_comm]; omega
    have fits := (mul_le_pow_add le_rfl (pow_le_pow_mul (mul_le_pow_add hlam' hE) b)).trans (moderate exponent)
    rw [he]
    exact ⟨B, small.card_Θ.trans positions, small.cells, small.card_enc, small.card_Lt, small.len_share.trans fits,
      small.basic_circ.mono fits, fun q => (small.dec_circ q).mono fits⟩
  obtain ⟨S⟩ := stages C positive (le_trans (by omega) (factor.trans (moderate (by omega)))) (ht.trans (moderate (by omega))) (m * Δ₀)
    (fun r => 2 ^ (m * ν r)) (fun r => 2 * ν r + 1) blocks (fun r _ => moderate (by have := (each r).2.2.1; omega))
    (tables.trans (moderate (by omega))) (moderate (total.trans (Nat.le_add_left ..))) D (few.trans (pow first))
  have enough {i x : ℕ} (h : i ≤ 45 * x) : i ≤ (45 + (5 * b + 45) * c) * x := h.trans (Nat.mul_le_mul_right x (Nat.le_add_right ..))
  refine ⟨S.loosen ((mul_le_pow_add factors (pow_mul ..).ge).trans (pow ?_)) (tables.trans (pow (enough (by omega)))) (enough total)
    ((Nat.succ_le_of_lt (hlam'.trans_lt (Nat.pow_lt_pow_right one_lt_two Δ₁.lt_succ_self))).trans (pow (enough (by omega))))⟩
  rw [add_mul 45, mul_right_comm _ c]
  omega

end CircuitMinimization.Sums
