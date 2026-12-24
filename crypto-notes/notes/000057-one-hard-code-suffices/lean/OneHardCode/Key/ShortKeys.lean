import OneHardCode.Key.Prange
import OneHardCode.Stretch.Shorten
import Shared.LinearAlgebra.GrowthTactic

/-!
# Short keys

A long message is shortened step by step until one ciphertext under Prange's key can hold it. The lengths fall geometrically in
the exponent, so the formulas that undo the steps have a size polynomial in the length of the message.

This is the paper's Lemma 16.12, for messages of `2 ^ o(s)` bits only. The paper reaches longer messages by public-key encryption.
Here the ring uses a long code for that, and only the errors of that code are encrypted.
-/

noncomputable section
namespace OneHardCode
open Complexity Cryptography Fintype Filter Key Stretch

variable {κ j σ σ' d C : ℕ} {ε δ : ℝ}

theorem FormulaCipher.weaken {ℓ ℓ' size size' : ℕ} (h : FormulaCipher κ ℓ size ε) (shorter : ℓ' ≤ ℓ) (larger : size ≤ size')
    (le : ε ≤ δ) : FormulaCipher κ ℓ' size' δ :=
  let ⟨P, decrypt, small, hides⟩ := h
  ⟨P, fun i => decrypt (i.castLE shorter), fun _ => (small _).mono larger, (hides.mono le).comap
    (fun message i => if h : i.1 < ℓ' then message ⟨i, h⟩ else 0)
    fun _ _ ⟨key, right⟩ => ⟨key, fun i => (right _).trans (dite_eq_left i.2)⟩⟩

/-- Hide the message as public forms of degree `j` in a shorter string, and encrypt that string. -/
theorem FormulaCipher.lengthen (h : FormulaCipher κ (2 ^ σ') (2 ^ d) ε) (shortens : Shortens j (2 ^ σ) (2 ^ σ') δ) :
    FormulaCipher κ (2 ^ σ) (2 ^ (d + j + 1 + σ' * j)) (δ + ε) := by
  obtain ⟨P, decrypt, small, hides⟩ := h
  let Text := ((Fin j → Fin (2 ^ σ')) → Str (2 ^ σ)) × P
  refine ⟨.of F2 Text, fun i (x : Text × Str κ) => ∑ v : Fin j → Fin (2 ^ σ'), (∏ t, decrypt (v t) (x.1.2, x.2)) * x.1.1 v i,
    fun i => ?_, (Hides.seq shortens hides).imp ?_⟩
  · exact Shallow.sum (X := Text × Str κ) (fun v _ =>
      (Shallow.prod (fun t => Shallow.pre (small (v t)) fun x : Text × Str κ => (x.1.2, x.2))
        ((card_fin j).trans_le Nat.lt_two_pow_self.le)).mul (.leaf (fun x : Text × Str κ => x.1.1 v i) _)) (by simp [pow_mul])
  · rintro _ text ⟨y, rfl, key, right⟩
    exact ⟨key, fun i => by simp only [right, codeword_def, tensorPow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]⟩

/-- If each step shrinks the logarithm of the length by the factor `q / (q + 1)`, the formulas grow only polynomially. -/
theorem FormulaCipher.any_length {σ₀ q : ℕ} (h : FormulaCipher κ (2 ^ σ₀) (2 ^ d) ε) (nonneg : 0 ≤ δ)
    (shorten : ∀ σ > σ₀, ∃ σ', (q + 1) * σ' ≤ q * σ ∧ Shortens j (2 ^ σ) (2 ^ σ') δ) (σ : ℕ) :
    FormulaCipher κ (2 ^ σ) (2 ^ (d + (q + 1) * (j + 1) * σ)) (σ * δ + ε) := by
  induction σ using Nat.strong_induction_on with | _ σ ih => ?_
  rcases le_or_gt σ σ₀ with short | long
  · exact h.weaken (Nat.pow_le_pow_right two_pos short) (Nat.pow_le_pow_right two_pos (by omega))
      (le_add_of_nonneg_left (by positivity))
  obtain ⟨σ', shrinks, shortens⟩ := shorten σ long
  have lt : σ' + 1 ≤ σ := Nat.add_one_le_of_lt (Nat.lt_of_mul_lt_mul_left (a := q + 1) (by linarith [σ₀.zero_le]))
  refine ((ih σ' lt).lengthen shortens).weaken le_rfl (Nat.pow_le_pow_right two_pos ?_) ?_
  · linarith [Nat.mul_le_mul_left (j + 1) shrinks, Nat.mul_le_mul_left (j + 1) lt, σ'.zero_le]
  · linarith [mul_le_mul_of_nonneg_right (show (σ' + 1 : ℝ) ≤ σ by exact_mod_cast lt) nonneg]

/-- **The condition (Short-key).** -/
theorem shortKeys (code : CodeFamily C) : ShortKeys := by
  obtain ⟨t, q, -, shortening⟩ := exists_shortening code.masks code.masks.constant_pos
  have C0 := code.masks.constant_pos.ne'
  refine ⟨(q + 1) * (2 ^ t + 1) * 2 + 1, .of_forall fun c => ?_⟩
  have security : Tendsto (fun s : ℕ => (c + 2) * s) atTop atTop := by growth
  have sizes : ∀ᶠ s : ℕ in atTop, 8 ≤ s ∧ C * ((c + 2) * s) * (C + 3) + ((c + 2) * s + 1) ≤ segments s * s ∧
      (2 * (segments s * s + ((c + 2) * s + 1))) ^ C ≤ s ^ (C + 1) ∧
      16 * ((c + 2 + (Nat.log 2 s + 1)) * C + C + 3 + 1) ^ 2 ≤ s / (Nat.log 2 s).sqrt := by unfold segments; growth
  filter_upwards [security.eventually code, security.eventually shortening, sizes]
    with s ⟨B, lower, upper, hard⟩ ⟨σ₀, fits, shorten⟩ ⟨large, long, room, depth⟩
  have sk : s ≤ (c + 2) * s := Nat.le_mul_of_pos_left s (by omega)
  -- The `2 ^ B` rows hold the shortened message and the key, and are polynomial in `s`.
  replace fits := (Nat.pow_le_pow_iff_left C0).1 (fits.trans lower)
  replace room := (Nat.pow_le_pow_iff_left C0).1 (room.trans ((Nat.pow_le_pow_left sk _).trans lower))
  replace upper := upper.trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.lt_pow_succ_log_self one_lt_two s).le) C)
  rw [← pow_add, ← pow_mul, Nat.pow_le_pow_iff_right one_lt_two] at upper
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le' ((Nat.pow_le_pow_iff_right one_lt_two).1 (show 2 ^ 3 ≤ 2 ^ B by omega))
  have cipher := prange (c := C + 3) (a := 2 ^ B) (ℓ := 2 ^ σ₀) (d := B + 3 + C + 3) hard (by omega) (le_of_eq (by ring)) long
    (by linarith only [fits, room, pow_add 2 B 3]) (by
      have := Nat.pow_le_pow_right two_pos (Nat.le_add_right (B + 3) C)
      have := Nat.lt_two_pow_self (n := B + 3 + C)
      rw [pow_add 2 (B + 3 + C)]
      omega)
  refine (cipher.any_length (by positivity) shorten (s / (Nat.log 2 s).sqrt * 2)).weaken (pow_mul _ _ _).ge ?_ ?_
  · have := le_trans (by gcongr) depth (a := 16 * (B + 3 + C + 3 + 1) ^ 2)
    rw [few, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by linarith only [this])
  · have steps : s / (Nat.log 2 s).sqrt * 2 + 2 ≤ 2 ^ s * 2 ^ s := by
      have := Nat.lt_two_pow_self (n := s)
      have := Nat.div_le_self s (Nat.log 2 s).sqrt
      exact le_trans (by omega) (Nat.mul_le_mul_left _ (show 2 ≤ 2 ^ s by omega))
    generalize s / (Nat.log 2 s).sqrt * 2 = σ at steps
    calc _ = ((σ + 2 : ℕ) : ℝ) / 2 ^ ((c + 2) * s) := by push_cast; ring
      _ ≤ ((2 ^ s * 2 ^ s : ℕ) : ℝ) / 2 ^ ((c + 2) * s) := div_le_div_of_nonneg_right (Nat.cast_le.2 steps) (by positivity)
      _ = _ := by rw [div_eq_div_iff (by positivity) (by positivity)]; push_cast; ring

end OneHardCode
