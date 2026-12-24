import DecodingToLWE.Attackers.ChosenPlaintexts
import DecodingToLWE.Encryption.Pseudorandom

/-! # From the zero message to chosen messages

Modulo a power of two, adding half the modulus flips the top binary digit. So the scheme encrypts a message by adding its bits to
an encryption of zero, and that encryption is pseudorandom. -/

noncomputable section
namespace DecodingToLWE.Scheme
open Complexity Cryptography Matrix
variable {𝒜 : Attackers} {J n w l K S : ℕ} {σ : ℝ}

/-- Adding `μ` times half the modulus adds `μ` to the top binary digit, and leaves every other digit `i` as it is. -/
theorem top_digit (x : ZMod (2 ^ (J + 1))) (μ : F2) {i : ℕ} (le : i ≤ J) :
    (((x + (2 ^ (J + 1) / 2 * μ.val : ℕ)).val / 2 ^ i : ℕ) : F2) = (x.val / 2 ^ i : ℕ) + if i = J then μ else 0 := by
  have digit (a k m : ℕ) : (((a + 2 ^ (i + k) * m) / 2 ^ i : ℕ) : F2) = (a / 2 ^ i : ℕ) + 0 ^ k * m := by
    rw [pow_add, mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos two_pos), Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      ZMod.natCast_self]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  have reduced (a : ℕ) : ((a % 2 ^ (i + k + 1) / 2 ^ i : ℕ) : F2) = (a / 2 ^ i : ℕ) := by
    have := digit (a % 2 ^ (i + k + 1)) (k + 1) (a / 2 ^ (i + k + 1))
    rw [← add_assoc, Nat.mod_add_div, zero_pow k.succ_ne_zero, zero_mul, add_zero] at this
    exact this.symm
  rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod, reduced, show 2 ^ (i + k + 1) / 2 = 2 ^ (i + k) by omega, digit,
    ZMod.natCast_zmod_val]
  cases k <;> simp

/-- **Security against chosen plaintexts,** at one size. The number `K` bounds all parameters. -/
theorem chosen_plaintexts (even : 2 ≤ 2 ^ J) (pos : 0 < S) (two : 2 ≤ K) (hq : 2 ^ J ≤ K) (hn : n ≤ K) (hl : l ≤ K)
    (hS : S ≤ K) (hard : 𝒜.DecisionHard (regularLWE (2 ^ J) n n σ w l) (K ^ 100) (1 / (K ^ 100 : ℕ))) :
    𝒜.CPA (scheme (2 ^ J) n w l σ) S (1 / S) := by
  obtain _ | J := J
  · exact absurd even (by decide)
  have := (UnarySize.zmod (2 ^ (J + 1))).faithful
  have := (UnarySize.zmod _).len_le.trans hq
  have loss : l * (1 / (K ^ 100 : ℕ)) + 1 / (K ^ 100 : ℕ) ≤ (1 / S / 2 : ℝ) := by
    have := mul_inv_le_inv (F := 2 * (l + 1)) (L := K ^ 100) pos (by poly)
    generalize K ^ 100 = M at this
    push_cast at this
    simp only [one_div]; linarith
  rw [← add_halves (1 / S : ℝ)]
  refine Attackers.cpa_of_pseudorandom (shift := fun μ c => (c.1, fun i => c.2 i + (2 ^ (J + 1) / 2 * (μ i).val : ℕ)))
    (source := Sum.elim (fun _ => none) fun p : Σ _ : Fin l, Fin (Nat.clog 2 (2 ^ (J + 1))) =>
      if p.2.val = J then some p.1 else none)
    ?_ (fun pk μ => by rw [enc_zero]; rfl) ((pseudorandom two hq hn hl hard).mono le_rfl loss)
    (by simp only [len_prod, len_matrix, len_fun]; poly)
  rintro μ c (_ | ⟨i, (j : Fin _)⟩)
  · exact (add_zero _).symm
  · refine (top_digit (c.2 i) (μ i) (Nat.le_of_lt_succ (j.2.trans_le (Nat.clog_le_of_le_pow le_rfl)))).trans (congrArg _ ?_)
    exact (apply_ite (Option.elim · 0 μ) (j.val = J) (some i) none).symm

end DecodingToLWE.Scheme
