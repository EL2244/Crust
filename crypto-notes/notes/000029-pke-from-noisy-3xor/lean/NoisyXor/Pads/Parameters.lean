import NoisyXor.Pads.Rounds

/-! # Choosing the length of the words

The error `2 ^ -q` is chosen so that `q` is a little larger than the small set, and the blocks are a little longer than the
middle set. Then errors are rare on the small set, the `2 ^ O(q)` values of the words are few on the middle set, and the
shortest addresses are few on the large set. -/

noncomputable section
namespace NoisyXor.Pads
open Complexity Cryptography
open LpnObfuscation (two_pow_le mul_inv_two_pow_le)

variable {G : GateSet} {x K T e I u z a b L top : ℕ} [NeZero T]

/-- Noisy lookup matrices give a matrix with three parts and addresses of `n = 2 ^ I * z` bits, for a small set of `a` and a
middle set of `b` coordinates. -/
theorem hasThreeParts_of_matrices (matrices : ∀ L ≤ top, NoisyMatrices G x (8 * 2 ^ I) z L)
    (identity : ∀ l f, z ≤ f → f ≤ l → l ≤ 2 ^ I * z → Nonempty (Identity K T l f (2 ^ e * l) z))
    (hK : K = 2 ^ (x * (e + 3))) (lookups : K ≤ z) (stretch : e + 2 ≤ I) (slack : I * (2 * z + 1) + z ≤ u)
    (hu : u ≤ 2 ^ I * z) (ha : a ≤ 2 ^ I * z) (hb : b ≤ 2 ^ I * z)
    (level : L + I * ((6 + 2 * 2 ^ I * (K + (I * T + 1))) * z) ≤ top) (copies : 2 * top + 2 * (2 ^ I * z) + 3 ≤ 2 ^ z) :
    ∃ (P : Type) (_ : Fintype P) (_ : Nonempty P), Fintype.card P ≤ I * T + 1 ∧
      HasThreeParts G P (b + u) (Str (2 ^ I * z)) (2 ^ (K * 2 ^ (e + 2) * (a + u))) (2 ^ (K * 2 ^ (e + 2) * (b + u)))
        (1 / 2 ^ (a + 1)) L := by
  have K_pos : 0 < K := hK ▸ Nat.two_pow_pos _
  have loss : (6 + 2 * 2 ^ I * (K + (I * T + 1))) * z = 6 * z + 2 * (K * (2 ^ I * z)) + 2 * (2 ^ I * z) * (I * T + 1) := by
    ring
  have matrix (l) (lo : b + u ≤ l) (hi : 2 ^ (e + 2) * l ≤ 2 * (2 ^ I * z)) (L) (hL : L ≤ top) :
      ∃ ν ≤ 2 ^ z, ∃ M : NoisyMatrix (2 ^ (e + 2) * l) l K ν (K * (a + u)),
        M.Secure G L (2 ^ (2 * z) * (1 / 2 ^ (a + u))) := by
    subst hK
    obtain ⟨M, secure⟩ := matrices L hL (e + 2) l _ (a + u) ((two_pow_le stretch).trans (by omega)) (by omega)
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) le_rfl (by rw [mul_assoc]; omega) (by omega) (by rw [mul_assoc]; omega)
    refine ⟨_, by omega, M, secure.pseudorandom, fun w α => (secure.rare_error w α).trans ?_⟩
    rw [mul_one_div, two_mul z, pow_add 2 z z]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.mul_le_mul (by omega) (lookups.trans Nat.lt_two_pow_self.le)) (by positivity)
  obtain ⟨P, _, _, few, parts⟩ := hasThreeParts_of_rounds (I := I) (r := 2 ^ (K * 2 ^ (e + 2) * (b + u)))
    (show z ≤ b + u by omega) (by positivity) (two_pow_le (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ K_pos)))
    (fun l => identity l _ (by omega)) matrix (loss ▸ by omega : _ ≤ (6 + 2 * 2 ^ I * (K + (I * T + 1))) * z)
    ((Nat.mul_le_mul_right _ (show b + u ≤ 2 * (2 ^ I * z) by omega)).trans (by omega))
    I le_rfl _ le_rfl (Nat.mul_le_mul_left _ (le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)))) L level
  refine ⟨P, inferInstance, inferInstance, few, parts.mono (.refl _) (two_pow_le ?_) ?_ le_rfl⟩
  · have once : a + u ≤ K * (a + u) := Nat.le_mul_of_pos_left _ K_pos
    have twice : K * (a + u) * 2 ^ 1 ≤ K * (a + u) * 2 ^ (e + 2) := Nat.mul_le_mul_left _ (two_pow_le (by omega))
    rw [mul_right_comm K]
    omega
  · exact_mod_cast mul_inv_two_pow_le (N := 2 ^ (I * (2 * z + 1))) (L := a + 1) (L' := a + u) le_rfl (by omega)

end NoisyXor.Pads
