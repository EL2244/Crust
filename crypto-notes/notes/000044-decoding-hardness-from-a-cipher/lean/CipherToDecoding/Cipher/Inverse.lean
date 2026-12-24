import CipherToDecoding.Cipher.Basic
import Shared.Complexity.Bits.Degree

/-!
# Running the cipher backwards

Unrolling the chain lemma gives formula (2.1) for the inverse of `χ`: with `z = χ u`, the bit `u i` is the sum of the
bits `z (i + 2 l)` for which `z` vanishes on the first `l` positions of the chain of `i`.
-/

noncomputable section
namespace CipherToDecoding
open Complexity Finset Matrix

variable {n : ℕ}

/-- The first `l` positions of the chain of `i`. -/
def chain (i : ZMod n) (l : ℕ) : Finset (ZMod n) := (range l).image fun j => i + (2 * j + 1 : ℕ)

/-- The bit that says whether `z` vanishes on the positions `G`. -/
def vanishes (G : Finset (ZMod n)) (z : Block n) : F2 := monom G fun p => z p + 1

theorem vanishes_eq_ite (G : Finset (ZMod n)) (z : Block n) : vanishes G z = if ∀ p ∈ G, z p = 0 then 1 else 0 :=
  (F2.prod_eq_ite G (fun p => z p + 1) (by simp only [F2.add_one_eq_one_iff, F2.ne_one_iff])).symm

theorem card_chain (i : ZMod n) {l : ℕ} (fits : 2 * l ≤ n) : #(chain i l) = l := card_every_other i one_lt_two fits

/-- A test on more than `T` positions rarely passes. -/
theorem pr_vanishes_le [NeZero n] {T : ℕ} {G : Finset (ZMod n)} (large : T < #G) :
    ((unif (Block n)).pr fun z => vanishes G z ≠ 0) ≤ 1 / 2 ^ (T + 1) := by
  refine le_trans (Law.pr_mono _ fun z passes => ?_) ((pr_zero_on G).trans_le
    (one_div_le_one_div_of_le (pow_pos two_pos _) (pow_le_pow_right₀ one_le_two large)))
  exact not_not.1 fun fails => passes ((vanishes_eq_ite G z).trans (ite_eq_right fails))

/-- **Formula (2.1),** with `m` terms and a remainder. -/
theorem chi_unroll (u : Block n) (i : ZMod n) (m : ℕ) :
    u i = ∑ l ∈ range m, vanishes (chain i l) (chi u) * chi u (i + (2 * l : ℕ)) +
      vanishes (chain i m) (chi u) * u (i + (2 * m : ℕ)) := by
  induction m with
  | zero => simp [chain, vanishes, monom]
  | succ m ih =>
    have longer : vanishes (chain i (m + 1)) (chi u) =
        (chi u (i + (2 * m : ℕ) + 1) + 1) * vanishes (chain i m) (chi u) := by
      rw [chain, range_add_one, image_insert, insert_eq, vanishes, monom_union, monom, prod_singleton, Nat.cast_succ,
        ← add_assoc]
      rfl
    have next : i + (2 * (m + 1) : ℕ) = i + (2 * m : ℕ) + 2 := by push_cast; ring
    rw [sum_range_succ, longer, next, ih, chi_chain u (i + (2 * m : ℕ))]
    ring

/-- The inverse of `χ`, for odd `n`. -/
def chiInv (z : Block n) : Block n := fun i => ∑ l ∈ range n, vanishes (chain i l) z * z (i + (2 * l : ℕ))

/-- After `n` terms the remainder is zero, since the chain has visited every position and `χ 0 = 0`. -/
theorem chiInv_chi (odd : n % 2 = 1) (u : Block n) : chiInv (chi u) = u := by
  have : NeZero n := ⟨by omega⟩
  funext i
  have all (p : ZMod n) : p ∈ chain i n := by
    have lt := ZMod.val_lt (p - i)
    by_cases parity : (p - i).val % 2 = 1
    · refine mem_image.2 ⟨(p - i).val / 2, mem_range.2 (by omega), ?_⟩
      rw [show 2 * ((p - i).val / 2) + 1 = (p - i).val by omega, ZMod.natCast_zmod_val, add_sub_cancel]
    · refine mem_image.2 ⟨((p - i).val + n) / 2, mem_range.2 (by omega), ?_⟩
      rw [show 2 * (((p - i).val + n) / 2) + 1 = (p - i).val + n by omega, Nat.cast_add, ZMod.natCast_self, add_zero,
        ZMod.natCast_zmod_val, add_sub_cancel]
  have remainder : vanishes (chain i n) (chi u) * u (i + (2 * n : ℕ)) = 0 := by
    rw [vanishes_eq_ite]
    split_ifs with zero
    · have : u = 0 := chi_injective odd (funext fun p => (zero p (all p)).trans (by simp [chi]))
      simp [this]
    · exact zero_mul _
  rw [chi_unroll u i n, remainder, add_zero]
  rfl

theorem chi_chiInv (odd : n % 2 = 1) (z : Block n) : chi (chiInv z) = z := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨u, rfl⟩ := Finite.injective_iff_surjective.1 (chi_injective odd) z
  rw [chiInv_chi odd]

namespace Cipher
variable (E : Cipher) (ω : E.Instance)

theorem odd : E.n % 2 = 1 := by have := E.n_mod_six; omega

/-- A round, backwards. -/
theorem state_eq_of_succ (P : Block E.n) (i : Fin E.rounds) :
    E.state ω P i = sboxes ((ω.2 i)⁻¹.val *ᵥ (E.state ω P (i + 1) + E.roundKey i.succ ω.1)) := by
  rw [state_succ, LinearBits.add_add_cancel_right, mulVec_mulVec, Units.inv_mul, one_mulVec, E.sboxes_involutive]

/-- The last step, backwards. -/
theorem state_decrypt (C : Block E.n) : E.state ω (E.decrypt ω C) E.rounds = chiInv (C + E.finalKey ω.1) := by
  conv_rhs => rw [← E.encrypt_decrypt ω C, encrypt, LinearBits.add_add_cancel_right, chiInv_chi E.odd]

end Cipher

end CipherToDecoding
