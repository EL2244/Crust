import Mathlib.Order.Bounds.Defs
import Mathlib.Order.Interval.Finset.Nat
import Standards.Rfc5649.Kernel
import Standards.Sp80038a
import Theorems.Sp80038f

/-! What RFC 5649 asserts of the AIV, of the padding and of its relation to RFC 3394. -/
namespace Standards.Rfc5649
open Fips197 (Combination)
open Rfc3394
variable {Nk Nr n : ℕ} [Combination Nk Nr] (K : KEK Nk)

theorem constant_ne : constant ≠ MSB 32 defaultIV := by decide +kernel

/-- The MLI is in network order. -/
theorem toList_AIV (m h) :
    (AIV m h).toList = bitsOfBytesMsb ([0xA6, 0x59, 0x59, 0xA6] ++ (bytesBE (n := 4) (.ofNatLT m h)).toList) := by
  rw [AIV, Vector.toList_append, bitsOfBytesMsb_append, bitsOfBytesMsb_bytesBE]
  rw [show bitsOfBytesMsb [0xA6, 0x59, 0x59, 0xA6] = constant.toList by decide +kernel, binary]

/-- The lengths that are padded to `n` blocks are those that check 2 accepts, at most eight of them. -/
theorem valid_MLI (m : ℕ) :
    (r m / 8 = n ↔ 8 * (n - 1 : ℤ) < m ∧ m ≤ 8 * n) ∧ (r m / 8 = n ↔ ∃ b < 8, m + b = 8 * n) := by
  rw [r_div, ceilDiv]
  exact ⟨by omega, fun _ => ⟨8 * n - m, by omega⟩, fun ⟨_, _⟩ => by omega⟩

theorem valid_MLI_example (m : ℕ) : r m / 8 = 4 ↔ m ∈ [32, 31, 30, 29, 28, 27, 26, 25] := by
  simp [r_div, ceilDiv]; omega

/-- The descriptions of the padding in 3 and in 4.1. -/
theorem r_least (m : ℕ) :
    IsLeast {b | 8 ∣ m + b} (r m - m) ∧ (¬8 ∣ m → IsLeast {r | 8 ∣ r ∧ m < r} (r m)) ∧ (8 ∣ m → r m = m) := by
  unfold r
  split <;> refine ⟨⟨?_, fun b hb => ?_⟩, fun _ => ⟨?_, fun b hb => ?_⟩, fun _ => ?_⟩ <;>
    (try simp only [Set.mem_ofPred_eq] at *) <;> omega

/-- `ENC` and `DEC` are ECB mode on one block. -/
theorem ECB (B : Vector Bool 128) : Sp80038a.ECB_Encryption (AES K) #v[B] = #v[AES K B] ∧
    Sp80038a.ECB_Decryption (AES_1 K) #v[B] = #v[AES_1 K B] := ⟨rfl, rfl⟩

/-- No MLI is valid for more than `2^29` blocks. -/
theorem extendedUnwrap_long (C : Vector Block64 (n + 1)) (h) (hn : 2 ^ 29 < n) : extendedUnwrap K C h = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun Q hQ => ?_
  obtain ⟨_, e⟩ := (extendedUnwrap_eq_some ..).1 hQ
  have := congrArg List.length e
  simp [r_div, ceilDiv] at this
  omega

/-- The share of strings that are accepted is `2^-64 (1 + 2^-8 + … + 2^-56)`. -/
theorem card_extendedUnwrap (h : 1 ≤ n ∧ n < 2 ^ 29) :
    Nat.card {C : Vector Block64 (n + 1) // (extendedUnwrap K C).isSome} * 2 ^ 64 * 2 ^ 56 =
      Nat.card (Vector Block64 (n + 1)) * ∑ b : Fin 8, 2 ^ (8 * b.val) := by
  have card : Nat.card (Vector Block64 (n + 1)) = Nat.card (Sp80038f.Semiblocks (n + 1)) := by
    simp [Sp80038f.card_strings, pow_mul]
  have : Finite (Sp80038f.Semiblocks (n + 1)) := Nat.finite_of_card_ne_zero (by simp [Sp80038f.card_strings])
  have bij : Function.Bijective fun C : Vector Block64 (n + 1) =>
      (C.flatten.cast (mul_comm ..) : Sp80038f.Semiblocks (n + 1)) :=
    (Nat.bijective_iff_injective_and_card _).2 ⟨fun C C' e => Vector.toList_inj.1 (Sp80038f.flatten_inj (by
      simpa only [Vector.toList_cast, Sp80038f.toList_flatten] using congrArg Vector.toList e)), card⟩
  have hn : Sp80038f.KWP_ciphertext (n + 1) := ⟨by omega, by omega⟩
  rw [card, ← Sp80038f.card_KWP (AES_1_AES K) (AES_AES_1 K) hn]
  congr 2
  exact Nat.card_congr ((Equiv.ofBijective _ bij).subtypeEquiv fun C => by
    simp [Sp80038f.KWP_AD_eq_extendedUnwrap])

theorem extendedUnwrap_wrap (P : Vector Block64 n) (h h') : extendedUnwrap K (wrap K defaultIV P h) h' = none := by
  have := (unwrap_eq_some K defaultIV _ P h).2 rfl
  simp only [unwrap, Option.ite_none_right_eq_some] at this
  simp [extendedUnwrap, show n ≠ 1 by omega, this.1, checkAIV, constant_ne.symm]

theorem unwrap_extendedWrap (Q : Bytes) (h h') : unwrap K defaultIV (extendedWrap K Q h) h' = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun P hP => ?_
  have := extendedUnwrap_wrap K P h' (by omega)
  rw [(unwrap_eq_some ..).1 hP, (extendedUnwrap_eq_some ..).2 ⟨h, rfl⟩] at this
  cases this

end Standards.Rfc5649
