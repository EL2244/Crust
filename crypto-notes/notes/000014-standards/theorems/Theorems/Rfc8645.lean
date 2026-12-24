import Standards.Rfc8645.Kernel
import Standards.Sp80038a.Lemmas
import Theorems.Basic.Binary
import Theorems.Modes

/-! What RFC 8645 asserts of its field, of its notation and of the base modes of SP 800-38A. -/
namespace Standards.Rfc8645
open Polynomial Sp80038a
open Sp80038d (value value_xor bitsLsb_value value_bitsLsb)
variable {n k b r : ℕ}

/-- `Int_s` and `Vec_s` are inverse to each other. -/
theorem Int_Vec (s : ℕ) : (∀ x h, int (binary x s h) = x) ∧
    ∀ a : V s, binary (int a) s (by simpa using int_lt a) = a :=
  ⟨fun _ _ => int_binary .., fun a => by
    obtain ⟨⟨a⟩, rfl⟩ := a; exact Vector.toList_inj.1 (binary_int a)⟩

/-- The stricter of two limitations, and the gain in the example of 5, in bytes. -/
theorem lifetimes : (∀ L₁ L₂ q₁ q₂ m : ℕ, q₁ * m ≤ L₁ → q₂ * m ≤ L₂ → min q₁ q₂ * m ≤ min L₁ L₂) ∧
    implicit (2 ^ 40) (2 ^ 10) = 8192 * implicit (128 * 2 ^ 20) (2 ^ 10) :=
  ⟨fun _ _ _ _ _ h h' => le_min ((Nat.mul_le_mul_right _ (min_le_left ..)).trans h)
    ((Nat.mul_le_mul_right _ (min_le_right ..)).trans h'), by decide⟩

/-! ## The field -/

theorem modulus_low : modulus (low 128) = X ^ 128 + X ^ 7 + X ^ 2 + X ^ 1 + 1 ∧
    modulus (low 256) = X ^ 256 + X ^ 10 + X ^ 5 + X ^ 2 + 1 := by
  rw [show low 128 = .twoPow _ 7 ^^^ .twoPow _ 2 ^^^ .twoPow _ 1 ^^^ .twoPow _ 0 from low_eq.1.trans (by decide),
    show low 256 = .twoPow _ 10 ^^^ .twoPow _ 5 ^^^ .twoPow _ 2 ^^^ .twoPow _ 0 from low_eq.2.trans (by decide)]
  simp [modulus, polynomial_xor, polynomial_twoPow, add_assoc]

variable [GCM.BlockSize n] in
theorem irreducible_f : Irreducible (modulus (low n)) := by
  have := GCM.BlockSize.mem (n := n)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl
  · exact low_eq.1 ▸ irreducible_modulus 0x87#128 0x9e4af928ddbc838a41a8cafd2c95b018 64 (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact low_eq.2 ▸ irreducible_modulus 0x425#256 0x41d07da235f08b92d026035887191e2fd91148129c622b9bd3caaa61ed5af509
      128 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

variable [GCM.BlockSize n] in
/-- The product of blocks is that of polynomials modulo `f`. -/
theorem polynomial_value_mul (x y : V n) :
    polynomial (value (x * y)) = polynomial (value x) * polynomial (value y) %ₘ modulus (low n) := by
  rw [value_mul, polynomial_mul, mul_comm]

variable [GCM.BlockSize n] in
/-- The blocks with (xor) and `*` are Mathlib's field of `2^n` elements. -/
theorem exists_galoisField :
    ∃ φ : V n ≃ GaloisField 2 n, ∀ x y, φ (x ^^^ y) = φ x + φ y ∧ φ (x * y) = φ x * φ y := by
  obtain ⟨φ, h⟩ := Standards.exists_galoisField (low n) irreducible_f
  exact ⟨.trans ⟨value, bitsLsb, bitsLsb_value, value_bitsLsb⟩ φ, fun x y => by
    simp [value_xor, value_mul, h, mul_comm]⟩

/-! ## Messages of one section -/

variable [KeySize k] [BlockSize n] (E : Cipher n k) (c N : ℕ) [NeZero N] (K : V k) (T : ℕ) [NeZero T]

omit [KeySize k] [NeZero N] in
theorem stream_eq_CTR (ICB : V n) (P : Blocks n b r) (h : 1 ≤ c ∧ c ≤ n) :
    (stream E (fun _ => K) c N ICB P.toBits h.2).toList =
      (CTR_Encryption (E K) (counters (incrementLSB c ·) ICB b P.sizes.1) P).toBits.toList := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have := P.sizes
  have hb : i / n < b := (Nat.div_lt_iff_lt_mul (Nat.pos_of_neZero n)).2 (by
    obtain ⟨b, rfl⟩ : ∃ a, b = a + 1 := ⟨b - 1, by omega⟩
    simp [Nat.succ_mul] at *; omega)
  have := term_counters (incrementLSB c ·) ICB P.sizes.1 (i / n + 1) ⟨Nat.succ_pos _, hb⟩
  simp only [term, Nat.add_sub_cancel] at this
  simp only [Vector.getElem_toList, getElem_CTR_Encryption _ _ _ _ _ hb, this, stream, Vector.getElem_ofFn]
  rfl

theorem CTR_ACPKM_Encrypt_eq_CTR (ICN) (P : Blocks n b r) (h) (short : (b - 1) * n + r ≤ N) :
    (CTR_ACPKM_Encrypt E c N K ICN P.toBits h).toList = (CTR_Encryption (E K)
      (counters (incrementLSB c ·) ((ICN ++ zeros c).cast (by omega)) b P.sizes.1) P).toBits.toList := by
  rw [CTR_ACPKM_Encrypt_eq, stream_short _ _ _ _ _ _ _ (by simpa), ← stream_eq_CTR]; rfl

theorem CTR_ACPKM_Master_Encrypt_eq_CTR (ICN) (P : Blocks n b r) (h) (short : (b - 1) * n + r ≤ N) :
    (CTR_ACPKM_Master_Encrypt E c N K T ICN P.toBits h).toList = (CTR_Encryption (E (masterKeys E K T k 0))
      (counters (incrementLSB c ·) ((ICN ++ zeros c).cast (by omega)) b P.sizes.1) P).toBits.toList := by
  rw [CTR_ACPKM_Master_Encrypt_eq, stream_short _ _ _ _ _ _ _ (by simpa), ← stream_eq_CTR]

omit [NeZero N] in
private theorem first_section {j : ℕ} (h : j < b) (short : b * n ≤ N) : j * n / N = 0 :=
  Nat.div_eq_of_lt ((Nat.mul_lt_mul_of_pos_right h (Nat.pos_of_neZero n)).trans_le short)

theorem CBC_ACPKM_Master_Encrypt_eq_CBC (IV) (P : Vector (V n) b) (h) (short : b * n ≤ N) :
    CBC_ACPKM_Master_Encrypt E N K T IV P h = CBC_Encryption (E (masterKeys E K T k 0)) IV P :=
  term_induction fun j hj ih => by
    rw [term_CBC_Encryption, term, CBC_ACPKM_Master_Encrypt_spec, first_section N (by omega) short]
    congr 2
    obtain _ | j := j; · omega
    obtain _ | j := j
    · simp [previous]
    · simpa [previous, term] using ih (j + 1) (by omega) (by omega)

/-- For complete blocks, and segments of `n` bits in SP 800-38A. -/
theorem CFB_ACPKM_Master_Encrypt_eq_CFB (IV) (P : Blocks n (b + 1) n) (h) (short : (b + 1) * n ≤ N) :
    let C := CFB_ACPKM_Master_Encrypt E N K T IV P h
    C.complete.push C.last = CFB_Encryption (E (masterKeys E K T k 0)) IV (P.complete.push P.last)
      ⟨by omega, Nat.pos_of_neZero n, le_rfl⟩ := by
  intro C
  have ⟨complete, last⟩ := CFB_ACPKM_Master_Encrypt_spec E N K T IV P h
  refine term_induction fun j hj ih => ?_
  obtain _ | j := j; · omega
  have : window IV (CFB_Encryption (E (masterKeys E K T k 0)) IV (P.complete.push P.last)
      ⟨by omega, Nat.pos_of_neZero n, le_rfl⟩) (j + 1) = (#v[IV] ++ C.complete)[j] := by
    obtain _ | j := j
    · simp [window_one]
    · rw [window_succ _ _ le_rfl _ (by omega), ← ih _ (by omega) (by omega), term_push, dif_no (by omega)]
      ext; simp [term]
  rw [term_CFB_Encryption, this, term_push, term_push]
  split
  next e =>
    cases (show j = b by omega)
    rw [last, first_section N (show _ < b + 1 by omega) short, Sp80038a.xor_comm]; rfl
  next e =>
    rw [term, complete, first_section N (show _ < b + 1 by omega) short, Sp80038a.xor_comm]
    ext; simp [term, C]

end Standards.Rfc8645
