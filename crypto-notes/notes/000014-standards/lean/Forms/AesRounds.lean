import Forms.Aes

/-! AES-128 and AES-256 from round keys `R r` and states `S r` that follow their recurrences. -/
namespace Agree.Aes
open Standards Standards.Fips197

variable (x : Block) (R S : Nat → Nat → Byte)

theorem AES_128_eq (key : Vector Byte 16) (r0 : ∀ i (h : i < 16), R 0 i = key[i])
    (rn : ∀ r < 10, ∀ i < 16, R (r + 1) i = R r i ^^^ if i < 4 then
      SBOX (R r (12 + (i + 1) % 4)) ^^^ (if i = 0 then pow 0x02 r else 0) else R (r + 1) (i - 4))
    (first : ∀ i (h : i < 16), S 0 i = x[i] ^^^ R 0 i)
    (next : ∀ r < 9, ∀ i < 16, S (r + 1) i = mix (subShift (S r)) i ^^^ R (r + 1) i)
    (i : Nat) (hi : i < 16) : (AES_128 x key)[i] = subShift (S 9) i ^^^ R 10 i := by
  have e (r i) (h : i < 16) : (16 * r + i) / 16 = r ∧ (16 * r + i) % 16 = i := by omega
  have := getElem_CIPHER x (numbers_KEYEXPANSION (Nk := 4) (Nr := 10) key (fun n => R (n / 16) (n % 16))
    (fun i h => by rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, r0]) fun j h1 h2 t ht => ?_) S
    (fun i h => by rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, first])
    (fun r h i hi => by simp only [e _ _ hi, next r (by omega) i hi]) i hi
  · simp only [e _ _ hi] at this; exact this
  · obtain ⟨r, c, hc, rfl⟩ : ∃ r c, c < 4 ∧ j = 4 * (r + 1) + c := ⟨j / 4 - 1, j % 4, by omega⟩
    rw [show 4 * (4 * (r + 1) + c) + t = 16 * (r + 1) + (4 * c + t) by omega,
      show 4 * (4 * (r + 1) + c - 4) + t = 16 * r + (4 * c + t) by omega]
    simp only [e _ _ (show 4 * c + t < 16 by omega), rn r (by omega) _ (show 4 * c + t < 16 by omega), added]
    refine congrArg _ ?_
    by_cases h : c = 0
    · subst h
      simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, ht, if_true, show 4 * (r + 1) % 4 = 0 by omega,
        show 4 * (r + 1) / 4 - 1 = r by omega, show (4 * (4 * (r + 1) - 1) + (t + 1) % 4) / 16 = r by omega,
        show (4 * (4 * (r + 1) - 1) + (t + 1) % 4) % 16 = 12 + (t + 1) % 4 by omega]
    · rw [if_neg (show ¬ 4 * c + t < 4 by omega), if_neg (show ¬ (4 * (r + 1) + c) % 4 = 0 by omega),
        if_neg (show ¬ (4 > 6 ∧ _) by omega)]
      congr 1 <;> omega

theorem AES_256_eq (key : Vector Byte 32) (r0 : ∀ i (h : i < 16), R 0 i = key[i])
    (r1 : ∀ i (h : i < 16), R 1 i = key[16 + i])
    (rn : ∀ r < 13, ∀ i < 16, R (r + 2) i = R r i ^^^ if i < 4 then
      SBOX (R (r + 1) (12 + (i + 1 - r % 2) % 4)) ^^^ (if i = 0 ∧ r % 2 = 0 then pow 0x02 (r / 2) else 0)
      else R (r + 2) (i - 4))
    (first : ∀ i (h : i < 16), S 0 i = x[i] ^^^ R 0 i)
    (next : ∀ r < 13, ∀ i < 16, S (r + 1) i = mix (subShift (S r)) i ^^^ R (r + 1) i)
    (i : Nat) (hi : i < 16) : (AES_256 x key)[i] = subShift (S 13) i ^^^ R 14 i := by
  have e (r i) (h : i < 16) : (16 * r + i) / 16 = r ∧ (16 * r + i) % 16 = i := by omega
  have := getElem_CIPHER x (numbers_KEYEXPANSION (Nk := 8) (Nr := 14) key (fun n => R (n / 16) (n % 16))
    (fun i h => ?_) fun j h1 h2 t ht => ?_) S
    (fun i h => by rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, first])
    (fun r h i hi => by simp only [e _ _ hi, next r (by omega) i hi]) i hi
  · simp only [e _ _ hi] at this; exact this
  · by_cases c : i < 16
    · rw [Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c, r0 _ c]
    · rw [show i / 16 = 1 by omega, r1 _ (by omega)]; congr 1; omega
  · obtain ⟨r, c, hc, rfl⟩ : ∃ r c, c < 4 ∧ j = 4 * (r + 2) + c := ⟨j / 4 - 2, j % 4, by omega⟩
    rw [show 4 * (4 * (r + 2) + c) + t = 16 * (r + 2) + (4 * c + t) by omega,
      show 4 * (4 * (r + 2) + c - 8) + t = 16 * r + (4 * c + t) by omega]
    simp only [e _ _ (show 4 * c + t < 16 by omega), rn r (by omega) _ (show 4 * c + t < 16 by omega), added]
    refine congrArg _ ?_
    by_cases h : c = 0
    · subst h
      have a (u) (h : u < 4) : (4 * (4 * (r + 2) - 1) + u) / 16 = r + 1 ∧ (4 * (4 * (r + 2) - 1) + u) % 16 = 12 + u := by
        omega
      simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, ht, if_true, a _ ht, a _ (Nat.mod_lt _ (by decide))]
      by_cases p : r % 2 = 0
      · simp [p, show 4 * (r + 2) % 8 = 0 by omega, show 4 * (r + 2) / 8 - 1 = r / 2 by omega]
      · simp [show r % 2 = 1 by omega, show 4 * (r + 2) % 8 = 4 by omega, Nat.mod_eq_of_lt ht]
    · rw [if_neg (show ¬ 4 * c + t < 4 by omega), if_neg (show ¬ (4 * (r + 2) + c) % 8 = 0 by omega),
        if_neg (show ¬ (8 > 6 ∧ _) by omega)]
      congr 1 <;> omega

end Agree.Aes
