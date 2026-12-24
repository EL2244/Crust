import NearLinearGoldreich.Parities.ListOfKeys
import NearLinearGoldreich.Parities.Predicate
import NearLinearGoldreich.Parities.SparseLpn

/-! # Both reductions at one key length

There are 2^(v + 2t) samples, and the addresses of Par have up to v + t bits. The number W is a power of v that bounds the
level and the length of a parity. Everything fits because 2^t is larger than every power of v. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich.Recovery
open Filter Pke Pke.WeakPrfs.Lin
open NoisyPredicate (par Proj)

/-- The relations between the numbers. -/
structure Room (v t W : ℕ) : Prop where
  large : 16 ≤ v
  key : v ≤ W
  short : t ≤ v
  enough : W ^ 30 ≤ 2 ^ t

theorem eventually_room {r : ℕ} (hr : 1 < r) (n : ℕ) : ∀ᶠ v : ℕ in atTop, Room v (surplus r v / 2) (v ^ (n + 1)) := by
  obtain ⟨v₀, logs⟩ := log_pow_pow_le (2 * r) ((n + 1) * 30)
  refine eventually_atTop.2 ⟨v₀ + 16, fun v hv =>
    ⟨by omega, Nat.le_self_pow n.succ_ne_zero _, (Nat.div_le_self ..).trans (surplus_le hr), ?_⟩⟩
  have small := (logs v (by omega)).trans (Nat.le_self_pow (show r - 1 ≠ 0 by omega) v)
  have lt := Nat.lt_pow_succ_log_self one_lt_two (v ^ ((n + 1) * 30))
  generalize Nat.log 2 _ = l at small lt
  rw [pow_mul] at small lt
  have : 2 * (l + 2) ≤ surplus r v :=
    (le_surplus hr).2 (le_trans (Nat.pow_le_pow_left ((Nat.mul_le_mul_right _ (by omega)).trans (sq _).ge) r) small)
  exact lt.le.trans (Nat.pow_le_pow_right two_pos (by omega))

namespace Room
variable {v t W m r K E M : ℕ} {b : ℝ} {N : Type} [Finite N] [Nonempty N] {ν : N → F2}

theorem samples (room : Room v t W) {a a' : ℕ} (h : a + a' ≤ W ^ 30) : 2 ^ v * 2 ^ t * a + 2 ^ v * a' ≤ 2 ^ (v + 2 * t) :=
  calc _ ≤ 2 ^ v * 2 ^ t * (a + a') := by
        rw [mul_add]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos t))) _
    _ ≤ _ := (Nat.mul_le_mul_left _ (h.trans room.enough)).trans_eq (by rw [two_mul, pow_add, pow_add, mul_assoc])

theorem input (room : Room v t W) (few : M ≤ (2 ^ v) ^ 2) : M * 2 ≤ 2 ^ W ^ 10 := by
  have key := room.key
  refine (Nat.mul_le_mul_right 2 few).trans ?_
  rw [← pow_mul, ← pow_succ]
  exact Nat.pow_le_pow_right two_pos (by monomial_bound room.large.trans key)

theorem lists (room : Room v t W) (level : E ≤ W) (tuple : r + 1 ≤ W) (address : m ≤ v + t) (pointers : W ^ 3 ≤ K) (pos : 0 < b)
    (noise : 4 * b ≤ bias ν ∧ 1 ≤ bias ν * v) (easy : ¬ParitiesHard m v K b (2 ^ E) (lv E)) : ∃ (L : Type) (_ : Fintype L),
      Fintype.card L ≤ 2 ^ W ^ 10 ∧ NoisyPredicate.Lists (par (r + 1) ν) v (2 ^ (v + t + 14)) L ((2 ^ W ^ 10) ^ 51) (fun _ => True) ((1 / 2) ^ 4) := by
  obtain ⟨large, key, short, enough⟩ := room
  have big := large.trans key
  have short' := short.trans key
  refine list_of_keys (h := 2 * W) pos noise.1 noise.2 (by omega) (le_trans (by monomial_bound big) pointers) address ?_ le_rfl
    (by monomial_bound big) easy
  rw [pow_add, mul_comm]
  exact Nat.mul_le_mul_left _ (le_trans (by monomial_bound big) enough)

/-- Par is hard if the key of sparse LPN is hard to find. -/
theorem hard_of_hidden (room : Room v t W) (level : E ≤ W) (tuple : r + 1 ≤ W) (address : m ≤ v + t) (pointers : W ^ 3 ≤ K)
    (pos : 0 < b) (noise : 4 * b ≤ bias ν ∧ 1 ≤ bias ν * v) (many : 2 ^ (v + 2 * t) ≤ M) (few : M ≤ (2 ^ v) ^ 2)
    (hidden : Hidden (r + 1) ν v M (2 ^ W ^ 12)) : ParitiesHard m v K b (2 ^ E) (lv E) := by
  by_contra easy
  obtain ⟨L, _, short, lists⟩ := room.lists level tuple address pointers pos noise easy
  have key := room.key
  have big := room.large.trans key
  refine not_hidden_of_lists noise.2 (le_trans (le_of_eq ?_)
    ((room.samples (a := 2 ^ 14) (a' := 8 * (W ^ 10 + 2) * v ^ 2) (by monomial_bound big)).trans many)) (by monomial_bound big)
    (by monomial_bound big) (room.input few) (Nat.pow_le_pow_right two_pos (show 4 ≤ W ^ 10 by monomial_bound big)) short lists
    fun A hA => hidden A (hA.mono ((pow_mul ..).ge.trans (Nat.pow_le_pow_right two_pos (by monomial_bound big))))
  rw [pow_add, pow_add, mul_comm _ (2 ^ v)]

end Room

/-- Par is hard if Goldreich's function is hard to invert, for a predicate with a noisy parity inside it. -/
theorem hard_of_oneWay : ∃ c, ∀ {v t W m k r K E M : ℕ} {b : ℝ} {T N : Type} [Finite T] [Nonempty T] [Finite N] [Nonempty N]
    {P : V k → F2} {e : Fin (r + 1) ↪ Fin k} {g : F2 → T → F2} {ν : N → F2}, Proj (fun z (_ : Fin (0 + 1)) => P z) e g ν →
    Room v t W → c ≤ W → E ≤ W → 2 ^ k ≤ W → m ≤ v + t → W ^ 3 ≤ K → 0 < b → 4 * b ≤ bias ν ∧ 1 ≤ bias ν * v →
    2 ^ (v + 2 * t) ≤ M → M ≤ (2 ^ v) ^ 2 → AnyPredicate.Inv P v M (2 ^ W ^ 12) → ParitiesHard m v K b (2 ^ E) (lv E) := by
  obtain ⟨c, inverts⟩ := not_oneWay_of_lists
  refine ⟨c, fun {v t W m k r K E M b T N} _ _ _ _ {P e g ν} inside room hc level table address pointers pos noise many few oneWay => ?_⟩
  by_contra easy
  have arity : k ≤ W := k.lt_two_pow_self.le.trans table
  have tuple : r + 1 ≤ k := by simpa using Fintype.card_le_of_injective e e.injective
  obtain ⟨L, _, short, lists⟩ := room.lists level (tuple.trans arity) address pointers pos noise easy
  have key := room.key
  have big := room.large.trans key
  have surplus := room.short.trans key
  refine inverts inside (le_trans (by decide) room.large) (by monomial_bound big) (by monomial_bound big)
    (by have := room.input few; omega) short (le_trans (le_of_eq ?_)
      ((room.samples (a := 2 ^ 14 * ((2 ^ k) ^ 2 * (v + t + 14 + 4))) (a' := 16 * (2 ^ k) ^ 4 * (5 * W ^ 10 + 4))
        (by monomial_bound big)).trans many)) lists
    fun A hA => oneWay A (hA.mono ((pow_mul ..).ge.trans (Nat.pow_le_pow_right two_pos (by monomial_bound big))))
  rw [pow_add, pow_add, pow_add, mul_comm 2 k, mul_comm 4 k, pow_mul, pow_mul]
  ring

end NearLinearGoldreich.Recovery
