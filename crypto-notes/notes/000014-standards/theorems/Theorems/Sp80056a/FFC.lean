import Theorems.Rfc3526.SafePrime
import Theorems.Sp80056a.Conversions
import Mathlib.Data.Int.CardIntervalMod

/-! Keys and primitives over `GF(p)`. -/
namespace Standards.Sp80056a
open Sec1
set_option exponentiation.threshold 258

/-- 5.6.1.1.3, 5.6.1.2.1: the values of `c mod m` are taken equally often, up to one string in more than `2 ^ 64`. -/
theorem count_mod {N m r : ℕ} (hm : 0 < m) (le : m ≤ 2 ^ N) (hr : r < m) :
    ∃ k ≥ 2 ^ 64, k = 2 ^ (N + 64) / m ∧ Nat.count (· % m = r) (2 ^ (N + 64)) ∈ [k, k + 1] := by
  refine ⟨_, (Nat.le_div_iff_mul_le hm).2 (by rw [pow_add, mul_comm]; gcongr), rfl, ?_⟩
  have := Nat.count_modEq_card (2 ^ (N + 64)) hm r
  simp only [Nat.ModEq, Nat.mod_eq_of_lt hr] at this
  rw [this]; split <;> simp

namespace FFC
variable (D : FFC)

/-- What 5.5.1.1 says of domain parameters. -/
class Valid : Prop where
  [field : GF.OddPrime D.p]
  prime : D.q.Prime
  two_lt : 2 < D.q
  order : orderOf D.g = D.q

attribute [instance] Valid.field

/-- The public key belongs to the private key. -/
def KeyPair.Matches {D : FFC} (k : D.KeyPair) : Prop := k.y = D.g ^ k.x.val

theorem consistent_iff (k : D.KeyPair) : D.consistent k.x k.y.val ↔ k.Matches := by
  simp only [consistent, decide_eq_true_eq, KeyPair.Matches]
  exact ⟨fun e => (GF.ext e).symm, fun e => e ▸ rfl⟩

/-- 5.5.1.1: above 112 bits only a safe-prime group that supports the strength can be selected. -/
theorem selectable_iff {s : ℕ} (h : 112 < s) : D.selectable s ↔ ∃ m, D.safeStrength = some m ∧ s ≤ m := by
  simp only [selectable, strength, fips186Strength, FB, FC, List.find?_cons, supports]
  cases D.safeStrength <;> grind

/-! ## Key-pair generation -/

/-- 5.6.1.1.1, 5.6.1.1.2: no parameters are in both classes, and the prescribed inputs pass steps 1 and 2. -/
theorem disjoint : D.safeStrength = none ∨ D.fips186Strength = none := by
  by_contra! h
  obtain ⟨S, e⟩ := Option.ne_none_iff_exists'.1 (mt Option.map_eq_none_iff.2 h.2)
  have m := List.mem_of_find?_eq_some e
  have e := List.find?_some e
  have q : D.q = (D.p - 1) / 2 := by_contra fun n => h.1 (by simp [safeStrength, n])
  have := len_le_iff D.p 258; have := len_le_iff D.q 256
  simp only [List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at m e
  rcases m with rfl | rfl <;> simp only [FB, FC] at e <;> omega

theorem inputs_pass {N s : ℕ} (h : D.safeInputs N s ∨ D.fips186Inputs N s) :
    D.strength = some s ∧ 2 * s ≤ N ∧ N ≤ len D.q := by
  simp only [safeInputs, fips186Inputs, decide_eq_true_eq] at h
  obtain ⟨e, h⟩ | ⟨e, rfl, rfl⟩ := h
  · simp [strength, e, h]
  · have := D.disjoint.resolve_right (by rintro n; simp [n] at e)
    simp only [strength, this, fips186Strength, FB, FC, List.find?_cons] at e ⊢
    grind

theorem extraRandomBits_eq_some_iff {N s bits} {k : D.KeyPair} : D.extraRandomBits N s bits = some k ↔
    (D.strength = some s ∧ 2 * s ≤ N ∧ N ≤ len D.q) ∧ k.Matches ∧
      ∃ b, bits = some b ∧ k.x = natOfBitsMsb b % (min (2 ^ N) D.q - 1) + 1 := by
  obtain ⟨⟨x, hx⟩, y⟩ := k
  unfold extraRandomBits
  split_ifs with h₁ h₂
  · simp [h₁]
  · simp; omega
  · rcases bits with _ | b
    · simp
    simp only [KeyPair.Matches, bitStringToInteger_eq, val_mod, ← Int.natCast_mod, Int.toNat_natCast]
    simp; grind

private theorem loop_iff {N h bits} (i : ℕ) (r : Option D.KeyPair) : testingCandidates.loop D N h bits i = some r ↔
    ∃ j ≥ i, (∀ l, i ≤ l → l < j → ∃ b, bits l = some b ∧ min (2 ^ N) D.q - 2 < natOfBitsMsb b) ∧
      (bits j = none ∧ r = none ∨ ∃ b k, bits j = some b ∧ r = some k ∧
        natOfBitsMsb b ≤ min (2 ^ N) D.q - 2 ∧ k.x = natOfBitsMsb b + 1 ∧ k.Matches) := by
  constructor
  · revert i r
    refine testingCandidates.loop.partial_correctness D N h bits _ ?_
    intro f ih i r e
    split at e
    · exact ⟨i, le_rfl, by omega, .inl ⟨‹_›, by simpa using e.symm⟩⟩
    simp only [bitStringToInteger_eq] at e
    split at e
    · obtain ⟨j, le, h₁, h₂⟩ := ih _ _ e
      exact ⟨j, by omega, fun l a b => if c : l = i then c ▸ ⟨_, ‹_›, ‹_›⟩ else h₁ l (by omega) b, h₂⟩
    · exact ⟨i, le_rfl, by omega, .inr ⟨_, _, ‹_›, (Option.some.inj e).symm, by omega, rfl, rfl⟩⟩
  · rintro ⟨j, le, h₁, h₂⟩
    induction le using Nat.decreasingInduction with
    | self =>
      rw [testingCandidates.loop]
      obtain ⟨e, rfl⟩ | ⟨b, ⟨⟨x, hx⟩, y⟩, e, rfl, le, rfl, m⟩ := h₂
      · simp [e]
      · simp [e, bitStringToInteger_eq, le.not_gt, show y = _ from m]
    | of_succ l lt ih =>
      obtain ⟨b, e, h⟩ := h₁ l le_rfl lt
      rw [testingCandidates.loop]
      simp [e, bitStringToInteger_eq, h, ih fun m a => h₁ m (by omega)]

/-- 5.6.1.1.4: the private key comes from the first string that step 6 accepts. -/
theorem testingCandidates_eq_some_iff {N s bits} {k : D.KeyPair} : D.testingCandidates N s bits = some (some k) ↔
    (D.strength = some s ∧ 2 * s ≤ N ∧ N ≤ len D.q) ∧ k.Matches ∧
      ∃ j b, (∀ l < j, ∃ b, bits l = some b ∧ min (2 ^ N) D.q - 2 < natOfBitsMsb b) ∧
        bits j = some b ∧ natOfBitsMsb b ≤ min (2 ^ N) D.q - 2 ∧ k.x = natOfBitsMsb b + 1 := by
  unfold testingCandidates
  split_ifs with h₁ h₂
  · simp [h₁]
  · simp; omega
  · simp [loop_iff]; grind

/-- 5.6.1.1.4: the errors are those of steps 1 to 3. -/
theorem testingCandidates_eq_error_iff {N s bits} : D.testingCandidates N s bits = some none ↔
    ¬(D.strength = some s ∧ 2 * s ≤ N ∧ N ≤ len D.q) ∨
      ∃ j, (∀ l < j, ∃ b, bits l = some b ∧ min (2 ^ N) D.q - 2 < natOfBitsMsb b) ∧ bits j = none := by
  unfold testingCandidates
  split_ifs with h₁ h₂
  · simp [h₁]
  · simp; omega
  · simp [loop_iff]; grind

/-- Both methods give a private key in `[1, min(2 ^ N − 1, q − 1)]`. -/
theorem generated_privateKey {N s a b} {k : D.KeyPair}
    (h : D.extraRandomBits N s a = some k ∨ D.testingCandidates N s b = some (some k)) : D.safePrivateKey N k.x := by
  rw [extraRandomBits_eq_some_iff, testingCandidates_eq_some_iff] at h
  have : 2 ≤ min (2 ^ N) D.q := two_le_M (s := s) (by grind) (by grind)
  obtain ⟨-, -, b, -, e⟩ | ⟨-, -, _, b, -, -, _, e⟩ := h <;> simp only [safePrivateKey, e, decide_eq_true_eq]
  · have := Nat.mod_lt (natOfBitsMsb b) (show 0 < min (2 ^ N) D.q - 1 by omega); omega
  · omega

/-! ## Validation -/

theorem w_eq : ceilDiv (clog2 D.q) 2 = ⌈Real.logb 2 D.q / 2⌉₊ := by simpa using ceilDiv_clog2_eq D.q 2

theorem byteString_eq (z : GF D.p) : D.byteString z = fieldElementToByteString (K := .prime D.p) z := rfl

variable {D} [v : D.Valid]

theorem Valid.dvd : D.q ∣ D.p - 1 := by
  have : D.g ≠ 0 := fun e => by have := v.order; have := v.two_lt; simp [e] at *; omega
  have := FiniteField.pow_card_sub_one_eq_one _ this
  rw [GF.card] at this
  exact v.order ▸ orderOf_dvd_of_pow_eq_one this

/-- The interval `[2, p − 2]` holds the elements other than 0, 1 and -1. -/
theorem interval_iff (a : GF D.p) : 2 ≤ a.val ∧ a.val ≤ D.p - 2 ↔ a ≠ 0 ∧ a ^ 2 ≠ 1 := by
  have := v.field.two_lt; have := a.val_lt
  have e {b : GF D.p} : a = b ↔ a.val = b.val := ⟨congrArg _, GF.ext⟩
  have one : (1 : GF D.p).val = 1 := Nat.mod_eq_of_lt (show 1 < D.p by omega)
  rw [Ne, Ne, sq_eq_one_iff, e, e, e, GF.val_neg, one, Nat.mod_eq_of_lt (by omega), show (0 : GF D.p).val = 0 from Nat.zero_mod _]
  omega

private theorem interval_of_order {a : GF D.p} (h : orderOf a = D.q) : 2 ≤ a.val ∧ a.val ≤ D.p - 2 := by
  have := v.two_lt
  refine (interval_iff a).2 ⟨by rintro rfl; simp at h; omega, fun e => ?_⟩
  have := Nat.le_of_dvd two_pos (h ▸ orderOf_dvd_of_pow_eq_one e); omega

/-- 5.6.2.3.1. -/
theorem fullValidation_eq_some_iff {y a} : D.fullValidation y = some a ↔ y = a.val ∧ orderOf a = D.q := by
  have := Fact.mk v.prime; have := v.field.two_lt
  simp only [fullValidation, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, guard]
  constructor
  · rintro ⟨_, h₁, _, h₂, rfl⟩
    replace h₁ : 2 ≤ y ∧ y ≤ D.p - 2 := by by_contra n; simp [n] at h₁
    replace h₂ : 1 = GF.ofNat D.p y ^ D.q := by by_contra n; simp [n] at h₂
    have e : (GF.ofNat D.p y).val = y := Nat.mod_eq_of_lt (by omega)
    exact ⟨e.symm, orderOf_eq_prime h₂.symm fun n => ((interval_iff _).1 (e.symm ▸ h₁)).2 (by rw [n, one_pow])⟩
  · rintro ⟨rfl, h⟩
    simp [interval_of_order h, GF.ofNat_val, ← h, pow_orderOf_eq_one]

/-- The elements of order `q` are the public keys of key pairs. -/
theorem orderOf_eq_iff {a : GF D.p} : orderOf a = D.q ↔ ∃ x : Interval D.q, a = D.g ^ x.val := by
  have := Fact.mk v.prime; have := v.two_lt
  have g : D.g ^ D.q = 1 := v.order ▸ pow_orderOf_eq_one _
  constructor
  · intro h
    obtain ⟨x, lt, e⟩ := (v.order ▸ IsPrimitiveRoot.orderOf D.g).eq_pow_of_pow_eq_one (h ▸ pow_orderOf_eq_one a)
    exact ⟨⟨x, Nat.pos_of_ne_zero (by rintro rfl; simp [← e] at h; omega), by omega⟩, e.symm⟩
  · rintro ⟨⟨x, hx⟩, rfl⟩
    refine orderOf_eq_prime (by rw [← pow_mul, mul_comm, pow_mul, g, one_pow]) fun e => ?_
    have := Nat.le_of_dvd hx.1 (v.order ▸ orderOf_dvd_of_pow_eq_one e); omega

theorem KeyPair.Matches.order {k : D.KeyPair} (h : k.Matches) : orderOf k.y = D.q := orderOf_eq_iff.2 ⟨_, h⟩

/-- 5.6.1.1.1, 5.6.1.1.2. -/
theorem KeyPair.Matches.interval {k : D.KeyPair} (h : k.Matches) : 2 ≤ k.y.val ∧ k.y.val ≤ D.p - 2 :=
  interval_of_order h.order

/-- 5.6.2.3.2. -/
theorem partialValidation_eq_some_iff {y a h} : D.partialValidation y h = some a ↔ y = a.val ∧ a ≠ 0 ∧ a ^ 2 ≠ 1 := by
  have := v.field.two_lt
  rw [← interval_iff, partialValidation]
  by_cases h : 2 ≤ y ∧ y ≤ D.p - 2
  · simp only [guard, h, and_self, ite_true, Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.some.injEq]
    exact ⟨by rintro rfl; simpa [GF.val_ofNat, Nat.mod_eq_of_lt (show y < D.p by omega)], by rintro ⟨rfl, -⟩; exact GF.ofNat_val _⟩
  · simp only [guard, h, ite_false]; exact ⟨nofun, fun e => absurd (e.1 ▸ e.2) h⟩

theorem Method.validate_matches (m : D.Method) {k : D.KeyPair} (h : k.Matches) : m.validate k.y.val = some k.y := by
  rcases m with a | _
  exacts [(partialValidation_eq_some_iff (h := a)).2 ⟨rfl, (interval_iff _).1 h.interval⟩,
    fullValidation_eq_some_iff.2 ⟨rfl, h.order⟩]

/-- 5.6.2.3.1, footnote 22. -/
theorem pow_eq_one_iff_isSquare (safe : D.q = (D.p - 1) / 2) (y : GF D.p) : 1 = y ^ D.q ↔ y ≠ 0 ∧ IsSquare y := by
  have := v.two_lt; have := v.field.prime.eq_two_or_odd
  have : (-1 : GF D.p) ≠ 1 := fun e => GF.two_ne_zero' (p := D.p) (by linear_combination -e)
  by_cases h : y = 0
  · simp [h, zero_pow (show D.q ≠ 0 by omega)]
  · have := GF.pow_half y h
    rw [show D.p / 2 = D.q by omega] at this
    grind

/-! ## Primitives -/

private theorem refused (z : GF D.p) : z.val ≤ 1 ∨ z.val = D.p - 1 ↔ ¬(z ≠ 0 ∧ z ^ 2 ≠ 1) := by
  have := z.val_lt
  rw [← interval_iff]; omega

/-- 5.7.1.1. -/
theorem DH_eq (x) (y : GF D.p) :
    D.DH x y = if y ^ x.val ≠ 0 ∧ (y ^ x.val) ^ 2 ≠ 1 then some (D.byteString (y ^ x.val)) else none := by
  simp only [DH, refused, ite_not]

/-- Both parties compute the same value, and no error occurs. -/
theorem DH_matches (x) {B : D.KeyPair} (h : B.Matches) : D.DH x B.y = some (D.byteString (D.g ^ (x.val * B.x.val))) := by
  have := Fact.mk v.prime
  have o : orderOf (B.y ^ x.val) = D.q := by
    have := x.2
    rw [Nat.Coprime.orderOf_pow, h.order]
    rw [h.order]; exact Nat.coprime_of_lt_prime (by omega) (by omega) v.prime
  rw [DH_eq, if_yes ((interval_iff _).1 (interval_of_order o)), h, ← pow_mul, mul_comm]

/-- In a safe-prime group no error occurs after partial validation either. -/
theorem DH_ne_none (safe : D.q = (D.p - 1) / 2) (x) {y : GF D.p} (h : y ≠ 0 ∧ y ^ 2 ≠ 1) : D.DH x y ≠ none := by
  have := Fact.mk v.prime; have := v.two_lt; have := v.field.prime.eq_two_or_odd; have := x.2
  have e := FiniteField.pow_card_sub_one_eq_one y h.1
  rw [GF.card, show D.p - 1 = 2 * D.q by omega, pow_mul] at e
  have : (y ^ x.val) ^ 2 ≠ 1 := fun n => by
    rw [← pow_mul, mul_comm, pow_mul] at n
    have := Nat.le_of_dvd (by omega) (orderOf_eq_prime e h.2 ▸ orderOf_dvd_of_pow_eq_one n); omega
  rw [DH_eq, if_yes ⟨pow_ne_zero _ h.1, this⟩]
  nofun

theorem DH_comm {A B : D.KeyPair} (hA : A.Matches) (hB : B.Matches) : D.DH A.x B.y = D.DH B.x A.y := by
  rw [DH_matches _ hA, DH_matches _ hB, mul_comm]

private theorem key {x r : ℕ} {B B' : D.KeyPair} (hB : B.Matches) (hB' : B'.Matches) (S T : ℕ) :
    (B'.y * B.y ^ T) ^ ((r + S * x : ℤ) mod D.q).val = D.g ^ ((r + S * x) * (B'.x.val + T * B.x.val)) := by
  rw [val_mod, ← Nat.cast_mul, ← Nat.cast_add, ← Int.natCast_mod, Int.toNat_natCast, hB, hB', ← pow_mul, ← pow_add,
    ← pow_mul, mul_comm, pow_mul, (v.order ▸ pow_mod_orderOf D.g _ : D.g ^ (_ % D.q) = _), ← pow_mul, mul_comm B.x.val]

/-- 5.7.2.1: both parties compute the same value or both output an error. -/
theorem MQV_comm {A B A' B' : D.KeyPair} (hA : A.Matches) (hB : B.Matches) (hA' : A'.Matches) (hB' : B'.Matches) :
    D.MQV A.x B.y A'.x A'.y B'.y = D.MQV B.x A.y B'.x B'.y A'.y := by
  simp only [MQV, key hA hA', key hB hB']
  rw [mul_comm]

/-- 5.7.2.1: on valid keys the error occurs exactly if the value `S` of one of the parties is 0. -/
theorem MQV_eq_none_iff (x r t) {B B' : D.KeyPair} (hB : B.Matches) (hB' : B'.Matches) :
    let T (t : GF D.p) := t.val % 2 ^ ceilDiv (clog2 D.q) 2 + 2 ^ ceilDiv (clog2 D.q) 2
    D.MQV x B.y r t B'.y = none ↔ D.q ∣ r.val + T t * x.val ∨ D.q ∣ B'.x.val + T B'.y * B.x.val := by
  have := Fact.mk v.prime
  simp only [MQV, key hB hB', ite_eq_left_iff, reduceCtorEq, imp_false, not_not, refused, ← v.prime.dvd_mul]
  generalize (r.val + _) * _ = k
  refine ⟨fun n => by_contra fun d => n ((interval_iff _).1 (interval_of_order ?_)), fun d n => n.2 ?_⟩
  · rw [Nat.Coprime.orderOf_pow, v.order]
    rw [v.order]; exact (v.prime.coprime_iff_not_dvd).2 d
  · rw [(orderOf_dvd_iff_pow_eq_one (n := k)).1 (v.order ▸ d), one_pow]

end FFC
end Standards.Sp80056a
