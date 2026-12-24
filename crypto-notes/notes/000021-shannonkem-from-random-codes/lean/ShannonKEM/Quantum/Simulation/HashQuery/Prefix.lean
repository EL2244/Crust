import ShannonKEM.Hashing.Inputs
import ShannonKEM.Quantum.Simulation.HashQuery.Circuits
/-!
# The prefix of a hash input

Its 64 bits are the binary digits of the use and of the number of the block. So a condition on these two
numbers is a comparison of some digits with a constant.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation.HashQuery
open Classical Sum Function Params
variable {Ω : Type} {P : Params} {R : Ω → RandomFunction} {K : Set (Item Ω)} {n a b : ℕ}

/-- The sizes for which the costs are counted. -/
def Sizes (P : Params) : Prop :=
  64 ≤ P.m ∧ P.m ≤ 264 ∧ (P.κ = 2 ^ 12 ∨ P.κ = 2 ^ 13) ∧ P.k + P.slots ≤ 2 ^ 19 ∧ P.k + P.ℓA ≤ 2 ^ 19

/-- The lowest binary digits of a number. -/
def digits (a : ℕ) : Bits (Fin n) := fun i => if a.testBit i then 1 else 0

theorem digits_eq_iff : (digits a : Bits (Fin n)) = digits b ↔ a % 2 ^ n = b % 2 ^ n := by
  have number (a : ℕ) : toNumber (bitAt (digits a : Bits (Fin n))) n = a % 2 ^ n :=
    toNumber_eq_mod n a _ fun _ h => bitAt_of_lt _ h
  refine ⟨fun h => by rw [← number, h, number], fun h => funext fun i => ?_⟩
  have := congrArg (·.testBit i) h
  simp only [Nat.testBit_mod_two_pow, i.2, decide_true, Bool.true_and] at this
  rw [digits, digits, this]

/-- Two numbers that agree in a stretch of `len` digits. -/
theorem digits_eq_digits {n' : ℕ} {i : Fin n} {j : Fin n'} (s t len : ℕ)
    (h : (s ≤ i ∧ i < s + len ∧ i + t = j + s) ∧ a / 2 ^ s % 2 ^ len = b / 2 ^ t % 2 ^ len) :
    digits a i = digits b j := by
  obtain ⟨places, same⟩ := h
  have digit := congrFun (digits_eq_iff.2 same) ⟨i - s, by omega⟩
  simp only [digits, Nat.testBit_div_two_pow] at digit
  rwa [show i.1 - s + s = i by omega, show i.1 - s + t = j by omega] at digit

theorem prefix_lt (q : Bits P.HashInput) : useOf q < 256 ∧ blockOf q < 2 ^ 56 :=
  ⟨toNumber_lt 8 _, toNumber_lt 56 _⟩

theorem prefix_eq (q : Bits P.HashInput) (i : Fin 64) :
    q (inl (inl (inl i))) = digits (useOf q + 256 * blockOf q) i := by
  have small := prefix_lt q
  by_cases low : i.1 < 8
  · rw [digits_eq_digits (b := useOf q) (j := i) 0 0 8 (by omega), digits, useOf,
      ite_testBit_toNumber _ low, bitAt_val]
  · obtain ⟨j, hj⟩ : ∃ j : Fin 56, 8 + j.1 = i := ⟨⟨i - 8, by omega⟩, by dsimp only; omega⟩
    rw [digits_eq_digits (b := blockOf q) (j := j) 8 0 56 (by omega), digits, blockOf,
      ite_testBit_toNumber _ j.2, hj, bitAt_val]

theorem hashInput_prefix (use block : ℕ) (seed link) (x : P.Point) (i : Fin 64) :
    hashInput use block seed link x (inl (inl (inl i))) = digits (use + 256 * block) i := rfl

theorem hashInput_fields (q : Bits P.HashInput) :
    hashInput (useOf q) (blockOf q) (seedOf q) (linkOf q) (pointOf q) = q := by
  funext p
  rcases p with ((i | _) | _) | _
  exacts [(hashInput_prefix ..).trans (prefix_eq q i).symm, rfl, rfl, rfl]

theorem eq_hashInput_iff {q : Bits P.HashInput} {use block : ℕ} {seed link x}
    (small : use < 256 ∧ block < 2 ^ 56) : q = hashInput use block seed link x ↔
    useOf q = use ∧ blockOf q = block ∧ seedOf q = seed ∧ linkOf q = link ∧ pointOf q = x := by
  constructor
  · rintro rfl
    exact ⟨useOf_hashInput.trans (by omega), blockOf_hashInput small.1 small.2, rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact (hashInput_fields q).symm

/-- Compare `len` digits of the prefix, from `start` on, with those of `c`. -/
theorem decides_digits (l start len c : ℕ) (room : start + len ≤ 64 ∧ len ≤ 2 ^ l ∧ 0 < l) :
    Decides R K (len + 3) (4 * l + 6) fun q : Bits P.HashInput =>
      (useOf q + 256 * blockOf q) / 2 ^ start % 2 ^ len = c % 2 ^ len := by
  refine (Decides.equals (ι := P.HashInput) l (fun i : Fin len => inl (inl (inl ⟨i + start, by omega⟩)))
    (fun _ _ h => by simpa [Fin.ext_iff] using h) (digits c) (by count_positions)).of_iff (by simp)
    fun q => ?_
  rw [← digits_eq_iff]
  unfold digits
  simp only [prefix_eq q, digits, Nat.testBit_div_two_pow]

theorem decides_use (use : ℕ) (small : use < 256) :
    Decides R K 11 18 fun q : Bits P.HashInput => useOf q = use :=
  (decides_digits 3 0 8 use (by omega)).of_iff (by omega) fun q => by have := prefix_lt q; omega

theorem decides_block (block : ℕ) (small : block < 2 ^ 56) :
    Decides R K 59 30 fun q : Bits P.HashInput => blockOf q = block :=
  (decides_digits 6 8 56 block (by omega)).of_iff (by omega) fun q => by have := prefix_lt q; omega

theorem decides_step (sizes : Sizes P) :
    Decides R K 47 30 fun q : Bits P.HashInput => blockOf q < P.κ := by
  rcases sizes.2.2.1 with κ | κ
  · exact (decides_digits 6 20 44 0 (by omega)).of_iff (by omega) fun q => by have := prefix_lt q; omega
  · exact (decides_digits 6 21 43 0 (by omega)).of_iff (by omega) fun q => by have := prefix_lt q; omega

theorem decides_seed (seed : Seed) : Decides R K 323 42 fun q : Bits P.HashInput => seedOf q = seed :=
  (Decides.equals (ι := P.HashInput) 9 (fun i => inl (inl (inr i))) (fun _ _ h => by simpa using h) seed
    (by count_positions)).of_iff (by count_positions) fun _ => Iff.rfl

/-- Subtracting 1 flips a digit if all lower digits are zero. -/
theorem testBit_pred : ∀ (i a : ℕ), a.testBit i = ((a + 1).testBit i ^^ decide ((a + 1) % 2 ^ i = 0))
  | 0, a => by
    simp only [Nat.testBit_zero, Nat.pow_zero, Nat.mod_one]
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [Nat.add_mod, h]
  | i + 1, a => by
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.pow_succ', Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one a with h | h
    · rw [decide_eq_false (by omega), show (a + 1) / 2 = a / 2 by omega, Bool.xor_false]
    · rw [show (a + 1) / 2 = a / 2 + 1 by omega, testBit_pred i (a / 2)]
      exact congrArg _ (decide_eq_decide.2 (by omega))

/-- The prefix of the step before a step of a chain. The last step comes before the first. -/
theorem makes_prefixBefore (sizes : Sizes P) : ∃ F : Bits P.HashInput → Bits (Fin 64),
    (Makes R K 280 290 fun _ => F) ∧ ∀ q, useOf q = 6 → blockOf q < P.κ →
      F q = digits (6 + 256 * if blockOf q = 0 then P.κ - 1 else blockOf q - 1) := by
  obtain ⟨l, hl, κ⟩ : ∃ l, (l = 12 ∨ l = 13) ∧ P.κ = 2 ^ l :=
    sizes.2.2.1.elim (⟨12, .inl rfl, ·⟩) (⟨13, .inr rfl, ·⟩)
  have borrows := Makes.conditions (R := R) (K := K) (n := 16) (d := 22) fun i : Fin l =>
    Makes.le (decides_digits (P := P) 4 8 i 0 (by omega)) (by omega)
  obtain ⟨e, distinct, he⟩ : ∃ e : Fin l → Fin 64, Injective e ∧ ∀ i, (e i).1 = i + 8 :=
    ⟨fun i => ⟨i + 8, by omega⟩, fun _ _ h => by simpa [Fin.ext_iff] using h, fun _ => rfl⟩
  refine ⟨_, ((borrows.padded e distinct).zipField (· + ·) (fun i => inl (inl (inl i)))
    fun _ _ h => by simpa using h).le (by count_positions), fun q use step => funext fun i => ?_⟩
  rw [prefix_eq q, use]
  rw [κ] at step ⊢
  generalize blockOf q = j at step ⊢
  by_cases flips : ∃ k, e k = i
  · obtain ⟨k, rfl⟩ := flips
    have place := he k
    have low : (j + 2 ^ l) % 2 ^ k.1 = j % 2 ^ k.1 := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 k.2.le), Nat.add_zero, Nat.mod_mod]
    rw [distinct.extend_apply,
      digits_eq_digits (b := j + 2 ^ l) (j := k) 8 0 l (by rcases hl with rfl | rfl <;> omega),
      digits_eq_digits (i := e k) (b := j + 2 ^ l - 1) (j := k) 8 0 l
        (by rcases hl with rfl | rfl <;> split_ifs <;> omega),
      digits, digits, testBit_pred k (j + 2 ^ l - 1), show j + 2 ^ l - 1 + 1 = j + 2 ^ l by omega, low,
      show (6 + 256 * j) / 2 ^ 8 = j by omega]
    by_cases zero : j % 2 ^ k.1 = 0 <;> cases (j + 2 ^ l).testBit k <;> simp +decide [zero, truth]
  rw [extend_apply' _ _ _ flips, Pi.zero_apply, zero_add]
  have outside : i.1 < 8 ∨ 8 + l ≤ i := by_contra fun inside =>
    flips ⟨⟨i - 8, by omega⟩, Fin.ext ((he _).trans (by dsimp only; omega))⟩
  rcases outside with low | high
  · exact digits_eq_digits 0 0 8 (by omega)
  · exact digits_eq_digits (8 + l) (8 + l) 64 (by rcases hl with rfl | rfl <;> split_ifs <;> omega)

end ShannonKEM.KEM.Simulation.HashQuery
