import ShannonKEM.Hashing.Fields
import ShannonKEM.Specification.Equations
/-!
# A hash input determines its fields
-/
namespace ShannonKEM.KEM.Params
open Sum
variable {P : Params} {n i use use' block block' : ℕ} {seed seed' : Seed}
  {link link' : Bits (Fin 256)} {x x' : P.Point}

theorem bitAt_of_lt (x : Bits (Fin n)) (h : i < n) : bitAt x i = x ⟨i, h⟩ := dite_eq_left h

@[simp] theorem bitAt_val (x : Bits (Fin n)) (i : Fin n) : bitAt x i = x i := dite_eq_left i.2

theorem bitAt_slice (x : ℕ → Bit) (start : ℕ) (h : i < n) :
    bitAt (slice x start : Bits (Fin n)) i = x (start + i) := dite_eq_left h

theorem toNumber_lt : ∀ (n : ℕ) (x : ℕ → Bit), toNumber x n < 2 ^ n
  | 0, _ => Nat.one_pos
  | n + 1, x => by
    have := toNumber_lt n fun i => x (i + 1)
    have := (x 0).val_lt
    rw [toNumber_succ, Nat.pow_succ]
    omega

theorem ite_testBit_toNumber (x : ℕ → Bit) {n i : ℕ} (inside : i < n) :
    (if (toNumber x n).testBit i then 1 else 0) = x i := by
  simp only [testBit_toNumber x inside]
  exact (by decide : ∀ b : Bit, (if b = 1 then 1 else 0) = b) (x i)

/-- Reading the binary digits of `v`. -/
theorem toNumber_eq_mod : ∀ (n v : ℕ) (x : ℕ → Bit),
    (∀ i < n, x i = if v.testBit i then 1 else 0) → toNumber x n = v % 2 ^ n
  | 0, v, _, _ => (Nat.mod_one v).symm
  | n + 1, v, x, h => by
    have rest := toNumber_eq_mod n (v / 2) (fun i => x (i + 1)) fun i hi => by
      rw [h (i + 1) (by omega), Nat.testBit_succ]
    have first : (x 0).val = v % 2 := by
      rw [h 0 (by omega), Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one v with e | e <;> rw [e] <;> rfl
    rw [toNumber_succ, rest, first, Nat.pow_succ', Nat.mod_mul]

@[simp] theorem useOf_hashInput : useOf (hashInput use block seed link x) = use % 256 := by
  rw [useOf, toNumber_eq_mod 8 (use + 256 * block)]
  · omega
  · exact fun i hi => bitAt_of_lt _ (by omega)

theorem blockOf_hashInput (hu : use < 256) (hb : block < 2 ^ 56) :
    blockOf (hashInput use block seed link x) = block := by
  rw [blockOf, toNumber_eq_mod 56 ((use + 256 * block) / 2 ^ 8)]
  · omega
  · intro i hi
    rw [Nat.testBit_div_two_pow, Nat.add_comm i]
    exact bitAt_of_lt _ (by omega)

@[simp] theorem seedOf_hashInput : seedOf (hashInput use block seed link x) = seed := rfl

@[simp] theorem linkOf_hashInput : linkOf (hashInput use block seed link x) = link := rfl

@[simp] theorem pointOf_hashInput : pointOf (hashInput use block seed link x) = x := rfl

theorem hashInput_inj (hu : use < 256) (hb : block < 2 ^ 56) (hb' : block' < 2 ^ 56) :
    hashInput use block seed link x = hashInput use block' seed' link' x' ↔
      block = block' ∧ seed = seed' ∧ link = link' ∧ x = x' := by
  refine ⟨fun h => ⟨?_, congrArg seedOf h, congrArg linkOf h, congrArg pointOf h⟩, ?_⟩
  · simpa only [blockOf_hashInput hu hb, blockOf_hashInput hu hb'] using congrArg blockOf h
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

end ShannonKEM.KEM.Params
