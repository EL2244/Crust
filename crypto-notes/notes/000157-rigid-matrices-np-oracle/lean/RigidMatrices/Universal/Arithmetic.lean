import Mathlib

/-!
# Sums and products, bit by bit

A sum is checked by guessing the carries, and a product by guessing the partial results of Horner's rule.
-/

namespace RigidMatrices

open Finset

/-- The number with the `b` binary digits `x 0, x 1, …`. -/
def binary (b : ℕ) (x : ℕ → Bool) : ℕ := Nat.ofBits fun i : Fin b => x i

variable {b : ℕ} {x y z : ℕ → Bool}

@[simp] theorem binary_zero : binary 0 x = 0 := rfl

theorem binary_lt (b : ℕ) (x : ℕ → Bool) : binary b x < 2 ^ b := Nat.ofBits_lt_two_pow _

theorem testBit_binary {i : ℕ} (lt : i < b) : (binary b x).testBit i = x i := Nat.testBit_ofBits_lt _ i lt

theorem binary_inj : binary b x = binary b y ↔ ∀ i < b, x i = y i :=
  ⟨fun e i lt => by rw [← testBit_binary (x := x) lt, e, testBit_binary lt],
    fun h => congrArg Nat.ofBits (funext fun i => h i i.2)⟩

theorem binary_eq_mod_iff {a : ℕ} : binary b x = a % 2 ^ b ↔ ∀ i < b, x i = a.testBit i := by
  rw [← Nat.ofBits_testBit, ← binary, binary_inj]

theorem binary_mod {c : ℕ} (le : c ≤ b) : binary b x % 2 ^ c = binary c x :=
  (binary_eq_mod_iff.2 fun i _ => (testBit_binary (by omega)).symm).symm

theorem binary_succ : binary (b + 1) x = binary b x + 2 ^ b * (x b).toNat := by
  rw [← Nat.mod_eq_of_lt (binary_lt (b + 1) x), Nat.mod_pow_succ, ← Nat.toNat_testBit, binary_mod b.le_succ,
    testBit_binary b.lt_succ_self]

theorem binary_eq_sum : binary b x = ∑ i ∈ range b, 2 ^ i * (x i).toNat :=
  (sum_range_induction _ (binary · x) rfl b fun _ _ => binary_succ).symm

/-- The rules of a full adder. -/
def FullAdder (x y carry z carry' : Bool) : Prop := z = (x ^^ y ^^ carry) ∧ carry' = (x && y || carry && (x ^^ y))

/-- Addition with the carries `c`, of which the last is `out`. -/
theorem binary_add_carry {out : Bool} :
    binary b x + binary b y = binary b z + 2 ^ b * out.toNat ↔
      ∃ c : ℕ → Bool, c 0 = false ∧ c b = out ∧ ∀ i < b, FullAdder (x i) (y i) (c i) (z i) (c (i + 1)) := by
  induction b generalizing out with
  | zero => cases out; exacts [iff_of_true (by simp) ⟨fun _ => false, by simp⟩, by simp]
  | succ b ih =>
    have top : binary (b + 1) x + binary (b + 1) y = binary (b + 1) z + 2 ^ (b + 1) * out.toNat ↔
        ∃ carry : Bool, binary b x + binary b y = binary b z + 2 ^ b * carry.toNat ∧
          FullAdder (x b) (y b) carry (z b) out := by
      have := binary_lt b x
      have := binary_lt b y
      have := binary_lt b z
      simp only [binary_succ, FullAdder, Bool.exists_bool]
      clear ih
      cases x b <;> cases y b <;> cases z b <;> cases out <;> simp <;> omega
    rw [top]
    constructor
    · rintro ⟨carry, low, last⟩
      obtain ⟨c, start, rfl, rules⟩ := ih.1 low
      refine ⟨fun i => if i ≤ b then c i else out, by simpa, by simp,
        Nat.forall_lt_succ_right.2 ⟨fun i lt => ?_, by simpa⟩⟩
      simpa [lt.le, Nat.succ_le_of_lt lt] using rules i lt
    · rintro ⟨c, start, rfl, rules⟩
      exact ⟨c b, ih.2 ⟨c, start, rfl, fun i _ => rules i (by omega)⟩, rules b b.lt_succ_self⟩

/-- **Addition.** -/
theorem binary_add_iff :
    binary b x + binary b y = binary b z ↔
      ∃ c : ℕ → Bool, c 0 = false ∧ c b = false ∧ ∀ i < b, FullAdder (x i) (y i) (c i) (z i) (c (i + 1)) :=
  binary_add_carry (out := false)

/-- **Multiplication** by Horner's rule, with the partial results `s`. -/
theorem horner {a : ℕ} {s : ℕ → ℕ} (steps : ∀ i < b, s i = 2 * s (i + 1) + a * (y i).toNat) :
    s 0 = a * binary b y + 2 ^ b * s b := by
  induction b with
  | zero => simp
  | succ b ih => rw [ih fun i _ => steps i (by omega), steps b b.lt_succ_self, binary_succ]; ring

/-- No partial result is larger than the product. -/
theorem exists_horner (a b : ℕ) (y : ℕ → Bool) :
    ∃ s : ℕ → ℕ, (∀ i, s i ≤ s 0) ∧ s 0 = a * binary b y ∧ s b = 0 ∧
      ∀ i < b, s i = 2 * s (i + 1) + a * (y i).toNat := by
  refine ⟨fun i => a * (binary b y / 2 ^ i), fun i => Nat.mul_le_mul_left a (by simpa using Nat.div_le_self _ _),
    by simp, by simp [Nat.div_eq_of_lt (binary_lt b y)], fun i lt => ?_⟩
  dsimp only
  rw [← testBit_binary (x := y) lt, Nat.toNat_testBit, Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.mul_left_comm,
    ← Nat.mul_add, Nat.div_add_mod]

theorem binary_and (c : Bool) : binary b (fun i => x i && c) = binary b x * c.toNat := by
  cases c <;> simp [binary_eq_sum]

end RigidMatrices
