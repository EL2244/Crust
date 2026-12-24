import ShannonKEM.Specification.Fields.SymbolSums
import ShannonKEM.Specification.Sampler.FromRanks
/-!
# Symbols as numbers

The symbols of `h` bits correspond to the numbers below `2 ^ h`. The kernel computes in the fields with
these numbers, by `mulN`.
-/
noncomputable section
namespace ShannonKEM.ReedSolomon
variable {h p : ℕ}

namespace Numerals

theorem toNumber_testBit : ∀ n x : ℕ, toNumber (fun i => if x.testBit i then 1 else 0) n = x % 2 ^ n
  | 0, x => by simp [toNumber_zero, Nat.mod_one]
  | n + 1, x => by
    simp only [toNumber_succ, Nat.testBit_succ, toNumber_testBit n]
    rw [pow_succ', Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp [e, ZMod.val_one]

theorem val_symbolOf (x : ℕ) : val (symbolOf x : Symbol h) = x % 2 ^ h := by
  rw [← toNumber_testBit, val, Scheme.num_inj]
  exact fun _ q => dite_eq_left q

theorem val_lt (a : Symbol h) : val a < 2 ^ h := Scheme.num_lt ..

theorem val_injective : Function.Injective (val (h := h)) := fun a b e => funext fun i => by
  simpa [bitAt] using (Scheme.num_inj h _ _).1 e i i.2

theorem eq_val {x : ℕ} {a : Symbol h} (l : x < 2 ^ h) (e : symbolOf x = a) : x = val a := by
  rw [← e, val_symbolOf, Nat.mod_eq_of_lt l]

theorem of_val (a : Symbol h) : (symbolOf (val a) : Symbol h) = a :=
  val_injective (eq_val (val_lt a) rfl).symm

theorem of_inj {x y : ℕ} (a : x < 2 ^ h) (b : y < 2 ^ h) (e : (symbolOf x : Symbol h) = symbolOf y) :
    x = y := (eq_val a e).trans (eq_val b rfl).symm

end Numerals

/-- The sum of two symbols is the exclusive or of their numbers. -/
theorem of_xor (x y : ℕ) : (symbolOf (x ^^^ y) : Symbol h) = symbolOf x + symbolOf y :=
  funext fun i => by
    simp only [symbolOf, Pi.add_apply, Nat.testBit_xor]
    cases x.testBit i <;> cases y.testBit i <;> rfl

theorem of_nil : (symbolOf 0 : Symbol h) = 0 := funext fun i => by simp [symbolOf]

theorem of_mod (x : ℕ) : (symbolOf (x % 2 ^ h) : Symbol h) = symbolOf x :=
  funext fun i => by simp [symbolOf, Nat.testBit_mod_two_pow]

/-- The product by the variable doubles the number, and adds `p` if the top bit was set. -/
theorem of_xt (a : ℕ) :
    (symbolOf (2 * a ^^^ if a.testBit (h - 1) then p else 0) : Symbol h) = timesX p (symbolOf a) := by
  funext i
  have := i.2
  rw [of_xor, Pi.add_apply, timesX, bitAt, bitAt, dite_eq_left (by omega), dite_eq_left (by omega)]
  refine congr (congrArg _ ?_) ?_
  · obtain ⟨_ | i, _⟩ := i
    · simp [symbolOf]
    · simp [symbolOf, Nat.testBit_succ]
  · simp only [symbolOf]; cases a.testBit (h - 1) <;> simp

/-- `shiftAndAdd`, on numbers. -/
def mulN (h p k : ℕ) : ℕ → ℕ → ℕ := k.rec (fun _ _ => 0) fun _ go x a =>
  NoiseLaw.force (x / 2) fun y =>
  NoiseLaw.force (2 * a ^^^ if a.testBit (h - 1) then p else 0) fun b =>
    (if x % 2 = 1 then a else 0) ^^^ go y b

theorem of_mul : ∀ k x a, (symbolOf (mulN h p k x a) : Symbol h) = shiftAndAdd p k x (symbolOf a)
  | 0, _, _ => of_nil
  | k + 1, x, a => by
    have e : mulN h p (k + 1) x a = (if x % 2 = 1 then a else 0) ^^^
        mulN h p k (x / 2) (2 * a ^^^ if a.testBit (h - 1) then p else 0) := by
      simp only [mulN, NoiseLaw.force_eq]
    rw [e, of_xor, of_mul k, of_xt, shiftAndAdd, apply_ite symbolOf, of_nil]

/-- `mulN` computes the product in the quotient ring. -/
theorem element_mulN (x a : ℕ) : element p (symbolOf (mulN h p h x a) : Symbol h) =
    element p (symbolOf x) * element p (symbolOf a) := by
  rw [of_mul, ← mul_eq_shiftAndAdd, element_mul]

/-- The test `f` passes at `0, ..., n - 1`, in a form that the kernel evaluates quickly. -/
def every (n : ℕ) (f : ℕ → Bool) : Bool := n.rec true fun i r => r && f i

theorem every_ok {f : ℕ → Bool} : ∀ {n : ℕ}, every n f = true → ∀ i, i < n → f i = true
  | n + 1, q, i, l =>
    have q := (Bool.and_eq_true (every n f) _).mp q
    if u : i = n then u ▸ q.2 else every_ok q.1 i (by omega)

end ShannonKEM.ReedSolomon
