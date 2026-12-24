import ShannonKEM.Specification.Fields.SlotCode
/-!
# The two moduli are irreducible

So the symbols of 8 and of 16 bits form fields. The certificate for each is one element `z`, such that
the trace of `z a` is the top bit of `a`.
-/
noncomputable section
namespace ShannonKEM.Slots
open ReedSolomon
variable {h p z : ℕ}

namespace Fields
variable {R : Type} [CommRing R]

/-- In characteristic 2, this is a + a² + a⁴ + ..., with `k` terms. -/
def trace (a : R) : ℕ → R
  | 0 => 0
  | k + 1 => a + trace a k ^ 2

theorem dvd_trace (a : R) : ∀ k, a ∣ trace a k
  | 0 => dvd_zero a
  | k + 1 => dvd_add dvd_rfl ((dvd_trace a k).pow two_ne_zero)

/-- The trace is additive, because squaring is. -/
theorem trace_add [Module Bit R] (a c : R) : ∀ k, trace (a + c) k = trace a k + trace c k
  | 0 => (add_zero _).symm
  | k + 1 => by
    rw [trace, trace, trace, trace_add a c k]
    linear_combination ZModModule.add_self (trace a k * trace c k)

/-- The trace, on numbers. -/
def traceN (h p a k : ℕ) : ℕ :=
  k.rec 0 fun _ r => NoiseLaw.force r fun r => (a ^^^ mulN h p h r r) % 2 ^ h

theorem element_traceN (a : ℕ) :
    ∀ k, element p (symbolOf (traceN h p a k) : Symbol h) = trace (element p (symbolOf a)) k
  | 0 => (congrArg _ of_nil).trans (map_zero _)
  | k + 1 => by
    have step : traceN h p a (k + 1) = (a ^^^ mulN h p h (traceN h p a k) (traceN h p a k)) % 2 ^ h :=
      NoiseLaw.force_eq (traceN h p a k) fun r => (a ^^^ mulN h p h r r) % 2 ^ h
    rw [step, of_mod, of_xor, map_add, element_mulN, element_traceN a k, trace, sq]

end Fields
open Fields

/-- This checks that the trace of the product of `z` and a is the top bit of a, for a = 1, X, ...,
X^(h-1). In a field this holds when `z` is the inverse of the derivative of the modulus. -/
def wholeOk (h p z : ℕ) : Bool := every h fun i => NoiseLaw.force (mulN h p h z (2 ^ i)) fun a =>
  (traceN h p a h).beq (if i = h - 1 then 1 else 0)

/-- Both sides are additive, so they then agree everywhere. -/
theorem trace_eq_top_bit (q : wholeOk h p z = true) (a : Symbol h) :
    trace (element p (symbolOf z) * element p a) h = algebraMap Bit _ (bitAt a (h - 1)) := by
  have zero : trace (element p (symbolOf z) * element p (0 : Symbol h)) h =
      algebraMap Bit _ (bitAt (0 : Symbol h) (h - 1)) := by
    simpa [bitAt] using dvd_trace (0 : AdjoinRoot (modulus h p)) h
  induction a using Pi.single_induction with
  | zero => exact zero
  | add a c ha hc => rw [map_add, mul_add, trace_add, ha, hc, bit_add, map_add]
  | single i b =>
    rcases F01 b with rfl | rfl
    · rwa [Pi.single_zero]
    have power : (Pi.single i 1 : Symbol h) = symbolOf (2 ^ i.1) := funext fun j => by
      simp [symbolOf, Nat.testBit_two_pow, Pi.single_apply, Fin.ext_iff, eq_comm]
    have checked := every_ok q i i.2
    rw [NoiseLaw.force_eq] at checked
    have h0 := i.pos
    rw [power, ← element_mulN, ← element_traceN, Nat.eq_of_beq_eq_true checked, element_symbolOf]
    by_cases top : i.1 = h - 1 <;>
      simp [top, bitAt, h0, symbolOf, Nat.testBit_one_eq_true_iff_self_eq_zero]

/-- The symbols whose product with a nonzero `x` is zero form an ideal that does not contain 1. For
each member `a`, the ideal contains the trace of the product of `z` and `a`, so the top bit of `a`
is 0. Shifting with `timesX` shows that the other bits are 0 too. -/
theorem whole (q : wholeOk h p z = true) : Whole h p := fun x a x0 x1 e => by
  have top (a : Symbol h) (e : element p (symbolOf x) * element p a = 0) : bitAt a (h - 1) = 0 := by
    refine (F01 _).resolve_right fun one => ?_
    obtain ⟨c, inverse⟩ := dvd_trace (element p (symbolOf z) * element p a) h
    rw [trace_eq_top_bit q, one, map_one] at inverse
    refine x0.ne' (Numerals.of_inj x1 (Nat.two_pow_pos h) (element_injective p ?_))
    rw [of_nil, map_zero]
    linear_combination element p (symbolOf x) * inverse + element p (symbolOf z) * c * e
  have all (k) : ∀ (a : Symbol h) i, element p (symbolOf x) * element p a = 0 → i + k = h - 1 →
      bitAt a i = 0 := by
    induction k with
    | zero => exact fun a i e (m : i = _) => m ▸ top a e
    | succ k ih =>
      intro a i e m
      have := ih (timesX p a) (i + 1) (by rw [element_timesX, mul_left_comm, e, mul_zero]) (by omega)
      rw [bitAt, dite_eq_left (by omega)] at this
      simpa [timesX, top a e] using this
  exact funext fun i => (dite_eq_left i.2).symm.trans <|
    all (h - 1 - i) a i (by rw [← element_mul, mul_eq_shiftAndAdd, e, map_zero]) (by omega)

/-- The symbols of 8 bits have no zero divisors. -/
theorem whole8 : Whole 8 27 := whole (z := 82) (by decide +kernel)

/-- Nor do those of 16 bits. -/
theorem whole16 : Whole 16 43 := whole (z := 17694) (by decide +kernel)

theorem irreducible_modulus8 : Irreducible (modulus 8 27) := (whole8.prime (by decide)).irreducible

theorem irreducible_modulus16 : Irreducible (modulus 16 43) := (whole16.prime (by decide)).irreducible

end ShannonKEM.Slots
