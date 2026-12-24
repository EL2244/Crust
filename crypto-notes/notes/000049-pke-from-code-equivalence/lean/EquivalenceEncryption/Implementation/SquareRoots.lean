import EquivalenceEncryption.Implementation.Rejection
import Shared.Algebra.Fields.Squares

/-! # Square roots modulo a prime

The paper computes square roots from one non-square. We use the method of Berlekamp and Rabin instead, which has a shorter proof.
To find a root `s` of `d`, draw `r` and expand `(r + s) ^ ((p - 1) / 2)` as `u + v s`, using only `s² = d`. By Euler's criterion,
`u + v s` and `u - v s` are the quadratic characters of `r + s` and `r - s`. About half the time they are opposite signs, and then
`v d` is a root. -/

noncomputable section
namespace EquivalenceEncryption
open Complexity Cryptography

section Algebra
variable {p : OddPrime} {d r s : 𝔽 p}

/-! ## Euler's criterion -/

theorem isSquare_iff_pow (d : 𝔽 p) : IsSquare d ↔ d = 0 ∨ d ^ (p.val / 2) = 1 := by
  by_cases zero : d = 0 <;> simp [zero, ZMod.euler_criterion]

/-- At least a third of the field are non-squares: every element is zero, a non-square, or a fixed multiple of one. -/
theorem pr_not_isSquare (p : OddPrime) : 1 ≤ 3 * (unif (𝔽 p)).pr (¬IsSquare ·) := by
  obtain ⟨g, hg⟩ := FiniteField.exists_nonsquare ((ZMod.ringChar_zmod_n p.val).trans_ne p.odd)
  have g0 : g ≠ 0 := fun zero => hg ⟨0, by simp [zero]⟩
  have cover (x : 𝔽 p) : x = 0 ∨ ¬IsSquare x ∨ ¬IsSquare (g * x) := or_iff_not_imp_left.2 fun x0 => by
    have := FiniteField.isSquare_mul_iff g0 x0
    tauto
  have multiples : ((unif (𝔽 p)).pr fun x => ¬IsSquare (g * x)) = (unif (𝔽 p)).pr (¬IsSquare ·) :=
    pr_unif_equiv (.mulLeft₀ g g0) (¬IsSquare ·)
  have zero : (unif (𝔽 p)).pr (· = 0) ≤ 1 / 3 := by
    rw [pr_unif_eq, ZMod.card]
    exact one_div_le_one_div_of_le three_pos (by exact_mod_cast p.two_lt)
  linarith [(unif (𝔽 p)).pr_eq_one cover, (unif (𝔽 p)).pr_or_le (· = 0) fun x => ¬IsSquare x ∨ ¬IsSquare (g * x),
    (unif (𝔽 p)).pr_or_le (¬IsSquare ·) fun x => ¬IsSquare (g * x)]

/-! ## One attempt -/

/-- Squares `u + v √d`, and multiplies by `r + √d` if the next digit of the exponent is 1. -/
def squareAndMultiply (d r : 𝔽 p) (digit : Bool) (x : 𝔽 p × 𝔽 p) : 𝔽 p × 𝔽 p :=
  let u := x.1 * x.1 + d * (x.2 * x.2)
  let v := x.1 * x.2 + x.1 * x.2
  if digit then (r * u + d * v, u + r * v) else (u, v)

/-- The pair `(u, v)` with `(r + √d) ^ m = u + v √d`, computed from `ℓ` digits of `m`. -/
def expandPower (d r : 𝔽 p) (ℓ m : ℕ) : 𝔽 p × 𝔽 p := ((List.range ℓ).map m.testBit).foldr (squareAndMultiply d r) (1, 0)

theorem pow_eq_expandPower (r s : 𝔽 p) : ∀ ℓ m, m < 2 ^ ℓ →
    (r + s) ^ m = (expandPower (s * s) r ℓ m).1 + (expandPower (s * s) r ℓ m).2 * s
  | 0, m, small => by simp [expandPower, show m = 0 by omega]
  | ℓ + 1, m, small => by
    have step : expandPower (s * s) r (ℓ + 1) m = squareAndMultiply (s * s) r (m.testBit 0) (expandPower (s * s) r ℓ (m / 2)) := by
      simp only [expandPower, List.range_succ_eq_map, List.map_cons, List.map_map, List.foldr_cons, Function.comp_def,
        Nat.testBit_succ]
    have split : (r + s) ^ m = ((r + s) ^ (m / 2)) ^ 2 * (r + s) ^ (m % 2) := by rw [← pow_mul, ← pow_add, Nat.div_add_mod']
    rw [step, split, pow_eq_expandPower r s ℓ (m / 2) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one m with digit | digit <;> simp [squareAndMultiply, digit] <;> ring

/-- The guess `v d` for a root of `d`. -/
def guessRoot (d r : 𝔽 p) : 𝔽 p := (expandPower d r ((p.val / 2).log2 + 1) (p.val / 2)).2 * d

/-- The guess is right if `(r + s) / (r - s)` is not a square. -/
theorem guessRoot_mul_self (h : ¬IsSquare ((r + s) / (r - s))) : guessRoot (s * s) r * guessRoot (s * s) r = s * s := by
  obtain ⟨ne, not_one⟩ := not_or.1 (mt (isSquare_iff_pow _).2 h)
  have denominator : r - s ≠ 0 := fun zero => ne (by rw [zero, div_zero])
  have opposite : (r + s) ^ (p.val / 2) = -(r - s) ^ (p.val / 2) := by
    rw [← div_mul_cancel₀ (r + s) denominator, mul_pow, (ZMod.pow_div_two_eq_neg_one_or_one _ ne).resolve_left not_one, neg_one_mul]
  have plus := pow_eq_expandPower r s _ (p.val / 2) Nat.lt_log2_self
  have minus := pow_eq_expandPower r (-s) _ (p.val / 2) Nat.lt_log2_self
  rw [neg_mul_neg, ← sub_eq_add_neg] at minus
  have guess : guessRoot (s * s) r = -(r - s) ^ (p.val / 2) * s := mul_left_cancel₀ (two_ne_zero (α := 𝔽 p)) <| by
    unfold guessRoot
    linear_combination s * (minus - plus + opposite)
  rcases ZMod.pow_div_two_eq_neg_one_or_one _ denominator with sign | sign <;> simp [guess, sign]

/-- An attempt succeeds with probability at least a third, since `(r + s) / (r - s)` takes every value but 1. -/
theorem pr_guessRoot (s : 𝔽 p) : 1 ≤ 3 * (unif (𝔽 p)).pr fun r => guessRoot (s * s) r * guessRoot (s * s) r = s * s := by
  obtain rfl | s0 := eq_or_ne s 0
  · rw [Law.pr_eq_one _ fun r => by simp [guessRoot]]
    norm_num
  let ratio : 𝔽 p ≃ 𝔽 p := (Equiv.subRight s).trans <| (Equiv.inv _).trans <|
    (Equiv.mulLeft₀ (2 * s) (mul_ne_zero two_ne_zero s0)).trans (.addLeft 1)
  refine (pr_not_isSquare p).trans (mul_le_mul_of_nonneg_left ?_ three_pos.le)
  rw [← pr_unif_equiv ratio]
  refine Law.pr_mono _ fun r (h : ¬IsSquare (1 + 2 * s * (r - s)⁻¹)) => guessRoot_mul_self ?_
  have ne : r - s ≠ 0 := fun zero => h (by simp [zero])
  rwa [show (r + s) / (r - s) = 1 + 2 * s * (r - s)⁻¹ by field_simp; ring]

/-! ## One root for each square -/

/-- Whichever of `s` and `-s` has the smaller representative. -/
def smallerSign (s : 𝔽 p) : 𝔽 p := if s.val ≤ (-s).val then s else -s

theorem smallerSign_neg (s : 𝔽 p) : smallerSign (-s) = smallerSign s := by
  rw [smallerSign, smallerSign, neg_neg]
  split_ifs <;> exact ZMod.val_injective _ (by omega)

open Classical in
/-- The smaller square root of `d`, or zero if it has none. -/
def squareRoot (d : 𝔽 p) : 𝔽 p := if h : IsSquare d then smallerSign h.choose else 0

theorem squareRoot_mul_self (s : 𝔽 p) : squareRoot (s * s) = smallerSign s := by
  have square : IsSquare (s * s) := ⟨s, rfl⟩
  rw [squareRoot, dite_eq_left square]
  rcases mul_self_eq_mul_self_iff.1 square.choose_spec.symm with eq | eq
  · rw [eq]
  · rw [eq, smallerSign_neg]

theorem squareRoot_eq_or (s : 𝔽 p) : squareRoot (s * s) = s ∨ squareRoot (s * s) = -s := by
  rw [squareRoot_mul_self]
  exact ite_eq_or_eq ..

end Algebra

universe u
variable {α : Type u} {e : α → Tree} {p : α → OddPrime} {d : ∀ a, 𝔽 (p a)}

/-- **Square roots can be found in polynomial time,** except with an exponentially small probability. -/
theorem papprox_squareRoot (hp : PTime e p) (hd : PTime e d) : PApprox e fun a => Law.pure (squareRoot (d a)) := by
  classical
  have power : PTime e fun a => d a ^ ((p a).val / 2) := BTime.powZMod (btime_prime hp) hd (by polytime)
  have test : PDec e fun a => IsSquare (d a) := by
    simp only [isSquare_iff_pow]
    polytime
  have likely (a : α) : 1 ≤ (3 : ℕ) * (law (guessRoot (d a))).pr fun s => IsSquare (d a) → s * s = d a := by
    by_cases square : IsSquare (d a)
    · obtain ⟨s, eq⟩ := square
      simpa [eq] using pr_guessRoot s
    · simp [square]
  have found := papprox_cond (by polytime) (by polytime) (.const 3 : PTime e _) likely
  have compare : PDec (ext e fun a => 𝔽 (p a)) fun x => x.2.val ≤ (-x.2).val :=
    .leBinary (btime_val .var) (btime_val (by polytime))
  refine (found.map (f := fun a s => if IsSquare (d a) then smallerSign s else 0) (by polytime)).congr fun a => ?_
  refine (Law.map_const _ _).symm.trans (Law.map_congr_support _ fun s drawn => ?_)
  split_ifs with square
  · rw [← ((Law.mem_support_cond (pos_of_mul_pos_right (one_pos.trans_le (likely a)) (by simp))).1 drawn).2 square,
      squareRoot_mul_self]
  · exact dite_eq_right square

end EquivalenceEncryption
