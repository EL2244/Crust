import Theorems.Curve.BinaryCount
import Theorems.Domain

/-! The trace of the `x`-coordinate decides whether a point of a binary curve is in the subgroup of index two. -/
namespace Standards
open GF2
variable {m : ℕ} {r : BitVec m} [Fact (Irreducible (modulus r))]

namespace BinaryWeierstrass
variable {B : BinaryWeierstrass (GF2 m r)} [h : B.Smooth]

private noncomputable def χ (P : B.Point) : GF2 m r := P.1.elim 0 fun P => trace P.1 + trace B.a

private theorem χ_add (P Q : B.Point) : χ (P + Q) = χ P + χ Q := by
  obtain ⟨_ | ⟨x₁, y₁⟩, _⟩ := P <;> obtain ⟨_ | ⟨x₂, y₂⟩, _⟩ := Q <;> simp only [χ, Point.val_add, add]
  iterate 3 simp
  by_cases e : x₁ = x₂ ∧ y₂ = x₁ + y₁
  · simp [e, CharTwo.add_self_eq_zero]
  · simp only [e, ite_false, Option.elim, CharTwo.sub_eq_add, trace_add, trace_sq]; grind

private theorem χ_nsmul (k : ℕ) (P : B.Point) : χ (k • P) = k * χ P := by
  induction k with
  | zero => simp [χ, show (0 : B.Point).1 = none from rfl]
  | succ k ih => rw [succ_nsmul, χ_add, ih]; push_cast; ring

/-- The point of order two. -/
private noncomputable def T (B : BinaryWeierstrass (GF2 m r)) : B.Point := ⟨some (0, B.b ^ 2 ^ (m - 1)), by simp [OnCurve, sq_pow]⟩

private theorem two_nsmul_eq_zero {P : B.Point} (e : 2 • P = 0) : P = 0 ∨ P = T B := by
  obtain ⟨_ | ⟨x, y⟩, hP⟩ := P
  · exact .inl rfl
  have := congrArg Subtype.val (two_nsmul (⟨_, hP⟩ : B.Point) ▸ e)
  obtain rfl : x = 0 := by_contra fun hx => by rw [Point.val_add, add_self hx] at this; cases this
  have : (y + B.b ^ 2 ^ (m - 1)) ^ 2 = 0 := by have := sq_pow B.b; rw [OnCurve] at hP; grind
  rw [pow_eq_zero_iff two_ne_zero, ← CharTwo.sub_eq_add, sub_eq_zero] at this
  exact .inr (Subtype.ext (congrArg (fun y => some (0, y)) this))

private theorem four_dvd_card (odd : m % 2 = 1) (ha : trace B.a = 0) : 4 ∣ Nat.card B.Point := by
  obtain ⟨x, hx⟩ : ∃ x, x ^ 4 = B.b := ⟨(B.b ^ 2 ^ (m - 1)) ^ 2 ^ (m - 1), by rw [show 4 = 2 * 2 from rfl, pow_mul, sq_pow, sq_pow]⟩
  have n : x ≠ 0 := by have := h.b; grind
  obtain ⟨α, hα⟩ := (exists_sq_add_iff odd (x ^ 2 + x + B.a)).2 (by simp [trace_add, trace_sq, ha, CharTwo.add_self_eq_zero])
  have hP : B.OnCurve (some (x, α * x)) := by rw [OnCurve]; grind
  have two : (2 • (⟨_, hP⟩ : B.Point)).1 = some (0, x ^ 2) := by
    rw [two_nsmul, Point.val_add, add_self n]
    have : (x + α * x / x) ^ 2 + (x + α * x / x) + B.a = 0 := by grind
    simp [this]
  rw [show 4 = 2 ^ (1 + 1) from rfl, ← show addOrderOf (⟨_, hP⟩ : B.Point) = 2 ^ (1 + 1) from addOrderOf_eq_prime_pow
    (fun e => by rw [pow_one] at e; rw [e] at two; cases two)
    (Subtype.ext (by rw [show 2 ^ (1 + 1) = 2 + 2 from rfl, add_nsmul, Point.val_add, two]; simp [add]; rfl))]
  exact addOrderOf_dvd_natCard _

/-- The number of points is 0 modulo 4 if the trace of `a` is 0, and 2 modulo 4 otherwise. -/
theorem card_mod_four (odd : m % 2 = 1) : Nat.card B.Point % 4 = if trace B.a = 0 then 0 else 2 := by
  split
  · exact Nat.mod_eq_zero_of_dvd (four_dvd_card odd ‹_›)
  · have := four_dvd_card (B := B.twist) odd (by
      rw [twist, trace_add, trace_one odd, (trace_eq _).resolve_left ‹_›, CharTwo.add_self_eq_zero])
    have := B.card_add_card_twist odd
    have : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
    omega

theorem nsmul_eq_zero_iff_trace (odd : m % 2 = 1) {n : ℕ} (hn : n % 2 = 1) (card : Nat.card B.Point = 2 * n) {x y}
    (hQ : B.OnCurve (some (x, y))) : n • (⟨_, hQ⟩ : B.Point) = 0 ↔ trace x = 1 := by
  have ha : trace B.a = 1 := (trace_eq _).resolve_left fun e => by have := four_dvd_card odd e; omega
  have e := χ_nsmul n (⟨_, hQ⟩ : B.Point)
  rw [CharP.cast_eq_mod _ 2, hn] at e
  have zero : trace (0 : GF2 m r) = 0 := by simp [trace]
  constructor
  · intro h; rw [h] at e; change 0 = _ * (trace x + _) at e; grind
  · intro h
    refine (two_nsmul_eq_zero (by rw [← mul_nsmul', ← card, card_nsmul_eq_zero'])).resolve_right fun t => ?_
    rw [t] at e; simp only [χ, T, Option.elim] at e; grind

end BinaryWeierstrass

/-- SEC 1, 3.2.2.1: with the cofactor 2, a point has the order `n` exactly if the trace of `x` is 1. -/
theorem Domain.mul_eq_none_iff_trace {odd} (D : Domain (.binary m r odd)) [h : D.Valid] (two : D.h = 2) {x y}
    (hQ : D.OnCurve (some (x, y))) : D.mul D.n (some (x, y)) = none ↔ trace x = 1 := by
  have := Curve.Smooth.binaryWeierstrass D.toCurve
  rw [← Curve.Point.val_nsmul D.n ⟨_, hQ⟩, Curve.Point.val_eq_none]
  exact BinaryWeierstrass.nsmul_eq_zero_iff_trace odd (h.prime.eq_two_or_odd.resolve_left h.two_lt.ne') (two ▸ h.card) hQ

end Standards
