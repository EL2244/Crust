import PolynomialFactoring.Arithmetic.Search
import Shared.Algebra.Fields.Basic

/-!
# Splitting by radicals

Let the values of a polynomial `u` at two of the unknown roots differ by a primitive `r`th root of unity, and let `ν`
not be an `r`th power. The method of Adleman, Manders and Miller is run on all the values of `u` at once. In a field
with `N + 1` elements it finds, digit by digit, powers `cₖ` of `ν` with `(u cₖ) ^ (N / rᵏ) = 1`. If two roots need
different digits, the set is split. If they never did, every power of `r` would divide `N`.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity Polynomial

section Field

variable {K : Type} [Field K] {r : ℕ} {ν : K}

/-- The powers of a primitive `r`th root of unity are all the `r`th roots of unity, so one of them cancels `y`. -/
theorem exists_mul_pow_eq_one {ω y : K} (hω : IsPrimitiveRoot ω r) (pos : 0 < r) (hy : y ^ r = 1) :
    ∃ d < r, y * ω ^ d = 1 := by
  have := NeZero.of_pos pos
  obtain ⟨d, lt, inverse⟩ := hω.eq_pow_of_pow_eq_one (ξ := y⁻¹) (by rw [inv_pow, hy, inv_one])
  exact ⟨d, lt, inverse ▸ mul_inv_cancel₀ (IsUnit.of_pow_eq_one hy pos.ne').ne_zero⟩

theorem pow_natCard_sub_one [Finite K] {x : K} (ne : x ≠ 0) : x ^ (Nat.card K - 1) = 1 := by
  have := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card, FiniteField.pow_card_sub_one_eq_one x ne]

/-- Euler's criterion for `r`th powers. -/
theorem isPrimitiveRoot_of_nonresidue [Finite K] (prime : r.Prime) (hν : ∀ x, x ^ r ≠ ν) {m : ℕ}
    (hm : Nat.card K - 1 = m * r) : IsPrimitiveRoot (ν ^ m) r := by
  have := Fintype.ofFinite K
  have ne : ν ≠ 0 := fun zero => hν 0 (by rw [zero, zero_pow prime.ne_zero])
  have order : orderOf (ν ^ m) ∣ r := orderOf_dvd_of_pow_eq_one (by rw [← pow_mul, ← hm, pow_natCard_sub_one ne])
  refine IsPrimitiveRoot.iff_orderOf.2 ((prime.eq_one_or_self_of_dvd _ order).resolve_left fun one => ?_)
  obtain ⟨g, hg, generates⟩ := FiniteField.exists_generator K
  obtain ⟨s, -, rfl⟩ := generates ν ne
  rw [Nat.card_eq_fintype_card] at hm
  have pos : 0 < m := Nat.pos_of_mul_pos_right (hm ▸ Nat.sub_pos_of_lt Fintype.one_lt_card)
  rw [orderOf_eq_one_iff, ← pow_mul, hg.pow_eq_one_iff_dvd, hm, mul_comm s] at one
  obtain ⟨t, rfl⟩ := Nat.dvd_of_mul_dvd_mul_left pos one
  exact hν (g ^ t) (pow_mul' ..).symm

variable (S : Finset K) (u : K[X]) (r ν)

/-- A polynomial of low degree that vanishes at those elements of `S` where `(u c) ^ (N / rᵏ) = 1`. -/
def residueTest (k : ℕ) (c : K) : K[X] := (u * C c) ^ ((Nat.card K - 1) / r ^ k) %ₘ vanishing S - 1

open Classical in
/-- The constant `c` with one more digit, chosen to pass the next test at every element of `S` if that is possible. -/
def nextDigit (k : ℕ) (c : K) : K :=
  (((List.range r).map fun d => c * ν ^ (r ^ k * d)).find? fun c' =>
    decide (VanishesOn (residueTest r S u (k + 1) c') S)).getD 0

/-- The constants `cₖ`. -/
def correction : ℕ → K
  | 0 => 1
  | k + 1 => nextDigit r ν S u k (correction k)

/-- The polynomials that are tried: `u` itself, and the test of each digit. -/
def radicalCandidate (k d : ℕ) : K[X] :=
  if d = r then u else residueTest r S u (k + 1) (correction r ν S u k * ν ^ (r ^ k * d))

variable {S u r ν}

theorem eval_residueTest_eq_zero {k : ℕ} {c x : K} (hx : x ∈ S) :
    (residueTest r S u k c).eval x = 0 ↔ (u.eval x * c) ^ ((Nat.card K - 1) / r ^ k) = 1 := by
  rw [residueTest, eval_sub, eval_modByMonic_vanishing hx, eval_pow, eval_mul, eval_C, eval_one, sub_eq_zero]

theorem vanishesOn_nextDigit {k d : ℕ} {c : K} (hd : d < r)
    (h : VanishesOn (residueTest r S u (k + 1) (c * ν ^ (r ^ k * d))) S) :
    VanishesOn (residueTest r S u (k + 1) (nextDigit r ν S u k c)) S := by
  unfold nextDigit
  cases found : List.find? _ _ with
  | none => exact absurd h (by simpa using List.find?_eq_none.1 found _ (List.mem_map_of_mem (List.mem_range.2 hd)))
  | some t => simpa using List.find?_some found

/-- At two elements of `S`, the polynomial `u` has nonzero values whose ratio is a primitive `r`th root of unity. -/
def IsResolvent (r : ℕ) (u : K[X]) (S : Finset K) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ ζ, IsPrimitiveRoot ζ r ∧ u.eval x ≠ 0 ∧ u.eval x = ζ * u.eval y

/-- Some candidate splits the set. Otherwise every digit would be right for all roots, and `rᵏ` would divide `N` for a
`k` with `2ᵏ > N`. -/
theorem exists_radicalCandidate_separates [Finite K] (prime : r.Prime) (hν : ∀ x, x ^ r ≠ ν) (hu : IsResolvent r u S) :
    ∃ k ≤ (Nat.card K).log2, ∃ d ≤ r, Separates (radicalCandidate r ν S u k d) S := by
  obtain ⟨x, hx, y, hy, ζ, hζ, ne, ratio⟩ := hu
  by_contra none
  have passes : ∀ k ≤ (Nat.card K).log2 + 1,
      r ^ k ∣ Nat.card K - 1 ∧ VanishesOn (residueTest r S u k (correction r ν S u k)) S := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨by simp, fun z hz => (eval_residueTest_eq_zero hz).2 ?_⟩
      simpa [correction] using pow_natCard_sub_one fun zero : u.eval z = 0 =>
        none ⟨0, Nat.zero_le _, r, le_rfl, by rw [radicalCandidate, ite_eq_left rfl]; exact ⟨⟨z, hz, zero⟩, x, hx, ne⟩⟩
    | succ k ih =>
      obtain ⟨dvd, all⟩ := ih (by omega)
      have atx := (eval_residueTest_eq_zero hx).1 (all x hx)
      have aty := (eval_residueTest_eq_zero hy).1 (all y hy)
      -- Both `x` and `y` pass the test, so one more factor `r` divides `N`.
      obtain ⟨m, hm⟩ : r ∣ (Nat.card K - 1) / r ^ k :=
        hζ.dvd_of_pow_eq_one _ (by rwa [ratio, mul_assoc, mul_pow, aty, mul_one] at atx)
      have card : Nat.card K - 1 = r ^ (k + 1) * m := by rw [← Nat.mul_div_cancel' dvd, hm, pow_succ, mul_assoc]
      -- Some digit is right for `x`, and as it does not split the set, it is right for all.
      obtain ⟨d, hd, digit⟩ := exists_mul_pow_eq_one (y := (u.eval x * correction r ν S u k) ^ m)
        (isPrimitiveRoot_of_nonresidue prime hν (m := r ^ k * m) (by rw [card]; ring)) prime.pos
        (by rwa [← pow_mul', ← hm])
      refine ⟨⟨m, card⟩, vanishesOn_nextDigit hd fun z hz => by_contra fun ne => none ⟨k, by omega, d, hd.le, ?_⟩⟩
      rw [radicalCandidate, ite_eq_right hd.ne]
      refine ⟨⟨x, hx, (eval_residueTest_eq_zero hx).2 ?_⟩, z, hz, ne⟩
      rw [card, Nat.mul_div_cancel_left _ (Nat.pow_pos prime.pos), ← digit, ← mul_assoc, mul_pow _ (ν ^ _), ← pow_mul,
        ← pow_mul, mul_right_comm (r ^ k)]
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt Finite.one_lt_card) (passes _ le_rfl).1
  have := Nat.pow_le_pow_left prime.two_le ((Nat.card K).log2 + 1)
  have := Nat.lt_log2_self (n := Nat.card K)
  omega

end Field

variable {α : Type} {e : α → Tree} {K : α → Type} [∀ a, Coded (K a)] [∀ a, Field (K a)] {S : ∀ a, Finset (K a)}
  {u : ∀ a, (K a)[X]} {ν c : ∀ a, K a} {r k : α → ℕ}

@[effective] protected theorem PTime.residueTest (hK : Effective e K) (hS : PTime e fun a => vanishing (S a))
    (hu : PTime e u) (hr : PTime e r) (hk : PTime e k) (hc : PTime e c) :
    PTime e fun a => residueTest (r a) (S a) (u a) (k a) (c a) :=
  PTime.subPolynomial hK (PTime.powMod hK (by effective) (by effective) ⟨hS, fun _ => monic_vanishing _⟩)
    (PTime.onePolynomial hK)

@[effective] protected theorem PTime.correction (hK : Effective e K) (hS : PTime e fun a => vanishing (S a))
    (hu : PTime e u) (hr : PTime e r) (hν : PTime e ν) (hk : PTime e k) :
    PTime e fun a => correction (r a) (ν a) (S a) (u a) (k a) :=
  .recurrence (σ := fun a => correction (r a) (ν a) (S a) (u a)) (f := fun a => nextDigit (r a) (ν a) (S a) (u a))
    hK.bounded (fun _ _ _ => rfl) hk hK.mul.one (by effective)

/-- With a nonresidue, a resolvent splits the set. -/
theorem SplitsWhen.isResolvent (hK : Effective e K) (hS : PTime e fun a => vanishing (S a)) (hu : PTime e u)
    (hr : PTime e r) (hν : PTime e ν) (prime : ∀ a, (r a).Prime) (nonresidue : ∀ a x, x ^ r a ≠ ν a) :
    SplitsWhen e S fun a => IsResolvent (r a) (u a) (S a) := by
  have := hK.finite
  refine .mono ?_ fun a => exists_radicalCandidate_separates (prime a) (nonresidue a)
  refine .search (P := fun a k => ∃ d ≤ r a, Separates (radicalCandidate (r a) (ν a) (S a) (u a) k d) (S a)) ?_ hK hS
    hK.card.log2
  exact .search
    (P := fun (p : Σ _ : α, ℕ) d => Separates (radicalCandidate (r p.1) (ν p.1) (S p.1) (u p.1) p.2 d) (S p.1))
    (.of_candidate (by effective)) (by effective) hS.weaken hr.weaken

end PolynomialFactoring
